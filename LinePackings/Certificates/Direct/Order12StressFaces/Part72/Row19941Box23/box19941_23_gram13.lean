module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_23_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram12_left.bind (run row19941Orientation.signs 7 0x8173615393b887b381b3b731b031))).map Grid.toRows)
private def box19941_23_gram13_run0 : Option (Grid 12) := box19941_23_gram13_run0Rows.map Grid.ofRows
private theorem box19941_23_gram13_run0_eq : (box19941_23_gram12_left.bind (run row19941Orientation.signs 7 0x8173615393b887b381b3b731b031)) = box19941_23_gram13_run0 := by decide +kernel

private theorem box19941_23_gram13_run : box19941_23_gram12_left.bind (run row19941Orientation.signs 7 0x8173615393b887b381b3b731b031) = box19941_23_gram13_run0 :=
  box19941_23_gram13_run0_eq

private def box19941_23_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram13_run0 0 0 4 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram13_left : Option (Grid 12) := box19941_23_gram13_leftRows.map Grid.ofRows
private theorem box19941_23_gram13_left_eq : splitChild? row19941Orientation.signs box19941_23_gram13_run0 0 0 4 11 (48814234817367) false = box19941_23_gram13_left := by decide +kernel

private def box19941_23_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram13_run0 0 0 4 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram13_right : Option (Grid 12) := box19941_23_gram13_rightRows.map Grid.ofRows
private theorem box19941_23_gram13_right_eq : splitChild? row19941Orientation.signs box19941_23_gram13_run0 0 0 4 11 (48814234817367) true = box19941_23_gram13_right := by decide +kernel

private theorem box19941_23_gram14_run : box19941_23_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram13_left

private def box19941_23_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram13_left 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram14_left : Option (Grid 12) := box19941_23_gram14_leftRows.map Grid.ofRows
private theorem box19941_23_gram14_left_eq : splitChild? row19941Orientation.signs box19941_23_gram13_left 0 0 1 11 (37428029159914) false = box19941_23_gram14_left := by decide +kernel

private def box19941_23_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram13_left 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram14_right : Option (Grid 12) := box19941_23_gram14_rightRows.map Grid.ofRows
private theorem box19941_23_gram14_right_eq : splitChild? row19941Orientation.signs box19941_23_gram13_left 0 0 1 11 (37428029159914) true = box19941_23_gram14_right := by decide +kernel

private def box19941_23_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram14_left.bind (run row19941Orientation.signs 32 0x2153b6526152b052653263b1b25150212130321021536152653263b13210b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032106152653263b1215365b2b65254b153b1b671b251))).map Grid.toRows)
private def box19941_23_gram15_run0 : Option (Grid 12) := box19941_23_gram15_run0Rows.map Grid.ofRows
private theorem box19941_23_gram15_run0_eq : (box19941_23_gram14_left.bind (run row19941Orientation.signs 32 0x2153b6526152b052653263b1b25150212130321021536152653263b13210b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032106152653263b1215365b2b65254b153b1b671b251)) = box19941_23_gram15_run0 := by decide +kernel

private def box19941_23_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram15_run0.bind (run row19941Orientation.signs 16 0x2153b6526152b052653263b1b25150212130321021536152653263b13210b652))).map Grid.toRows)
private def box19941_23_gram15_run32 : Option (Grid 12) := box19941_23_gram15_run32Rows.map Grid.ofRows
private theorem box19941_23_gram15_run32_eq : (box19941_23_gram15_run0.bind (run row19941Orientation.signs 16 0x2153b6526152b052653263b1b25150212130321021536152653263b13210b652)) = box19941_23_gram15_run32 := by decide +kernel

private theorem box19941_23_gram15_run : box19941_23_gram14_left.bind (run row19941Orientation.signs 48 0x2153b6526152b052653263b1b25150212130321021536152653263b13210b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032106152653263b1215365b2b65254b153b1b671b251) = box19941_23_gram15_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x2153b6526152b052653263b1b25150212130321021536152653263b13210b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032106152653263b1215365b2b65254b153b1b671b251 box19941_23_gram15_run0_eq (box19941_23_gram15_run32_eq)

private def box19941_23_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram15_run32 0 0 3 11 (-151290085734444) false).map Grid.toRows)
private def box19941_23_gram15_left : Option (Grid 12) := box19941_23_gram15_leftRows.map Grid.ofRows
private theorem box19941_23_gram15_left_eq : splitChild? row19941Orientation.signs box19941_23_gram15_run32 0 0 3 11 (-151290085734444) false = box19941_23_gram15_left := by decide +kernel

private def box19941_23_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram15_run32 0 0 3 11 (-151290085734444) true).map Grid.toRows)
private def box19941_23_gram15_right : Option (Grid 12) := box19941_23_gram15_rightRows.map Grid.ofRows
private theorem box19941_23_gram15_right_eq : splitChild? row19941Orientation.signs box19941_23_gram15_run32 0 0 3 11 (-151290085734444) true = box19941_23_gram15_right := by decide +kernel

private def box19941_23_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram15_left.bind (run row19941Orientation.signs 32 0x5362653263b15361321063b861b4869421535362b6526152653264b163b1b671b25184b02130321061b4b073615321536152653263b153b170b140b1b671b731b03121303210))).map Grid.toRows)
private def box19941_23_gram16_run0 : Option (Grid 12) := box19941_23_gram16_run0Rows.map Grid.ofRows
private theorem box19941_23_gram16_run0_eq : (box19941_23_gram15_left.bind (run row19941Orientation.signs 32 0x5362653263b15361321063b861b4869421535362b6526152653264b163b1b671b25184b02130321061b4b073615321536152653263b153b170b140b1b671b731b03121303210)) = box19941_23_gram16_run0 := by decide +kernel

private def box19941_23_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram16_run0.bind (run row19941Orientation.signs 3 0x5362653263b1))).map Grid.toRows)
private def box19941_23_gram16_run32 : Option (Grid 12) := box19941_23_gram16_run32Rows.map Grid.ofRows
private theorem box19941_23_gram16_run32_eq : (box19941_23_gram16_run0.bind (run row19941Orientation.signs 3 0x5362653263b1)) = box19941_23_gram16_run32 := by decide +kernel

private theorem box19941_23_gram16_run : box19941_23_gram15_left.bind (run row19941Orientation.signs 35 0x5362653263b15361321063b861b4869421535362b6526152653264b163b1b671b25184b02130321061b4b073615321536152653263b153b170b140b1b671b731b03121303210) = box19941_23_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x5362653263b15361321063b861b4869421535362b6526152653264b163b1b671b25184b02130321061b4b073615321536152653263b153b170b140b1b671b731b03121303210 box19941_23_gram16_run0_eq (box19941_23_gram16_run32_eq)

def box19941_23_gram16 : Tree 12 := .close 35 0x5362653263b15361321063b861b4869421535362b6526152653264b163b1b671b25184b02130321061b4b073615321536152653263b153b170b140b1b671b731b03121303210
private theorem box19941_23_gram16_checked : box19941_23_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram16_run (by decide +kernel)

private def box19941_23_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram15_right.bind (run row19941Orientation.signs 30 0x813080949062609492439043903193b8b9409184906260b184b061b4924390418031918481b34253605243b142b184b064b081b0431040b1b671b031))).map Grid.toRows)
private def box19941_23_gram17_run0 : Option (Grid 12) := box19941_23_gram17_run0Rows.map Grid.ofRows
private theorem box19941_23_gram17_run0_eq : (box19941_23_gram15_right.bind (run row19941Orientation.signs 30 0x813080949062609492439043903193b8b9409184906260b184b061b4924390418031918481b34253605243b142b184b064b081b0431040b1b671b031)) = box19941_23_gram17_run0 := by decide +kernel

private theorem box19941_23_gram17_run : box19941_23_gram15_right.bind (run row19941Orientation.signs 30 0x813080949062609492439043903193b8b9409184906260b184b061b4924390418031918481b34253605243b142b184b064b081b0431040b1b671b031) = box19941_23_gram17_run0 :=
  box19941_23_gram17_run0_eq

def box19941_23_gram17 : Tree 12 := .close 30 0x813080949062609492439043903193b8b9409184906260b184b061b4924390418031918481b34253605243b142b184b064b081b0431040b1b671b031
private theorem box19941_23_gram17_checked : box19941_23_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram17_run (by decide +kernel)

def box19941_23_gram15 : Tree 12 := .split 48 0x2153b6526152b052653263b1b25150212130321021536152653263b13210b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032106152653263b1215365b2b65254b153b1b671b251 3 11 (-151290085734444) box19941_23_gram16 box19941_23_gram17
private theorem box19941_23_gram15_checked : box19941_23_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram15_run box19941_23_gram15_left_eq box19941_23_gram15_right_eq box19941_23_gram16_checked box19941_23_gram17_checked

private def box19941_23_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram14_right.bind (run row19941Orientation.signs 8 0x40b1b07370b1b073708181b3b731b031))).map Grid.toRows)
private def box19941_23_gram18_run0 : Option (Grid 12) := box19941_23_gram18_run0Rows.map Grid.ofRows
private theorem box19941_23_gram18_run0_eq : (box19941_23_gram14_right.bind (run row19941Orientation.signs 8 0x40b1b07370b1b073708181b3b731b031)) = box19941_23_gram18_run0 := by decide +kernel

private theorem box19941_23_gram18_run : box19941_23_gram14_right.bind (run row19941Orientation.signs 8 0x40b1b07370b1b073708181b3b731b031) = box19941_23_gram18_run0 :=
  box19941_23_gram18_run0_eq

private def box19941_23_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram18_run0 0 0 3 11 (-151290085734444) false).map Grid.toRows)
private def box19941_23_gram18_left : Option (Grid 12) := box19941_23_gram18_leftRows.map Grid.ofRows
private theorem box19941_23_gram18_left_eq : splitChild? row19941Orientation.signs box19941_23_gram18_run0 0 0 3 11 (-151290085734444) false = box19941_23_gram18_left := by decide +kernel

private def box19941_23_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram18_run0 0 0 3 11 (-151290085734444) true).map Grid.toRows)
private def box19941_23_gram18_right : Option (Grid 12) := box19941_23_gram18_rightRows.map Grid.ofRows
private theorem box19941_23_gram18_right_eq : splitChild? row19941Orientation.signs box19941_23_gram18_run0 0 0 3 11 (-151290085734444) true = box19941_23_gram18_right := by decide +kernel

private def box19941_23_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram18_left.bind (run row19941Orientation.signs 31 0x5362536161203210637561b460b421535362b6526052653264b163b140b1b671b2517531502121306120321061b460b4b073215353b170b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram19_run0 : Option (Grid 12) := box19941_23_gram19_run0Rows.map Grid.ofRows
private theorem box19941_23_gram19_run0_eq : (box19941_23_gram18_left.bind (run row19941Orientation.signs 31 0x5362536161203210637561b460b421535362b6526052653264b163b140b1b671b2517531502121306120321061b460b4b073215353b170b1b671b731b031)) = box19941_23_gram19_run0 := by decide +kernel

private theorem box19941_23_gram19_run : box19941_23_gram18_left.bind (run row19941Orientation.signs 31 0x5362536161203210637561b460b421535362b6526052653264b163b140b1b671b2517531502121306120321061b460b4b073215353b170b1b671b731b031) = box19941_23_gram19_run0 :=
  box19941_23_gram19_run0_eq

def box19941_23_gram19 : Tree 12 := .close 31 0x5362536161203210637561b460b421535362b6526052653264b163b140b1b671b2517531502121306120321061b460b4b073215353b170b1b671b731b031
private theorem box19941_23_gram19_checked : box19941_23_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram19_run (by decide +kernel)

private def box19941_23_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram18_right.bind (run row19941Orientation.signs 7 0xb07370b17183817387b381b3b073))).map Grid.toRows)
private def box19941_23_gram20_run0 : Option (Grid 12) := box19941_23_gram20_run0Rows.map Grid.ofRows
private theorem box19941_23_gram20_run0_eq : (box19941_23_gram18_right.bind (run row19941Orientation.signs 7 0xb07370b17183817387b381b3b073)) = box19941_23_gram20_run0 := by decide +kernel

private theorem box19941_23_gram20_run : box19941_23_gram18_right.bind (run row19941Orientation.signs 7 0xb07370b17183817387b381b3b073) = box19941_23_gram20_run0 :=
  box19941_23_gram20_run0_eq

private def box19941_23_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram20_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram20_left : Option (Grid 12) := box19941_23_gram20_leftRows.map Grid.ofRows
private theorem box19941_23_gram20_left_eq : splitChild? row19941Orientation.signs box19941_23_gram20_run0 0 0 4 11 (37428029159914) false = box19941_23_gram20_left := by decide +kernel

private def box19941_23_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram20_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram20_right : Option (Grid 12) := box19941_23_gram20_rightRows.map Grid.ofRows
private theorem box19941_23_gram20_right_eq : splitChild? row19941Orientation.signs box19941_23_gram20_run0 0 0 4 11 (37428029159914) true = box19941_23_gram20_right := by decide +kernel

private theorem box19941_23_gram21_run : box19941_23_gram20_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram20_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram20_left

private def box19941_23_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram20_left 0 0 1 11 (43121131988640) false).map Grid.toRows)
private def box19941_23_gram21_left : Option (Grid 12) := box19941_23_gram21_leftRows.map Grid.ofRows
private theorem box19941_23_gram21_left_eq : splitChild? row19941Orientation.signs box19941_23_gram20_left 0 0 1 11 (43121131988640) false = box19941_23_gram21_left := by decide +kernel

private def box19941_23_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram20_left 0 0 1 11 (43121131988640) true).map Grid.toRows)
private def box19941_23_gram21_right : Option (Grid 12) := box19941_23_gram21_rightRows.map Grid.ofRows
private theorem box19941_23_gram21_right_eq : splitChild? row19941Orientation.signs box19941_23_gram20_left 0 0 1 11 (43121131988640) true = box19941_23_gram21_right := by decide +kernel

private def box19941_23_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram21_left.bind (run row19941Orientation.signs 21 0xb68363b161b0b680b64086946052653263b150b184b064b061b050b4b65254b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_23_gram22_run0 : Option (Grid 12) := box19941_23_gram22_run0Rows.map Grid.ofRows
private theorem box19941_23_gram22_run0_eq : (box19941_23_gram21_left.bind (run row19941Orientation.signs 21 0xb68363b161b0b680b64086946052653263b150b184b064b061b050b4b65254b140b1b671b251b731b031)) = box19941_23_gram22_run0 := by decide +kernel

private theorem box19941_23_gram22_run : box19941_23_gram21_left.bind (run row19941Orientation.signs 21 0xb68363b161b0b680b64086946052653263b150b184b064b061b050b4b65254b140b1b671b251b731b031) = box19941_23_gram22_run0 :=
  box19941_23_gram22_run0_eq

def box19941_23_gram22 : Tree 12 := .close 21 0xb68363b161b0b680b64086946052653263b150b184b064b061b050b4b65254b140b1b671b251b731b031
private theorem box19941_23_gram22_checked : box19941_23_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram22_run (by decide +kernel)

private def box19941_23_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram21_right.bind (run row19941Orientation.signs 32 0x809490626052923150212130321093b8b96421535362b65264b1b251b6802130321061b460b48694215353626152653264b163b1b671904121306120321061b460b491842153b65264b1b25184b0213032102153605253b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram23_run0 : Option (Grid 12) := box19941_23_gram23_run0Rows.map Grid.ofRows
private theorem box19941_23_gram23_run0_eq : (box19941_23_gram21_right.bind (run row19941Orientation.signs 32 0x809490626052923150212130321093b8b96421535362b65264b1b251b6802130321061b460b48694215353626152653264b163b1b671904121306120321061b460b491842153b65264b1b25184b0213032102153605253b150b140b1b671b731b031)) = box19941_23_gram23_run0 := by decide +kernel

private def box19941_23_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram23_run0.bind (run row19941Orientation.signs 17 0x809490626052923150212130321093b8b96421535362b65264b1b251b68021303210))).map Grid.toRows)
private def box19941_23_gram23_run32 : Option (Grid 12) := box19941_23_gram23_run32Rows.map Grid.ofRows
private theorem box19941_23_gram23_run32_eq : (box19941_23_gram23_run0.bind (run row19941Orientation.signs 17 0x809490626052923150212130321093b8b96421535362b65264b1b251b68021303210)) = box19941_23_gram23_run32 := by decide +kernel

private theorem box19941_23_gram23_run : box19941_23_gram21_right.bind (run row19941Orientation.signs 49 0x809490626052923150212130321093b8b96421535362b65264b1b251b6802130321061b460b48694215353626152653264b163b1b671904121306120321061b460b491842153b65264b1b25184b0213032102153605253b150b140b1b671b731b031) = box19941_23_gram23_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x809490626052923150212130321093b8b96421535362b65264b1b251b6802130321061b460b48694215353626152653264b163b1b671904121306120321061b460b491842153b65264b1b25184b0213032102153605253b150b140b1b671b731b031 box19941_23_gram23_run0_eq (box19941_23_gram23_run32_eq)

def box19941_23_gram23 : Tree 12 := .close 49 0x809490626052923150212130321093b8b96421535362b65264b1b251b6802130321061b460b48694215353626152653264b163b1b671904121306120321061b460b491842153b65264b1b25184b0213032102153605253b150b140b1b671b731b031
private theorem box19941_23_gram23_checked : box19941_23_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram23_run (by decide +kernel)

def box19941_23_gram21 : Tree 12 := .split 0 0x0 1 11 (43121131988640) box19941_23_gram22 box19941_23_gram23
private theorem box19941_23_gram21_checked : box19941_23_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram21_run box19941_23_gram21_left_eq box19941_23_gram21_right_eq box19941_23_gram22_checked box19941_23_gram23_checked

private def box19941_23_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram20_right.bind (run row19941Orientation.signs 9 0x612060b4b671612060b4b671918440b184b0))).map Grid.toRows)
private def box19941_23_gram24_run0 : Option (Grid 12) := box19941_23_gram24_run0Rows.map Grid.ofRows
private theorem box19941_23_gram24_run0_eq : (box19941_23_gram20_right.bind (run row19941Orientation.signs 9 0x612060b4b671612060b4b671918440b184b0)) = box19941_23_gram24_run0 := by decide +kernel

private theorem box19941_23_gram24_run : box19941_23_gram20_right.bind (run row19941Orientation.signs 9 0x612060b4b671612060b4b671918440b184b0) = box19941_23_gram24_run0 :=
  box19941_23_gram24_run0_eq

private def box19941_23_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram24_run0 0 0 1 11 (43121131988640) false).map Grid.toRows)
private def box19941_23_gram24_left : Option (Grid 12) := box19941_23_gram24_leftRows.map Grid.ofRows
private theorem box19941_23_gram24_left_eq : splitChild? row19941Orientation.signs box19941_23_gram24_run0 0 0 1 11 (43121131988640) false = box19941_23_gram24_left := by decide +kernel

private def box19941_23_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram24_run0 0 0 1 11 (43121131988640) true).map Grid.toRows)
private def box19941_23_gram24_right : Option (Grid 12) := box19941_23_gram24_rightRows.map Grid.ofRows
private theorem box19941_23_gram24_right_eq : splitChild? row19941Orientation.signs box19941_23_gram24_run0 0 0 1 11 (43121131988640) true = box19941_23_gram24_right := by decide +kernel

private def box19941_23_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram24_left.bind (run row19941Orientation.signs 32 0x9084906490626052653263b160b1803164b061b0b680b64061b4869481b392436052653263b143b150b1904184b064b081b061b04310321042b550b42153b65254b153b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_23_gram25_run0 : Option (Grid 12) := box19941_23_gram25_run0Rows.map Grid.ofRows
private theorem box19941_23_gram25_run0_eq : (box19941_23_gram24_left.bind (run row19941Orientation.signs 32 0x9084906490626052653263b160b1803164b061b0b680b64061b4869481b392436052653263b143b150b1904184b064b081b061b04310321042b550b42153b65254b153b140b1b671b251b731b031)) = box19941_23_gram25_run0 := by decide +kernel

private def box19941_23_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram25_run0.bind (run row19941Orientation.signs 7 0x9084906490626052653263b160b1))).map Grid.toRows)
private def box19941_23_gram25_run32 : Option (Grid 12) := box19941_23_gram25_run32Rows.map Grid.ofRows
private theorem box19941_23_gram25_run32_eq : (box19941_23_gram25_run0.bind (run row19941Orientation.signs 7 0x9084906490626052653263b160b1)) = box19941_23_gram25_run32 := by decide +kernel

private theorem box19941_23_gram25_run : box19941_23_gram24_left.bind (run row19941Orientation.signs 39 0x9084906490626052653263b160b1803164b061b0b680b64061b4869481b392436052653263b143b150b1904184b064b081b061b04310321042b550b42153b65254b153b140b1b671b251b731b031) = box19941_23_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x9084906490626052653263b160b1803164b061b0b680b64061b4869481b392436052653263b143b150b1904184b064b081b061b04310321042b550b42153b65254b153b140b1b671b251b731b031 box19941_23_gram25_run0_eq (box19941_23_gram25_run32_eq)

def box19941_23_gram25 : Tree 12 := .close 39 0x9084906490626052653263b160b1803164b061b0b680b64061b4869481b392436052653263b143b150b1904184b064b081b061b04310321042b550b42153b65254b153b140b1b671b251b731b031
private theorem box19941_23_gram25_checked : box19941_23_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram25_run (by decide +kernel)

private def box19941_23_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram24_right.bind (run row19941Orientation.signs 32 0x813081b686948094615353629062b65261526052653264b160b140b16351b251b05192315021b6802130321093b886942153536261526052653264b163b1b96150212130321021535362b6526152653263b1b671b251904121306120321061b460b491842153b652b671b25184b064b021306120321060b481b321536052653263b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram26_run0 : Option (Grid 12) := box19941_23_gram26_run0Rows.map Grid.ofRows
private theorem box19941_23_gram26_run0_eq : (box19941_23_gram24_right.bind (run row19941Orientation.signs 32 0x813081b686948094615353629062b65261526052653264b160b140b16351b251b05192315021b6802130321093b886942153536261526052653264b163b1b96150212130321021535362b6526152653263b1b671b251904121306120321061b460b491842153b652b671b25184b064b021306120321060b481b321536052653263b153b150b140b1b671b731b031)) = box19941_23_gram26_run0 := by decide +kernel

private def box19941_23_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram26_run0.bind (run row19941Orientation.signs 32 0x813081b686948094615353629062b65261526052653264b160b140b16351b251b05192315021b6802130321093b886942153536261526052653264b163b1b96150212130321021535362b6526152))).map Grid.toRows)
private def box19941_23_gram26_run32 : Option (Grid 12) := box19941_23_gram26_run32Rows.map Grid.ofRows
private theorem box19941_23_gram26_run32_eq : (box19941_23_gram26_run0.bind (run row19941Orientation.signs 32 0x813081b686948094615353629062b65261526052653264b160b140b16351b251b05192315021b6802130321093b886942153536261526052653264b163b1b96150212130321021535362b6526152)) = box19941_23_gram26_run32 := by decide +kernel

private def box19941_23_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram26_run32.bind (run row19941Orientation.signs 7 0x813081b686948094615353629062))).map Grid.toRows)
private def box19941_23_gram26_run64 : Option (Grid 12) := box19941_23_gram26_run64Rows.map Grid.ofRows
private theorem box19941_23_gram26_run64_eq : (box19941_23_gram26_run32.bind (run row19941Orientation.signs 7 0x813081b686948094615353629062)) = box19941_23_gram26_run64 := by decide +kernel

private theorem box19941_23_gram26_run : box19941_23_gram24_right.bind (run row19941Orientation.signs 71 0x813081b686948094615353629062b65261526052653264b160b140b16351b251b05192315021b6802130321093b886942153536261526052653264b163b1b96150212130321021535362b6526152653263b1b671b251904121306120321061b460b491842153b652b671b25184b064b021306120321060b481b321536052653263b153b150b140b1b671b731b031) = box19941_23_gram26_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x813081b686948094615353629062b65261526052653264b160b140b16351b251b05192315021b6802130321093b886942153536261526052653264b163b1b96150212130321021535362b6526152653263b1b671b251904121306120321061b460b491842153b652b671b25184b064b021306120321060b481b321536052653263b153b150b140b1b671b731b031 box19941_23_gram26_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x813081b686948094615353629062b65261526052653264b160b140b16351b251b05192315021b6802130321093b886942153536261526052653264b163b1b96150212130321021535362b6526152 box19941_23_gram26_run32_eq (box19941_23_gram26_run64_eq))

def box19941_23_gram26 : Tree 12 := .close 71 0x813081b686948094615353629062b65261526052653264b160b140b16351b251b05192315021b6802130321093b886942153536261526052653264b163b1b96150212130321021535362b6526152653263b1b671b251904121306120321061b460b491842153b652b671b25184b064b021306120321060b481b321536052653263b153b150b140b1b671b731b031
private theorem box19941_23_gram26_checked : box19941_23_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram26_run (by decide +kernel)

def box19941_23_gram24 : Tree 12 := .split 9 0x612060b4b671612060b4b671918440b184b0 1 11 (43121131988640) box19941_23_gram25 box19941_23_gram26
private theorem box19941_23_gram24_checked : box19941_23_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram24_run box19941_23_gram24_left_eq box19941_23_gram24_right_eq box19941_23_gram25_checked box19941_23_gram26_checked

def box19941_23_gram20 : Tree 12 := .split 7 0xb07370b17183817387b381b3b073 4 11 (37428029159914) box19941_23_gram21 box19941_23_gram24
private theorem box19941_23_gram20_checked : box19941_23_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram20_run box19941_23_gram20_left_eq box19941_23_gram20_right_eq box19941_23_gram21_checked box19941_23_gram24_checked

def box19941_23_gram18 : Tree 12 := .split 8 0x40b1b07370b1b073708181b3b731b031 3 11 (-151290085734444) box19941_23_gram19 box19941_23_gram20
private theorem box19941_23_gram18_checked : box19941_23_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram18_run box19941_23_gram18_left_eq box19941_23_gram18_right_eq box19941_23_gram19_checked box19941_23_gram20_checked

def box19941_23_gram14 : Tree 12 := .split 0 0x0 1 11 (37428029159914) box19941_23_gram15 box19941_23_gram18
private theorem box19941_23_gram14_checked : box19941_23_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram14_run box19941_23_gram14_left_eq box19941_23_gram14_right_eq box19941_23_gram15_checked box19941_23_gram18_checked

private def box19941_23_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram13_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_23_gram27_run0 : Option (Grid 12) := box19941_23_gram27_run0Rows.map Grid.ofRows
private theorem box19941_23_gram27_run0_eq : (box19941_23_gram13_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_23_gram27_run0 := by decide +kernel

private theorem box19941_23_gram27_run : box19941_23_gram13_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_23_gram27_run0 :=
  box19941_23_gram27_run0_eq

private def box19941_23_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram27_run0 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram27_left : Option (Grid 12) := box19941_23_gram27_leftRows.map Grid.ofRows
private theorem box19941_23_gram27_left_eq : splitChild? row19941Orientation.signs box19941_23_gram27_run0 0 0 4 11 (60200440474820) false = box19941_23_gram27_left := by decide +kernel

private def box19941_23_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram27_run0 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram27_right : Option (Grid 12) := box19941_23_gram27_rightRows.map Grid.ofRows
private theorem box19941_23_gram27_right_eq : splitChild? row19941Orientation.signs box19941_23_gram27_run0 0 0 4 11 (60200440474820) true = box19941_23_gram27_right := by decide +kernel

private def box19941_23_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram27_left.bind (run row19941Orientation.signs 1 0x70b4))).map Grid.toRows)
private def box19941_23_gram28_run0 : Option (Grid 12) := box19941_23_gram28_run0Rows.map Grid.ofRows
private theorem box19941_23_gram28_run0_eq : (box19941_23_gram27_left.bind (run row19941Orientation.signs 1 0x70b4)) = box19941_23_gram28_run0 := by decide +kernel

private theorem box19941_23_gram28_run : box19941_23_gram27_left.bind (run row19941Orientation.signs 1 0x70b4) = box19941_23_gram28_run0 :=
  box19941_23_gram28_run0_eq

private def box19941_23_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram28_run0 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram28_left : Option (Grid 12) := box19941_23_gram28_leftRows.map Grid.ofRows
private theorem box19941_23_gram28_left_eq : splitChild? row19941Orientation.signs box19941_23_gram28_run0 0 0 1 11 (37428029159914) false = box19941_23_gram28_left := by decide +kernel

private def box19941_23_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram28_run0 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram28_right : Option (Grid 12) := box19941_23_gram28_rightRows.map Grid.ofRows
private theorem box19941_23_gram28_right_eq : splitChild? row19941Orientation.signs box19941_23_gram28_run0 0 0 1 11 (37428029159914) true = box19941_23_gram28_right := by decide +kernel

private def box19941_23_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram28_left.bind (run row19941Orientation.signs 32 0x8460864064988496867560b48694653284b064b06498867563758694653285b1b671803184b064b061b0637581736052653263b140b1b671507161b075ba87b3b073b6526052a5b1b7a1b671b2517531703150212130321071baa1b4b7a4215374b153b170b1b051b731b031))).map Grid.toRows)
private def box19941_23_gram29_run0 : Option (Grid 12) := box19941_23_gram29_run0Rows.map Grid.ofRows
private theorem box19941_23_gram29_run0_eq : (box19941_23_gram28_left.bind (run row19941Orientation.signs 32 0x8460864064988496867560b48694653284b064b06498867563758694653285b1b671803184b064b061b0637581736052653263b140b1b671507161b075ba87b3b073b6526052a5b1b7a1b671b2517531703150212130321071baa1b4b7a4215374b153b170b1b051b731b031)) = box19941_23_gram29_run0 := by decide +kernel

private def box19941_23_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram29_run0.bind (run row19941Orientation.signs 22 0x8460864064988496867560b48694653284b064b06498867563758694653285b1b671803184b064b061b06375))).map Grid.toRows)
private def box19941_23_gram29_run32 : Option (Grid 12) := box19941_23_gram29_run32Rows.map Grid.ofRows
private theorem box19941_23_gram29_run32_eq : (box19941_23_gram29_run0.bind (run row19941Orientation.signs 22 0x8460864064988496867560b48694653284b064b06498867563758694653285b1b671803184b064b061b06375)) = box19941_23_gram29_run32 := by decide +kernel

private theorem box19941_23_gram29_run : box19941_23_gram28_left.bind (run row19941Orientation.signs 54 0x8460864064988496867560b48694653284b064b06498867563758694653285b1b671803184b064b061b0637581736052653263b140b1b671507161b075ba87b3b073b6526052a5b1b7a1b671b2517531703150212130321071baa1b4b7a4215374b153b170b1b051b731b031) = box19941_23_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x8460864064988496867560b48694653284b064b06498867563758694653285b1b671803184b064b061b0637581736052653263b140b1b671507161b075ba87b3b073b6526052a5b1b7a1b671b2517531703150212130321071baa1b4b7a4215374b153b170b1b051b731b031 box19941_23_gram29_run0_eq (box19941_23_gram29_run32_eq)

def box19941_23_gram29 : Tree 12 := .close 54 0x8460864064988496867560b48694653284b064b06498867563758694653285b1b671803184b064b061b0637581736052653263b140b1b671507161b075ba87b3b073b6526052a5b1b7a1b671b2517531703150212130321071baa1b4b7a4215374b153b170b1b051b731b031
private theorem box19941_23_gram29_checked : box19941_23_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram28_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram29_run (by decide +kernel)

private def box19941_23_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram28_right.bind (run row19941Orientation.signs 7 0x703174ba71baa1b470b4b731b031))).map Grid.toRows)
private def box19941_23_gram30_run0 : Option (Grid 12) := box19941_23_gram30_run0Rows.map Grid.ofRows
private theorem box19941_23_gram30_run0_eq : (box19941_23_gram28_right.bind (run row19941Orientation.signs 7 0x703174ba71baa1b470b4b731b031)) = box19941_23_gram30_run0 := by decide +kernel

private theorem box19941_23_gram30_run : box19941_23_gram28_right.bind (run row19941Orientation.signs 7 0x703174ba71baa1b470b4b731b031) = box19941_23_gram30_run0 :=
  box19941_23_gram30_run0_eq

private def box19941_23_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram30_run0 0 0 3 11 (-151290085734444) false).map Grid.toRows)
private def box19941_23_gram30_left : Option (Grid 12) := box19941_23_gram30_leftRows.map Grid.ofRows
private theorem box19941_23_gram30_left_eq : splitChild? row19941Orientation.signs box19941_23_gram30_run0 0 0 3 11 (-151290085734444) false = box19941_23_gram30_left := by decide +kernel

private def box19941_23_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram30_run0 0 0 3 11 (-151290085734444) true).map Grid.toRows)
private def box19941_23_gram30_right : Option (Grid 12) := box19941_23_gram30_rightRows.map Grid.ofRows
private theorem box19941_23_gram30_right_eq : splitChild? row19941Orientation.signs box19941_23_gram30_run0 0 0 3 11 (-151290085734444) true = box19941_23_gram30_right := by decide +kernel

private def box19941_23_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram30_left.bind (run row19941Orientation.signs 2 0xb1a7b731))).map Grid.toRows)
private def box19941_23_gram31_run0 : Option (Grid 12) := box19941_23_gram31_run0Rows.map Grid.ofRows
private theorem box19941_23_gram31_run0_eq : (box19941_23_gram30_left.bind (run row19941Orientation.signs 2 0xb1a7b731)) = box19941_23_gram31_run0 := by decide +kernel

private theorem box19941_23_gram31_run : box19941_23_gram30_left.bind (run row19941Orientation.signs 2 0xb1a7b731) = box19941_23_gram31_run0 :=
  box19941_23_gram31_run0_eq

def box19941_23_gram31 : Tree 12 := .close 2 0xb1a7b731
private theorem box19941_23_gram31_checked : box19941_23_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram31_run (by decide +kernel)

private def box19941_23_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram30_right.bind (run row19941Orientation.signs 8 0x61b4918484b064b040b1b67181b3b073))).map Grid.toRows)
private def box19941_23_gram32_run0 : Option (Grid 12) := box19941_23_gram32_run0Rows.map Grid.ofRows
private theorem box19941_23_gram32_run0_eq : (box19941_23_gram30_right.bind (run row19941Orientation.signs 8 0x61b4918484b064b040b1b67181b3b073)) = box19941_23_gram32_run0 := by decide +kernel

private theorem box19941_23_gram32_run : box19941_23_gram30_right.bind (run row19941Orientation.signs 8 0x61b4918484b064b040b1b67181b3b073) = box19941_23_gram32_run0 :=
  box19941_23_gram32_run0_eq

private def box19941_23_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram32_run0 0 0 1 11 (43121131988640) false).map Grid.toRows)
private def box19941_23_gram32_left : Option (Grid 12) := box19941_23_gram32_leftRows.map Grid.ofRows
private theorem box19941_23_gram32_left_eq : splitChild? row19941Orientation.signs box19941_23_gram32_run0 0 0 1 11 (43121131988640) false = box19941_23_gram32_left := by decide +kernel

private def box19941_23_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram32_run0 0 0 1 11 (43121131988640) true).map Grid.toRows)
private def box19941_23_gram32_right : Option (Grid 12) := box19941_23_gram32_rightRows.map Grid.ofRows
private theorem box19941_23_gram32_right_eq : splitChild? row19941Orientation.signs box19941_23_gram32_run0 0 0 1 11 (43121131988640) true = box19941_23_gram32_right := by decide +kernel

private def box19941_23_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram32_left.bind (run row19941Orientation.signs 32 0x90769785976570b4908495746074976487b36052653285b175b174b150b1b7a195419041b731753184b064b081b0637075ba71baa1b450b4a5b154b153b160b140b1b031))).map Grid.toRows)
private def box19941_23_gram33_run0 : Option (Grid 12) := box19941_23_gram33_run0Rows.map Grid.ofRows
private theorem box19941_23_gram33_run0_eq : (box19941_23_gram32_left.bind (run row19941Orientation.signs 32 0x90769785976570b4908495746074976487b36052653285b175b174b150b1b7a195419041b731753184b064b081b0637075ba71baa1b450b4a5b154b153b160b140b1b031)) = box19941_23_gram33_run0 := by decide +kernel

private def box19941_23_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram33_run0.bind (run row19941Orientation.signs 2 0x90769785))).map Grid.toRows)
private def box19941_23_gram33_run32 : Option (Grid 12) := box19941_23_gram33_run32Rows.map Grid.ofRows
private theorem box19941_23_gram33_run32_eq : (box19941_23_gram33_run0.bind (run row19941Orientation.signs 2 0x90769785)) = box19941_23_gram33_run32 := by decide +kernel

private theorem box19941_23_gram33_run : box19941_23_gram32_left.bind (run row19941Orientation.signs 34 0x90769785976570b4908495746074976487b36052653285b175b174b150b1b7a195419041b731753184b064b081b0637075ba71baa1b450b4a5b154b153b160b140b1b031) = box19941_23_gram33_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x90769785976570b4908495746074976487b36052653285b175b174b150b1b7a195419041b731753184b064b081b0637075ba71baa1b450b4a5b154b153b160b140b1b031 box19941_23_gram33_run0_eq (box19941_23_gram33_run32_eq)

def box19941_23_gram33 : Tree 12 := .close 34 0x90769785976570b4908495746074976487b36052653285b175b174b150b1b7a195419041b731753184b064b081b0637075ba71baa1b450b4a5b154b153b160b140b1b031
private theorem box19941_23_gram33_checked : box19941_23_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram32_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram33_run (by decide +kernel)

private def box19941_23_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram32_right.bind (run row19941Orientation.signs 11 0xa17474b1b7a1b7a474b174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_23_gram34_run0 : Option (Grid 12) := box19941_23_gram34_run0Rows.map Grid.ofRows
private theorem box19941_23_gram34_run0_eq : (box19941_23_gram32_right.bind (run row19941Orientation.signs 11 0xa17474b1b7a1b7a474b174ba71baa1b4b7a474b1b731)) = box19941_23_gram34_run0 := by decide +kernel

private theorem box19941_23_gram34_run : box19941_23_gram32_right.bind (run row19941Orientation.signs 11 0xa17474b1b7a1b7a474b174ba71baa1b4b7a474b1b731) = box19941_23_gram34_run0 :=
  box19941_23_gram34_run0_eq

def box19941_23_gram34 : Tree 12 := .close 11 0xa17474b1b7a1b7a474b174ba71baa1b4b7a474b1b731
private theorem box19941_23_gram34_checked : box19941_23_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram34_run (by decide +kernel)

def box19941_23_gram32 : Tree 12 := .split 8 0x61b4918484b064b040b1b67181b3b073 1 11 (43121131988640) box19941_23_gram33 box19941_23_gram34
private theorem box19941_23_gram32_checked : box19941_23_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram30_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram32_run box19941_23_gram32_left_eq box19941_23_gram32_right_eq box19941_23_gram33_checked box19941_23_gram34_checked

def box19941_23_gram30 : Tree 12 := .split 7 0x703174ba71baa1b470b4b731b031 3 11 (-151290085734444) box19941_23_gram31 box19941_23_gram32
private theorem box19941_23_gram30_checked : box19941_23_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram28_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram30_run box19941_23_gram30_left_eq box19941_23_gram30_right_eq box19941_23_gram31_checked box19941_23_gram32_checked

def box19941_23_gram28 : Tree 12 := .split 1 0x70b4 1 11 (37428029159914) box19941_23_gram29 box19941_23_gram30
private theorem box19941_23_gram28_checked : box19941_23_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram27_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram28_run box19941_23_gram28_left_eq box19941_23_gram28_right_eq box19941_23_gram29_checked box19941_23_gram30_checked

private def box19941_23_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram27_right.bind (run row19941Orientation.signs 8 0xb174b17374b1b7a174baa1b4b7a474b1))).map Grid.toRows)
private def box19941_23_gram35_run0 : Option (Grid 12) := box19941_23_gram35_run0Rows.map Grid.ofRows
private theorem box19941_23_gram35_run0_eq : (box19941_23_gram27_right.bind (run row19941Orientation.signs 8 0xb174b17374b1b7a174baa1b4b7a474b1)) = box19941_23_gram35_run0 := by decide +kernel

private theorem box19941_23_gram35_run : box19941_23_gram27_right.bind (run row19941Orientation.signs 8 0xb174b17374b1b7a174baa1b4b7a474b1) = box19941_23_gram35_run0 :=
  box19941_23_gram35_run0_eq

def box19941_23_gram35 : Tree 12 := .close 8 0xb174b17374b1b7a174baa1b4b7a474b1
private theorem box19941_23_gram35_checked : box19941_23_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram35_run (by decide +kernel)

def box19941_23_gram27 : Tree 12 := .split 1 0x74ba 4 11 (60200440474820) box19941_23_gram28 box19941_23_gram35
private theorem box19941_23_gram27_checked : box19941_23_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram27_run box19941_23_gram27_left_eq box19941_23_gram27_right_eq box19941_23_gram28_checked box19941_23_gram35_checked

def box19941_23_gram13 : Tree 12 := .split 7 0x8173615393b887b381b3b731b031 4 11 (48814234817367) box19941_23_gram14 box19941_23_gram27
theorem box19941_23_gram13_checked : box19941_23_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram13_run box19941_23_gram13_left_eq box19941_23_gram13_right_eq box19941_23_gram14_checked box19941_23_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
