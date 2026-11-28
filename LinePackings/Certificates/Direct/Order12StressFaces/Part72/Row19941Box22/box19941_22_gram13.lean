module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_22_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram12_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_22_gram13_run0 : Option (Grid 12) := box19941_22_gram13_run0Rows.map Grid.ofRows
private theorem box19941_22_gram13_run0_eq : (box19941_22_gram12_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_22_gram13_run0 := by decide +kernel

private theorem box19941_22_gram13_run : box19941_22_gram12_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_22_gram13_run0 :=
  box19941_22_gram13_run0_eq

private def box19941_22_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram13_run0 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram13_left : Option (Grid 12) := box19941_22_gram13_leftRows.map Grid.ofRows
private theorem box19941_22_gram13_left_eq : splitChild? row19941Orientation.signs box19941_22_gram13_run0 0 0 4 11 (48313523612990) false = box19941_22_gram13_left := by decide +kernel

private def box19941_22_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram13_run0 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram13_right : Option (Grid 12) := box19941_22_gram13_rightRows.map Grid.ofRows
private theorem box19941_22_gram13_right_eq : splitChild? row19941Orientation.signs box19941_22_gram13_run0 0 0 4 11 (48313523612990) true = box19941_22_gram13_right := by decide +kernel

private theorem box19941_22_gram14_run : box19941_22_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram13_left

private def box19941_22_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram13_left 0 0 3 11 (-150992513048509) false).map Grid.toRows)
private def box19941_22_gram14_left : Option (Grid 12) := box19941_22_gram14_leftRows.map Grid.ofRows
private theorem box19941_22_gram14_left_eq : splitChild? row19941Orientation.signs box19941_22_gram13_left 0 0 3 11 (-150992513048509) false = box19941_22_gram14_left := by decide +kernel

private def box19941_22_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram13_left 0 0 3 11 (-150992513048509) true).map Grid.toRows)
private def box19941_22_gram14_right : Option (Grid 12) := box19941_22_gram14_rightRows.map Grid.ofRows
private theorem box19941_22_gram14_right_eq : splitChild? row19941Orientation.signs box19941_22_gram13_left 0 0 3 11 (-150992513048509) true = box19941_22_gram14_right := by decide +kernel

private def box19941_22_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram14_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_22_gram15_run0 : Option (Grid 12) := box19941_22_gram15_run0Rows.map Grid.ofRows
private theorem box19941_22_gram15_run0_eq : (box19941_22_gram14_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_22_gram15_run0 := by decide +kernel

private theorem box19941_22_gram15_run : box19941_22_gram14_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_22_gram15_run0 :=
  box19941_22_gram15_run0_eq

private def box19941_22_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram15_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram15_left : Option (Grid 12) := box19941_22_gram15_leftRows.map Grid.ofRows
private theorem box19941_22_gram15_left_eq : splitChild? row19941Orientation.signs box19941_22_gram15_run0 0 0 1 11 (36904747009044) false = box19941_22_gram15_left := by decide +kernel

private def box19941_22_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram15_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram15_right : Option (Grid 12) := box19941_22_gram15_rightRows.map Grid.ofRows
private theorem box19941_22_gram15_right_eq : splitChild? row19941Orientation.signs box19941_22_gram15_run0 0 0 1 11 (36904747009044) true = box19941_22_gram15_right := by decide +kernel

private def box19941_22_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram15_left.bind (run row19941Orientation.signs 32 0x64988496869464b1b67186b084b0612061b460b421535362b652b0526052653240b1b671b251502164b0213063206120321060b4b0732153b65253b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram16_run0 : Option (Grid 12) := box19941_22_gram16_run0Rows.map Grid.ofRows
private theorem box19941_22_gram16_run0_eq : (box19941_22_gram15_left.bind (run row19941Orientation.signs 32 0x64988496869464b1b67186b084b0612061b460b421535362b652b0526052653240b1b671b251502164b0213063206120321060b4b0732153b65253b170b140b1b671b251b731b031)) = box19941_22_gram16_run0 := by decide +kernel

private def box19941_22_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram16_run0.bind (run row19941Orientation.signs 4 0x64988496869464b1))).map Grid.toRows)
private def box19941_22_gram16_run32 : Option (Grid 12) := box19941_22_gram16_run32Rows.map Grid.ofRows
private theorem box19941_22_gram16_run32_eq : (box19941_22_gram16_run0.bind (run row19941Orientation.signs 4 0x64988496869464b1)) = box19941_22_gram16_run32 := by decide +kernel

private theorem box19941_22_gram16_run : box19941_22_gram15_left.bind (run row19941Orientation.signs 36 0x64988496869464b1b67186b084b0612061b460b421535362b652b0526052653240b1b671b251502164b0213063206120321060b4b0732153b65253b170b140b1b671b251b731b031) = box19941_22_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x64988496869464b1b67186b084b0612061b460b421535362b652b0526052653240b1b671b251502164b0213063206120321060b4b0732153b65253b170b140b1b671b251b731b031 box19941_22_gram16_run0_eq (box19941_22_gram16_run32_eq)

def box19941_22_gram16 : Tree 12 := .close 36 0x64988496869464b1b67186b084b0612061b460b421535362b652b0526052653240b1b671b251502164b0213063206120321060b4b0732153b65253b170b140b1b671b251b731b031
private theorem box19941_22_gram16_checked : box19941_22_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram16_run (by decide +kernel)

private def box19941_22_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram15_right.bind (run row19941Orientation.signs 30 0x1053536253615021213061203210637561b460b4215353626052653263b1b6717531502121306120321060b42153b65253b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram17_run0 : Option (Grid 12) := box19941_22_gram17_run0Rows.map Grid.ofRows
private theorem box19941_22_gram17_run0_eq : (box19941_22_gram15_right.bind (run row19941Orientation.signs 30 0x1053536253615021213061203210637561b460b4215353626052653263b1b6717531502121306120321060b42153b65253b140b1b671b251b731b031)) = box19941_22_gram17_run0 := by decide +kernel

private theorem box19941_22_gram17_run : box19941_22_gram15_right.bind (run row19941Orientation.signs 30 0x1053536253615021213061203210637561b460b4215353626052653263b1b6717531502121306120321060b42153b65253b140b1b671b251b731b031) = box19941_22_gram17_run0 :=
  box19941_22_gram17_run0_eq

def box19941_22_gram17 : Tree 12 := .close 30 0x1053536253615021213061203210637561b460b4215353626052653263b1b6717531502121306120321060b42153b65253b140b1b671b251b731b031
private theorem box19941_22_gram17_checked : box19941_22_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram17_run (by decide +kernel)

def box19941_22_gram15 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (36904747009044) box19941_22_gram16 box19941_22_gram17
private theorem box19941_22_gram15_checked : box19941_22_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram15_run box19941_22_gram15_left_eq box19941_22_gram15_right_eq box19941_22_gram16_checked box19941_22_gram17_checked

private def box19941_22_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram14_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3))).map Grid.toRows)
private def box19941_22_gram18_run0 : Option (Grid 12) := box19941_22_gram18_run0Rows.map Grid.ofRows
private theorem box19941_22_gram18_run0_eq : (box19941_22_gram14_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3)) = box19941_22_gram18_run0 := by decide +kernel

private theorem box19941_22_gram18_run : box19941_22_gram14_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3) = box19941_22_gram18_run0 :=
  box19941_22_gram18_run0_eq

private def box19941_22_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram18_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram18_left : Option (Grid 12) := box19941_22_gram18_leftRows.map Grid.ofRows
private theorem box19941_22_gram18_left_eq : splitChild? row19941Orientation.signs box19941_22_gram18_run0 0 0 1 11 (36904747009044) false = box19941_22_gram18_left := by decide +kernel

private def box19941_22_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram18_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram18_right : Option (Grid 12) := box19941_22_gram18_rightRows.map Grid.ofRows
private theorem box19941_22_gram18_right_eq : splitChild? row19941Orientation.signs box19941_22_gram18_run0 0 0 1 11 (36904747009044) true = box19941_22_gram18_right := by decide +kernel

private def box19941_22_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram18_left.bind (run row19941Orientation.signs 32 0x8130809490626094924390439062605242b160b1b671903150212130321093b861b0b9402130321061b44253215392439062605242b160b1b671b2519041502161b02130321061b491842153924342b1b67184b064b061b021304253b65243b180314310321081b354b153b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram19_run0 : Option (Grid 12) := box19941_22_gram19_run0Rows.map Grid.ofRows
private theorem box19941_22_gram19_run0_eq : (box19941_22_gram18_left.bind (run row19941Orientation.signs 32 0x8130809490626094924390439062605242b160b1b671903150212130321093b861b0b9402130321061b44253215392439062605242b160b1b671b2519041502161b02130321061b491842153924342b1b67184b064b061b021304253b65243b180314310321081b354b153b140b1b671b251b731b031)) = box19941_22_gram19_run0 := by decide +kernel

private def box19941_22_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram19_run0.bind (run row19941Orientation.signs 27 0x8130809490626094924390439062605242b160b1b671903150212130321093b861b0b9402130321061b44253215392439062605242b1))).map Grid.toRows)
private def box19941_22_gram19_run32 : Option (Grid 12) := box19941_22_gram19_run32Rows.map Grid.ofRows
private theorem box19941_22_gram19_run32_eq : (box19941_22_gram19_run0.bind (run row19941Orientation.signs 27 0x8130809490626094924390439062605242b160b1b671903150212130321093b861b0b9402130321061b44253215392439062605242b1)) = box19941_22_gram19_run32 := by decide +kernel

private theorem box19941_22_gram19_run : box19941_22_gram18_left.bind (run row19941Orientation.signs 59 0x8130809490626094924390439062605242b160b1b671903150212130321093b861b0b9402130321061b44253215392439062605242b160b1b671b2519041502161b02130321061b491842153924342b1b67184b064b061b021304253b65243b180314310321081b354b153b140b1b671b251b731b031) = box19941_22_gram19_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x8130809490626094924390439062605242b160b1b671903150212130321093b861b0b9402130321061b44253215392439062605242b160b1b671b2519041502161b02130321061b491842153924342b1b67184b064b061b021304253b65243b180314310321081b354b153b140b1b671b251b731b031 box19941_22_gram19_run0_eq (box19941_22_gram19_run32_eq)

def box19941_22_gram19 : Tree 12 := .close 59 0x8130809490626094924390439062605242b160b1b671903150212130321093b861b0b9402130321061b44253215392439062605242b160b1b671b2519041502161b02130321061b491842153924342b1b67184b064b061b021304253b65243b180314310321081b354b153b140b1b671b251b731b031
private theorem box19941_22_gram19_checked : box19941_22_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram19_run (by decide +kernel)

private def box19941_22_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram18_right.bind (run row19941Orientation.signs 14 0xb07370b1b07370b1b07370b17183b07381b3b65270b1b251b731b031))).map Grid.toRows)
private def box19941_22_gram20_run0 : Option (Grid 12) := box19941_22_gram20_run0Rows.map Grid.ofRows
private theorem box19941_22_gram20_run0_eq : (box19941_22_gram18_right.bind (run row19941Orientation.signs 14 0xb07370b1b07370b1b07370b17183b07381b3b65270b1b251b731b031)) = box19941_22_gram20_run0 := by decide +kernel

private theorem box19941_22_gram20_run : box19941_22_gram18_right.bind (run row19941Orientation.signs 14 0xb07370b1b07370b1b07370b17183b07381b3b65270b1b251b731b031) = box19941_22_gram20_run0 :=
  box19941_22_gram20_run0_eq

private def box19941_22_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram20_run0 0 0 4 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram20_left : Option (Grid 12) := box19941_22_gram20_leftRows.map Grid.ofRows
private theorem box19941_22_gram20_left_eq : splitChild? row19941Orientation.signs box19941_22_gram20_run0 0 0 4 11 (36904747009044) false = box19941_22_gram20_left := by decide +kernel

private def box19941_22_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram20_run0 0 0 4 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram20_right : Option (Grid 12) := box19941_22_gram20_rightRows.map Grid.ofRows
private theorem box19941_22_gram20_right_eq : splitChild? row19941Orientation.signs box19941_22_gram20_run0 0 0 4 11 (36904747009044) true = box19941_22_gram20_right := by decide +kernel

private def box19941_22_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram20_left.bind (run row19941Orientation.signs 13 0x612060b4b671612060b4b671612060b4b67184b0431054b140b1))).map Grid.toRows)
private def box19941_22_gram21_run0 : Option (Grid 12) := box19941_22_gram21_run0Rows.map Grid.ofRows
private theorem box19941_22_gram21_run0_eq : (box19941_22_gram20_left.bind (run row19941Orientation.signs 13 0x612060b4b671612060b4b671612060b4b67184b0431054b140b1)) = box19941_22_gram21_run0 := by decide +kernel

private theorem box19941_22_gram21_run : box19941_22_gram20_left.bind (run row19941Orientation.signs 13 0x612060b4b671612060b4b671612060b4b67184b0431054b140b1) = box19941_22_gram21_run0 :=
  box19941_22_gram21_run0_eq

private def box19941_22_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram21_run0 0 0 3 11 (-145288124746536) false).map Grid.toRows)
private def box19941_22_gram21_left : Option (Grid 12) := box19941_22_gram21_leftRows.map Grid.ofRows
private theorem box19941_22_gram21_left_eq : splitChild? row19941Orientation.signs box19941_22_gram21_run0 0 0 3 11 (-145288124746536) false = box19941_22_gram21_left := by decide +kernel

private def box19941_22_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram21_run0 0 0 3 11 (-145288124746536) true).map Grid.toRows)
private def box19941_22_gram21_right : Option (Grid 12) := box19941_22_gram21_rightRows.map Grid.ofRows
private theorem box19941_22_gram21_right_eq : splitChild? row19941Orientation.signs box19941_22_gram21_run0 0 0 3 11 (-145288124746536) true = box19941_22_gram21_right := by decide +kernel

private def box19941_22_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram21_left.bind (run row19941Orientation.signs 32 0x8130809490626052923150212130321093b860b4918421535362b671b96184b021306120321061b460b49184718381732153b6526052653264b163b140b1b671b251502184b021306120321061b460b487b381b3b073215364b153b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram22_run0 : Option (Grid 12) := box19941_22_gram22_run0Rows.map Grid.ofRows
private theorem box19941_22_gram22_run0_eq : (box19941_22_gram21_left.bind (run row19941Orientation.signs 32 0x8130809490626052923150212130321093b860b4918421535362b671b96184b021306120321061b460b49184718381732153b6526052653264b163b140b1b671b251502184b021306120321061b460b487b381b3b073215364b153b1b671b731b031)) = box19941_22_gram22_run0 := by decide +kernel

private def box19941_22_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram22_run0.bind (run row19941Orientation.signs 17 0x8130809490626052923150212130321093b860b4918421535362b671b96184b02130))).map Grid.toRows)
private def box19941_22_gram22_run32 : Option (Grid 12) := box19941_22_gram22_run32Rows.map Grid.ofRows
private theorem box19941_22_gram22_run32_eq : (box19941_22_gram22_run0.bind (run row19941Orientation.signs 17 0x8130809490626052923150212130321093b860b4918421535362b671b96184b02130)) = box19941_22_gram22_run32 := by decide +kernel

private theorem box19941_22_gram22_run : box19941_22_gram21_left.bind (run row19941Orientation.signs 49 0x8130809490626052923150212130321093b860b4918421535362b671b96184b021306120321061b460b49184718381732153b6526052653264b163b140b1b671b251502184b021306120321061b460b487b381b3b073215364b153b1b671b731b031) = box19941_22_gram22_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x8130809490626052923150212130321093b860b4918421535362b671b96184b021306120321061b460b49184718381732153b6526052653264b163b140b1b671b251502184b021306120321061b460b487b381b3b073215364b153b1b671b731b031 box19941_22_gram22_run0_eq (box19941_22_gram22_run32_eq)

def box19941_22_gram22 : Tree 12 := .close 49 0x8130809490626052923150212130321093b860b4918421535362b671b96184b021306120321061b460b49184718381732153b6526052653264b163b140b1b671b251502184b021306120321061b460b487b381b3b073215364b153b1b671b731b031
private theorem box19941_22_gram22_checked : box19941_22_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram22_run (by decide +kernel)

private def box19941_22_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram21_right.bind (run row19941Orientation.signs 20 0x8130809490626052653263b150b153419041923193b860b450b4918484b381b3b94343b140b1b031))).map Grid.toRows)
private def box19941_22_gram23_run0 : Option (Grid 12) := box19941_22_gram23_run0Rows.map Grid.ofRows
private theorem box19941_22_gram23_run0_eq : (box19941_22_gram21_right.bind (run row19941Orientation.signs 20 0x8130809490626052653263b150b153419041923193b860b450b4918484b381b3b94343b140b1b031)) = box19941_22_gram23_run0 := by decide +kernel

private theorem box19941_22_gram23_run : box19941_22_gram21_right.bind (run row19941Orientation.signs 20 0x8130809490626052653263b150b153419041923193b860b450b4918484b381b3b94343b140b1b031) = box19941_22_gram23_run0 :=
  box19941_22_gram23_run0_eq

def box19941_22_gram23 : Tree 12 := .close 20 0x8130809490626052653263b150b153419041923193b860b450b4918484b381b3b94343b140b1b031
private theorem box19941_22_gram23_checked : box19941_22_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram23_run (by decide +kernel)

def box19941_22_gram21 : Tree 12 := .split 13 0x612060b4b671612060b4b671612060b4b67184b0431054b140b1 3 11 (-145288124746536) box19941_22_gram22 box19941_22_gram23
private theorem box19941_22_gram21_checked : box19941_22_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram21_run box19941_22_gram21_left_eq box19941_22_gram21_right_eq box19941_22_gram22_checked box19941_22_gram23_checked

private def box19941_22_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram20_right.bind (run row19941Orientation.signs 2 0xb67154b1))).map Grid.toRows)
private def box19941_22_gram24_run0 : Option (Grid 12) := box19941_22_gram24_run0Rows.map Grid.ofRows
private theorem box19941_22_gram24_run0_eq : (box19941_22_gram20_right.bind (run row19941Orientation.signs 2 0xb67154b1)) = box19941_22_gram24_run0 := by decide +kernel

private theorem box19941_22_gram24_run : box19941_22_gram20_right.bind (run row19941Orientation.signs 2 0xb67154b1) = box19941_22_gram24_run0 :=
  box19941_22_gram24_run0_eq

private def box19941_22_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram24_run0 0 0 3 11 (-145288124746536) false).map Grid.toRows)
private def box19941_22_gram24_left : Option (Grid 12) := box19941_22_gram24_leftRows.map Grid.ofRows
private theorem box19941_22_gram24_left_eq : splitChild? row19941Orientation.signs box19941_22_gram24_run0 0 0 3 11 (-145288124746536) false = box19941_22_gram24_left := by decide +kernel

private def box19941_22_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram24_run0 0 0 3 11 (-145288124746536) true).map Grid.toRows)
private def box19941_22_gram24_right : Option (Grid 12) := box19941_22_gram24_rightRows.map Grid.ofRows
private theorem box19941_22_gram24_right_eq : splitChild? row19941Orientation.signs box19941_22_gram24_run0 0 0 3 11 (-145288124746536) true = box19941_22_gram24_right := by decide +kernel

private def box19941_22_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram24_left.bind (run row19941Orientation.signs 32 0x809490626052923150212130321093b860b42153b680b94021303210869491842153536290626052653264b19231502184b021306120321061b460b4918481732153605264b163b140b1b671502184b021306120321093b860b487b381b3b073215353b140b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram25_run0 : Option (Grid 12) := box19941_22_gram25_run0Rows.map Grid.ofRows
private theorem box19941_22_gram25_run0_eq : (box19941_22_gram24_left.bind (run row19941Orientation.signs 32 0x809490626052923150212130321093b860b42153b680b94021303210869491842153536290626052653264b19231502184b021306120321061b460b4918481732153605264b163b140b1b671502184b021306120321093b860b487b381b3b073215353b140b1b671b731b031)) = box19941_22_gram25_run0 := by decide +kernel

private def box19941_22_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram25_run0.bind (run row19941Orientation.signs 22 0x809490626052923150212130321093b860b42153b680b94021303210869491842153536290626052653264b1))).map Grid.toRows)
private def box19941_22_gram25_run32 : Option (Grid 12) := box19941_22_gram25_run32Rows.map Grid.ofRows
private theorem box19941_22_gram25_run32_eq : (box19941_22_gram25_run0.bind (run row19941Orientation.signs 22 0x809490626052923150212130321093b860b42153b680b94021303210869491842153536290626052653264b1)) = box19941_22_gram25_run32 := by decide +kernel

private theorem box19941_22_gram25_run : box19941_22_gram24_left.bind (run row19941Orientation.signs 54 0x809490626052923150212130321093b860b42153b680b94021303210869491842153536290626052653264b19231502184b021306120321061b460b4918481732153605264b163b140b1b671502184b021306120321093b860b487b381b3b073215353b140b1b671b731b031) = box19941_22_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x809490626052923150212130321093b860b42153b680b94021303210869491842153536290626052653264b19231502184b021306120321061b460b4918481732153605264b163b140b1b671502184b021306120321093b860b487b381b3b073215353b140b1b671b731b031 box19941_22_gram25_run0_eq (box19941_22_gram25_run32_eq)

def box19941_22_gram25 : Tree 12 := .close 54 0x809490626052923150212130321093b860b42153b680b94021303210869491842153536290626052653264b19231502184b021306120321061b460b4918481732153605264b163b140b1b671502184b021306120321093b860b487b381b3b073215353b140b1b671b731b031
private theorem box19941_22_gram25_checked : box19941_22_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram25_run (by decide +kernel)

private def box19941_22_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram24_right.bind (run row19941Orientation.signs 32 0x65406530631063b86498849661b460b4869450626052653260b16351534186b084b064b061b0b68061b486946052653263b143b150b1b671803184b064b061b0431050b481b340b1b031))).map Grid.toRows)
private def box19941_22_gram26_run0 : Option (Grid 12) := box19941_22_gram26_run0Rows.map Grid.ofRows
private theorem box19941_22_gram26_run0_eq : (box19941_22_gram24_right.bind (run row19941Orientation.signs 32 0x65406530631063b86498849661b460b4869450626052653260b16351534186b084b064b061b0b68061b486946052653263b143b150b1b671803184b064b061b0431050b481b340b1b031)) = box19941_22_gram26_run0 := by decide +kernel

private def box19941_22_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram26_run0.bind (run row19941Orientation.signs 5 0x65406530631063b86498))).map Grid.toRows)
private def box19941_22_gram26_run32 : Option (Grid 12) := box19941_22_gram26_run32Rows.map Grid.ofRows
private theorem box19941_22_gram26_run32_eq : (box19941_22_gram26_run0.bind (run row19941Orientation.signs 5 0x65406530631063b86498)) = box19941_22_gram26_run32 := by decide +kernel

private theorem box19941_22_gram26_run : box19941_22_gram24_right.bind (run row19941Orientation.signs 37 0x65406530631063b86498849661b460b4869450626052653260b16351534186b084b064b061b0b68061b486946052653263b143b150b1b671803184b064b061b0431050b481b340b1b031) = box19941_22_gram26_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x65406530631063b86498849661b460b4869450626052653260b16351534186b084b064b061b0b68061b486946052653263b143b150b1b671803184b064b061b0431050b481b340b1b031 box19941_22_gram26_run0_eq (box19941_22_gram26_run32_eq)

def box19941_22_gram26 : Tree 12 := .close 37 0x65406530631063b86498849661b460b4869450626052653260b16351534186b084b064b061b0b68061b486946052653263b143b150b1b671803184b064b061b0431050b481b340b1b031
private theorem box19941_22_gram26_checked : box19941_22_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram26_run (by decide +kernel)

def box19941_22_gram24 : Tree 12 := .split 2 0xb67154b1 3 11 (-145288124746536) box19941_22_gram25 box19941_22_gram26
private theorem box19941_22_gram24_checked : box19941_22_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram24_run box19941_22_gram24_left_eq box19941_22_gram24_right_eq box19941_22_gram25_checked box19941_22_gram26_checked

def box19941_22_gram20 : Tree 12 := .split 14 0xb07370b1b07370b1b07370b17183b07381b3b65270b1b251b731b031 4 11 (36904747009044) box19941_22_gram21 box19941_22_gram24
private theorem box19941_22_gram20_checked : box19941_22_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram20_run box19941_22_gram20_left_eq box19941_22_gram20_right_eq box19941_22_gram21_checked box19941_22_gram24_checked

def box19941_22_gram18 : Tree 12 := .split 5 0x8173b073708187b381b3 1 11 (36904747009044) box19941_22_gram19 box19941_22_gram20
private theorem box19941_22_gram18_checked : box19941_22_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram18_run box19941_22_gram18_left_eq box19941_22_gram18_right_eq box19941_22_gram19_checked box19941_22_gram20_checked

def box19941_22_gram14 : Tree 12 := .split 0 0x0 3 11 (-150992513048509) box19941_22_gram15 box19941_22_gram18
private theorem box19941_22_gram14_checked : box19941_22_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram14_run box19941_22_gram14_left_eq box19941_22_gram14_right_eq box19941_22_gram15_checked box19941_22_gram18_checked

private def box19941_22_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram13_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_22_gram27_run0 : Option (Grid 12) := box19941_22_gram27_run0Rows.map Grid.ofRows
private theorem box19941_22_gram27_run0_eq : (box19941_22_gram13_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_22_gram27_run0 := by decide +kernel

private theorem box19941_22_gram27_run : box19941_22_gram13_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_22_gram27_run0 :=
  box19941_22_gram27_run0_eq

private def box19941_22_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram27_run0 0 0 3 11 (-150992513048509) false).map Grid.toRows)
private def box19941_22_gram27_left : Option (Grid 12) := box19941_22_gram27_leftRows.map Grid.ofRows
private theorem box19941_22_gram27_left_eq : splitChild? row19941Orientation.signs box19941_22_gram27_run0 0 0 3 11 (-150992513048509) false = box19941_22_gram27_left := by decide +kernel

private def box19941_22_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram27_run0 0 0 3 11 (-150992513048509) true).map Grid.toRows)
private def box19941_22_gram27_right : Option (Grid 12) := box19941_22_gram27_rightRows.map Grid.ofRows
private theorem box19941_22_gram27_right_eq : splitChild? row19941Orientation.signs box19941_22_gram27_run0 0 0 3 11 (-150992513048509) true = box19941_22_gram27_right := by decide +kernel

private def box19941_22_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram27_left.bind (run row19941Orientation.signs 3 0x74ba71bab731))).map Grid.toRows)
private def box19941_22_gram28_run0 : Option (Grid 12) := box19941_22_gram28_run0Rows.map Grid.ofRows
private theorem box19941_22_gram28_run0_eq : (box19941_22_gram27_left.bind (run row19941Orientation.signs 3 0x74ba71bab731)) = box19941_22_gram28_run0 := by decide +kernel

private theorem box19941_22_gram28_run : box19941_22_gram27_left.bind (run row19941Orientation.signs 3 0x74ba71bab731) = box19941_22_gram28_run0 :=
  box19941_22_gram28_run0_eq

private def box19941_22_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram28_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram28_left : Option (Grid 12) := box19941_22_gram28_leftRows.map Grid.ofRows
private theorem box19941_22_gram28_left_eq : splitChild? row19941Orientation.signs box19941_22_gram28_run0 0 0 4 11 (59722300216936) false = box19941_22_gram28_left := by decide +kernel

private def box19941_22_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram28_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram28_right : Option (Grid 12) := box19941_22_gram28_rightRows.map Grid.ofRows
private theorem box19941_22_gram28_right_eq : splitChild? row19941Orientation.signs box19941_22_gram28_run0 0 0 4 11 (59722300216936) true = box19941_22_gram28_right := by decide +kernel

private theorem box19941_22_gram29_run : box19941_22_gram28_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram28_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram28_left

private def box19941_22_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram28_left 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram29_left : Option (Grid 12) := box19941_22_gram29_leftRows.map Grid.ofRows
private theorem box19941_22_gram29_left_eq : splitChild? row19941Orientation.signs box19941_22_gram28_left 0 0 1 11 (36904747009044) false = box19941_22_gram29_left := by decide +kernel

private def box19941_22_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram28_left 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram29_right : Option (Grid 12) := box19941_22_gram29_rightRows.map Grid.ofRows
private theorem box19941_22_gram29_right_eq : splitChild? row19941Orientation.signs box19941_22_gram28_left 0 0 1 11 (36904747009044) true = box19941_22_gram29_right := by decide +kernel

private def box19941_22_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram29_left.bind (run row19941Orientation.signs 6 0xb7a1b74174baa1b4b7a474b1))).map Grid.toRows)
private def box19941_22_gram30_run0 : Option (Grid 12) := box19941_22_gram30_run0Rows.map Grid.ofRows
private theorem box19941_22_gram30_run0_eq : (box19941_22_gram29_left.bind (run row19941Orientation.signs 6 0xb7a1b74174baa1b4b7a474b1)) = box19941_22_gram30_run0 := by decide +kernel

private theorem box19941_22_gram30_run : box19941_22_gram29_left.bind (run row19941Orientation.signs 6 0xb7a1b74174baa1b4b7a474b1) = box19941_22_gram30_run0 :=
  box19941_22_gram30_run0_eq

def box19941_22_gram30 : Tree 12 := .close 6 0xb7a1b74174baa1b4b7a474b1
private theorem box19941_22_gram30_checked : box19941_22_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram29_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram30_run (by decide +kernel)

private def box19941_22_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram29_right.bind (run row19941Orientation.signs 3 0xb1a7a1b4b731))).map Grid.toRows)
private def box19941_22_gram31_run0 : Option (Grid 12) := box19941_22_gram31_run0Rows.map Grid.ofRows
private theorem box19941_22_gram31_run0_eq : (box19941_22_gram29_right.bind (run row19941Orientation.signs 3 0xb1a7a1b4b731)) = box19941_22_gram31_run0 := by decide +kernel

private theorem box19941_22_gram31_run : box19941_22_gram29_right.bind (run row19941Orientation.signs 3 0xb1a7a1b4b731) = box19941_22_gram31_run0 :=
  box19941_22_gram31_run0_eq

def box19941_22_gram31 : Tree 12 := .close 3 0xb1a7a1b4b731
private theorem box19941_22_gram31_checked : box19941_22_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram29_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram31_run (by decide +kernel)

def box19941_22_gram29 : Tree 12 := .split 0 0x0 1 11 (36904747009044) box19941_22_gram30 box19941_22_gram31
private theorem box19941_22_gram29_checked : box19941_22_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram28_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram29_run box19941_22_gram29_left_eq box19941_22_gram29_right_eq box19941_22_gram30_checked box19941_22_gram31_checked

private def box19941_22_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram28_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_22_gram32_run0 : Option (Grid 12) := box19941_22_gram32_run0Rows.map Grid.ofRows
private theorem box19941_22_gram32_run0_eq : (box19941_22_gram28_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1)) = box19941_22_gram32_run0 := by decide +kernel

private theorem box19941_22_gram32_run : box19941_22_gram28_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1) = box19941_22_gram32_run0 :=
  box19941_22_gram32_run0_eq

def box19941_22_gram32 : Tree 12 := .close 4 0xb1a7a1b4b7a474b1
private theorem box19941_22_gram32_checked : box19941_22_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram28_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram32_run (by decide +kernel)

def box19941_22_gram28 : Tree 12 := .split 3 0x74ba71bab731 4 11 (59722300216936) box19941_22_gram29 box19941_22_gram32
private theorem box19941_22_gram28_checked : box19941_22_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram27_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram28_run box19941_22_gram28_left_eq box19941_22_gram28_right_eq box19941_22_gram29_checked box19941_22_gram32_checked

private def box19941_22_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram27_right.bind (run row19941Orientation.signs 4 0x8173708187b381b3))).map Grid.toRows)
private def box19941_22_gram33_run0 : Option (Grid 12) := box19941_22_gram33_run0Rows.map Grid.ofRows
private theorem box19941_22_gram33_run0_eq : (box19941_22_gram27_right.bind (run row19941Orientation.signs 4 0x8173708187b381b3)) = box19941_22_gram33_run0 := by decide +kernel

private theorem box19941_22_gram33_run : box19941_22_gram27_right.bind (run row19941Orientation.signs 4 0x8173708187b381b3) = box19941_22_gram33_run0 :=
  box19941_22_gram33_run0_eq

private def box19941_22_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram33_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram33_left : Option (Grid 12) := box19941_22_gram33_leftRows.map Grid.ofRows
private theorem box19941_22_gram33_left_eq : splitChild? row19941Orientation.signs box19941_22_gram33_run0 0 0 4 11 (59722300216936) false = box19941_22_gram33_left := by decide +kernel

private def box19941_22_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram33_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram33_right : Option (Grid 12) := box19941_22_gram33_rightRows.map Grid.ofRows
private theorem box19941_22_gram33_right_eq : splitChild? row19941Orientation.signs box19941_22_gram33_run0 0 0 4 11 (59722300216936) true = box19941_22_gram33_right := by decide +kernel

private def box19941_22_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram33_left.bind (run row19941Orientation.signs 2 0x71bab073))).map Grid.toRows)
private def box19941_22_gram34_run0 : Option (Grid 12) := box19941_22_gram34_run0Rows.map Grid.ofRows
private theorem box19941_22_gram34_run0_eq : (box19941_22_gram33_left.bind (run row19941Orientation.signs 2 0x71bab073)) = box19941_22_gram34_run0 := by decide +kernel

private theorem box19941_22_gram34_run : box19941_22_gram33_left.bind (run row19941Orientation.signs 2 0x71bab073) = box19941_22_gram34_run0 :=
  box19941_22_gram34_run0_eq

private def box19941_22_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram34_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram34_left : Option (Grid 12) := box19941_22_gram34_leftRows.map Grid.ofRows
private theorem box19941_22_gram34_left_eq : splitChild? row19941Orientation.signs box19941_22_gram34_run0 0 0 1 11 (36904747009044) false = box19941_22_gram34_left := by decide +kernel

private def box19941_22_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram34_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram34_right : Option (Grid 12) := box19941_22_gram34_rightRows.map Grid.ofRows
private theorem box19941_22_gram34_right_eq : splitChild? row19941Orientation.signs box19941_22_gram34_run0 0 0 1 11 (36904747009044) true = box19941_22_gram34_right := by decide +kernel

private def box19941_22_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram34_left.bind (run row19941Orientation.signs 32 0x807660b48694803164b0b680864064988675869481736052653263b160b184b064b061b0324075ba61b470b460b450b487b3b07342536052a5b185b174b143b142b170b1b7a1b6718031502164b043b061b02130321074ba71baa1b481b32153b65254b153b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram35_run0 : Option (Grid 12) := box19941_22_gram35_run0Rows.map Grid.ofRows
private theorem box19941_22_gram35_run0_eq : (box19941_22_gram34_left.bind (run row19941Orientation.signs 32 0x807660b48694803164b0b680864064988675869481736052653263b160b184b064b061b0324075ba61b470b460b450b487b3b07342536052a5b185b174b143b142b170b1b7a1b6718031502164b043b061b02130321074ba71baa1b481b32153b65254b153b140b1b671b251b731b031)) = box19941_22_gram35_run0 := by decide +kernel

private def box19941_22_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram35_run0.bind (run row19941Orientation.signs 24 0x807660b48694803164b0b680864064988675869481736052653263b160b184b064b061b0324075ba61b470b460b450b4))).map Grid.toRows)
private def box19941_22_gram35_run32 : Option (Grid 12) := box19941_22_gram35_run32Rows.map Grid.ofRows
private theorem box19941_22_gram35_run32_eq : (box19941_22_gram35_run0.bind (run row19941Orientation.signs 24 0x807660b48694803164b0b680864064988675869481736052653263b160b184b064b061b0324075ba61b470b460b450b4)) = box19941_22_gram35_run32 := by decide +kernel

private theorem box19941_22_gram35_run : box19941_22_gram34_left.bind (run row19941Orientation.signs 56 0x807660b48694803164b0b680864064988675869481736052653263b160b184b064b061b0324075ba61b470b460b450b487b3b07342536052a5b185b174b143b142b170b1b7a1b6718031502164b043b061b02130321074ba71baa1b481b32153b65254b153b140b1b671b251b731b031) = box19941_22_gram35_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x807660b48694803164b0b680864064988675869481736052653263b160b184b064b061b0324075ba61b470b460b450b487b3b07342536052a5b185b174b143b142b170b1b7a1b6718031502164b043b061b02130321074ba71baa1b481b32153b65254b153b140b1b671b251b731b031 box19941_22_gram35_run0_eq (box19941_22_gram35_run32_eq)

def box19941_22_gram35 : Tree 12 := .close 56 0x807660b48694803164b0b680864064988675869481736052653263b160b184b064b061b0324075ba61b470b460b450b487b3b07342536052a5b185b174b143b142b170b1b7a1b6718031502164b043b061b02130321074ba71baa1b481b32153b65254b153b140b1b671b251b731b031
private theorem box19941_22_gram35_checked : box19941_22_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram34_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram35_run (by decide +kernel)

private def box19941_22_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram34_right.bind (run row19941Orientation.signs 32 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1b7a1b671703184b0637075ba74ba71ba61b460b4b7a4b0736152653274b140b1b6717031637074ba71bab7a4b0736152653274b160b1b6717031637074ba71ba61b4b7a4b0736152653274b164b1b67170316370612074ba71ba60b4b7a495a4a5b174b140b1b671703174ba71baa1b481b3b073b65254b170b1b251b731b031))).map Grid.toRows)
private def box19941_22_gram36_run0 : Option (Grid 12) := box19941_22_gram36_run0Rows.map Grid.ofRows
private theorem box19941_22_gram36_run0_eq : (box19941_22_gram34_right.bind (run row19941Orientation.signs 32 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1b7a1b671703184b0637075ba74ba71ba61b460b4b7a4b0736152653274b140b1b6717031637074ba71bab7a4b0736152653274b160b1b6717031637074ba71ba61b4b7a4b0736152653274b164b1b67170316370612074ba71ba60b4b7a495a4a5b174b140b1b671703174ba71baa1b481b3b073b65254b170b1b251b731b031)) = box19941_22_gram36_run0 := by decide +kernel

private def box19941_22_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram36_run0.bind (run row19941Orientation.signs 32 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1b7a1b671703184b0637075ba74ba71ba61b460b4b7a4b0736152653274b140b1b6717031637074ba71bab7a4b0736152653274b160b1b6717031637074ba71ba))).map Grid.toRows)
private def box19941_22_gram36_run32 : Option (Grid 12) := box19941_22_gram36_run32Rows.map Grid.ofRows
private theorem box19941_22_gram36_run32_eq : (box19941_22_gram36_run0.bind (run row19941Orientation.signs 32 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1b7a1b671703184b0637075ba74ba71ba61b460b4b7a4b0736152653274b140b1b6717031637074ba71bab7a4b0736152653274b160b1b6717031637074ba71ba)) = box19941_22_gram36_run32 := by decide +kernel

private def box19941_22_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram36_run32.bind (run row19941Orientation.signs 32 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1))).map Grid.toRows)
private def box19941_22_gram36_run64 : Option (Grid 12) := box19941_22_gram36_run64Rows.map Grid.ofRows
private theorem box19941_22_gram36_run64_eq : (box19941_22_gram36_run32.bind (run row19941Orientation.signs 32 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1)) = box19941_22_gram36_run64 := by decide +kernel

private def box19941_22_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram36_run64.bind (run row19941Orientation.signs 7 0x9076978597656094957490439062))).map Grid.toRows)
private def box19941_22_gram36_run96 : Option (Grid 12) := box19941_22_gram36_run96Rows.map Grid.ofRows
private theorem box19941_22_gram36_run96_eq : (box19941_22_gram36_run64.bind (run row19941Orientation.signs 7 0x9076978597656094957490439062)) = box19941_22_gram36_run96 := by decide +kernel

private theorem box19941_22_gram36_run : box19941_22_gram34_right.bind (run row19941Orientation.signs 103 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1b7a1b671703184b0637075ba74ba71ba61b460b4b7a4b0736152653274b140b1b6717031637074ba71bab7a4b0736152653274b160b1b6717031637074ba71ba61b4b7a4b0736152653274b164b1b67170316370612074ba71ba60b4b7a495a4a5b174b140b1b671703174ba71baa1b481b3b073b65254b170b1b251b731b031) = box19941_22_gram36_run96 :=
  run_from_eq row19941Orientation.signs 32 71 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1b7a1b671703184b0637075ba74ba71ba61b460b4b7a4b0736152653274b140b1b6717031637074ba71bab7a4b0736152653274b160b1b6717031637074ba71ba61b4b7a4b0736152653274b164b1b67170316370612074ba71ba60b4b7a495a4a5b174b140b1b671703174ba71baa1b481b3b073b65254b170b1b251b731b031 box19941_22_gram36_run0_eq (run_from_eq row19941Orientation.signs 32 39 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1b7a1b671703184b0637075ba74ba71ba61b460b4b7a4b0736152653274b140b1b6717031637074ba71bab7a4b0736152653274b160b1b6717031637074ba71ba box19941_22_gram36_run32_eq (run_from_eq row19941Orientation.signs 32 7 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1 box19941_22_gram36_run64_eq (box19941_22_gram36_run96_eq)))

def box19941_22_gram36 : Tree 12 := .close 103 0x90769785976560949574904390626052653285b174b1b7a1857143719271507190317031721075ba74ba71ba93b843b781b76375976591a49184b974a9749574a174976487b3653275b174b164b1b7a1b671703184b0637075ba74ba71ba61b460b4b7a4b0736152653274b140b1b6717031637074ba71bab7a4b0736152653274b160b1b6717031637074ba71ba61b4b7a4b0736152653274b164b1b67170316370612074ba71ba60b4b7a495a4a5b174b140b1b671703174ba71baa1b481b3b073b65254b170b1b251b731b031
private theorem box19941_22_gram36_checked : box19941_22_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram36_run (by decide +kernel)

def box19941_22_gram34 : Tree 12 := .split 2 0x71bab073 1 11 (36904747009044) box19941_22_gram35 box19941_22_gram36
private theorem box19941_22_gram34_checked : box19941_22_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram33_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram34_run box19941_22_gram34_left_eq box19941_22_gram34_right_eq box19941_22_gram35_checked box19941_22_gram36_checked

private def box19941_22_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram33_right.bind (run row19941Orientation.signs 6 0xb17474b1b7a174ba71baa1b4))).map Grid.toRows)
private def box19941_22_gram37_run0 : Option (Grid 12) := box19941_22_gram37_run0Rows.map Grid.ofRows
private theorem box19941_22_gram37_run0_eq : (box19941_22_gram33_right.bind (run row19941Orientation.signs 6 0xb17474b1b7a174ba71baa1b4)) = box19941_22_gram37_run0 := by decide +kernel

private theorem box19941_22_gram37_run : box19941_22_gram33_right.bind (run row19941Orientation.signs 6 0xb17474b1b7a174ba71baa1b4) = box19941_22_gram37_run0 :=
  box19941_22_gram37_run0_eq

def box19941_22_gram37 : Tree 12 := .close 6 0xb17474b1b7a174ba71baa1b4
private theorem box19941_22_gram37_checked : box19941_22_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram37_run (by decide +kernel)

def box19941_22_gram33 : Tree 12 := .split 4 0x8173708187b381b3 4 11 (59722300216936) box19941_22_gram34 box19941_22_gram37
private theorem box19941_22_gram33_checked : box19941_22_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram27_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram33_run box19941_22_gram33_left_eq box19941_22_gram33_right_eq box19941_22_gram34_checked box19941_22_gram37_checked

def box19941_22_gram27 : Tree 12 := .split 1 0xa1b4 3 11 (-150992513048509) box19941_22_gram28 box19941_22_gram33
private theorem box19941_22_gram27_checked : box19941_22_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram27_run box19941_22_gram27_left_eq box19941_22_gram27_right_eq box19941_22_gram28_checked box19941_22_gram33_checked

def box19941_22_gram13 : Tree 12 := .split 1 0xb731 4 11 (48313523612990) box19941_22_gram14 box19941_22_gram27
theorem box19941_22_gram13_checked : box19941_22_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram13_run box19941_22_gram13_left_eq box19941_22_gram13_right_eq box19941_22_gram14_checked box19941_22_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
