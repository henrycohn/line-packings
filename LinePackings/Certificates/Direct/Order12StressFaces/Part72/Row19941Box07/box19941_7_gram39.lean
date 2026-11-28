module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram19_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_7_gram39_run0 : Option (Grid 12) := box19941_7_gram39_run0Rows.map Grid.ofRows
private theorem box19941_7_gram39_run0_eq : (box19941_7_gram19_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_7_gram39_run0 := by decide +kernel

private theorem box19941_7_gram39_run : box19941_7_gram19_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_7_gram39_run0 :=
  box19941_7_gram39_run0_eq

private def box19941_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram39_run0 0 0 3 11 (-134803401766389) false).map Grid.toRows)
private def box19941_7_gram39_left : Option (Grid 12) := box19941_7_gram39_leftRows.map Grid.ofRows
private theorem box19941_7_gram39_left_eq : splitChild? row19941Orientation.signs box19941_7_gram39_run0 0 0 3 11 (-134803401766389) false = box19941_7_gram39_left := by decide +kernel

private def box19941_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram39_run0 0 0 3 11 (-134803401766389) true).map Grid.toRows)
private def box19941_7_gram39_right : Option (Grid 12) := box19941_7_gram39_rightRows.map Grid.ofRows
private theorem box19941_7_gram39_right_eq : splitChild? row19941Orientation.signs box19941_7_gram39_run0 0 0 3 11 (-134803401766389) true = box19941_7_gram39_right := by decide +kernel

private def box19941_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram39_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731))).map Grid.toRows)
private def box19941_7_gram40_run0 : Option (Grid 12) := box19941_7_gram40_run0Rows.map Grid.ofRows
private theorem box19941_7_gram40_run0_eq : (box19941_7_gram39_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731)) = box19941_7_gram40_run0 := by decide +kernel

private theorem box19941_7_gram40_run : box19941_7_gram39_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731) = box19941_7_gram40_run0 :=
  box19941_7_gram40_run0_eq

private def box19941_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram40_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram40_left : Option (Grid 12) := box19941_7_gram40_leftRows.map Grid.ofRows
private theorem box19941_7_gram40_left_eq : splitChild? row19941Orientation.signs box19941_7_gram40_run0 0 0 4 11 (40853768433245) false = box19941_7_gram40_left := by decide +kernel

private def box19941_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram40_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram40_right : Option (Grid 12) := box19941_7_gram40_rightRows.map Grid.ofRows
private theorem box19941_7_gram40_right_eq : splitChild? row19941Orientation.signs box19941_7_gram40_run0 0 0 4 11 (40853768433245) true = box19941_7_gram40_right := by decide +kernel

private def box19941_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram40_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1))).map Grid.toRows)
private def box19941_7_gram41_run0 : Option (Grid 12) := box19941_7_gram41_run0Rows.map Grid.ofRows
private theorem box19941_7_gram41_run0_eq : (box19941_7_gram40_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1)) = box19941_7_gram41_run0 := by decide +kernel

private theorem box19941_7_gram41_run : box19941_7_gram40_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1) = box19941_7_gram41_run0 :=
  box19941_7_gram41_run0_eq

private def box19941_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram41_run0 0 0 1 11 (52597472599888) false).map Grid.toRows)
private def box19941_7_gram41_left : Option (Grid 12) := box19941_7_gram41_leftRows.map Grid.ofRows
private theorem box19941_7_gram41_left_eq : splitChild? row19941Orientation.signs box19941_7_gram41_run0 0 0 1 11 (52597472599888) false = box19941_7_gram41_left := by decide +kernel

private def box19941_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram41_run0 0 0 1 11 (52597472599888) true).map Grid.toRows)
private def box19941_7_gram41_right : Option (Grid 12) := box19941_7_gram41_rightRows.map Grid.ofRows
private theorem box19941_7_gram41_right_eq : splitChild? row19941Orientation.signs box19941_7_gram41_run0 0 0 1 11 (52597472599888) true = box19941_7_gram41_right := by decide +kernel

private def box19941_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram41_left.bind (run row19941Orientation.signs 15 0x653240b1652060b4b07370b150b140b1b073b65254b170b1b671b251b051))).map Grid.toRows)
private def box19941_7_gram42_run0 : Option (Grid 12) := box19941_7_gram42_run0Rows.map Grid.ofRows
private theorem box19941_7_gram42_run0_eq : (box19941_7_gram41_left.bind (run row19941Orientation.signs 15 0x653240b1652060b4b07370b150b140b1b073b65254b170b1b671b251b051)) = box19941_7_gram42_run0 := by decide +kernel

private theorem box19941_7_gram42_run : box19941_7_gram41_left.bind (run row19941Orientation.signs 15 0x653240b1652060b4b07370b150b140b1b073b65254b170b1b671b251b051) = box19941_7_gram42_run0 :=
  box19941_7_gram42_run0_eq

private def box19941_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram42_run0 0 0 3 11 (-146547105933032) false).map Grid.toRows)
private def box19941_7_gram42_left : Option (Grid 12) := box19941_7_gram42_leftRows.map Grid.ofRows
private theorem box19941_7_gram42_left_eq : splitChild? row19941Orientation.signs box19941_7_gram42_run0 0 0 3 11 (-146547105933032) false = box19941_7_gram42_left := by decide +kernel

private def box19941_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram42_run0 0 0 3 11 (-146547105933032) true).map Grid.toRows)
private def box19941_7_gram42_right : Option (Grid 12) := box19941_7_gram42_rightRows.map Grid.ofRows
private theorem box19941_7_gram42_right_eq : splitChild? row19941Orientation.signs box19941_7_gram42_run0 0 0 3 11 (-146547105933032) true = box19941_7_gram42_right := by decide +kernel

private def box19941_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram42_left.bind (run row19941Orientation.signs 32 0x4098849686948094906286719231903184b064b0b680612061b460b48694918471838173605264b150b140b1b67184b0612093b860b487b381b3b073b671b731b031))).map Grid.toRows)
private def box19941_7_gram43_run0 : Option (Grid 12) := box19941_7_gram43_run0Rows.map Grid.ofRows
private theorem box19941_7_gram43_run0_eq : (box19941_7_gram42_left.bind (run row19941Orientation.signs 32 0x4098849686948094906286719231903184b064b0b680612061b460b48694918471838173605264b150b140b1b67184b0612093b860b487b381b3b073b671b731b031)) = box19941_7_gram43_run0 := by decide +kernel

private def box19941_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram43_run0.bind (run row19941Orientation.signs 1 0x4098))).map Grid.toRows)
private def box19941_7_gram43_run32 : Option (Grid 12) := box19941_7_gram43_run32Rows.map Grid.ofRows
private theorem box19941_7_gram43_run32_eq : (box19941_7_gram43_run0.bind (run row19941Orientation.signs 1 0x4098)) = box19941_7_gram43_run32 := by decide +kernel

private theorem box19941_7_gram43_run : box19941_7_gram42_left.bind (run row19941Orientation.signs 33 0x4098849686948094906286719231903184b064b0b680612061b460b48694918471838173605264b150b140b1b67184b0612093b860b487b381b3b073b671b731b031) = box19941_7_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x4098849686948094906286719231903184b064b0b680612061b460b48694918471838173605264b150b140b1b67184b0612093b860b487b381b3b073b671b731b031 box19941_7_gram43_run0_eq (box19941_7_gram43_run32_eq)

def box19941_7_gram43 : Tree 12 := .close 33 0x4098849686948094906286719231903184b064b0b680612061b460b48694918471838173605264b150b140b1b67184b0612093b860b487b381b3b073b671b731b031
private theorem box19941_7_gram43_checked : box19941_7_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram43_run (by decide +kernel)

private def box19941_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram42_right.bind (run row19941Orientation.signs 13 0x6052654060b460526532b671635164b061b0605250b140b1b031))).map Grid.toRows)
private def box19941_7_gram44_run0 : Option (Grid 12) := box19941_7_gram44_run0Rows.map Grid.ofRows
private theorem box19941_7_gram44_run0_eq : (box19941_7_gram42_right.bind (run row19941Orientation.signs 13 0x6052654060b460526532b671635164b061b0605250b140b1b031)) = box19941_7_gram44_run0 := by decide +kernel

private theorem box19941_7_gram44_run : box19941_7_gram42_right.bind (run row19941Orientation.signs 13 0x6052654060b460526532b671635164b061b0605250b140b1b031) = box19941_7_gram44_run0 :=
  box19941_7_gram44_run0_eq

def box19941_7_gram44 : Tree 12 := .close 13 0x6052654060b460526532b671635164b061b0605250b140b1b031
private theorem box19941_7_gram44_checked : box19941_7_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram44_run (by decide +kernel)

def box19941_7_gram42 : Tree 12 := .split 15 0x653240b1652060b4b07370b150b140b1b073b65254b170b1b671b251b051 3 11 (-146547105933032) box19941_7_gram43 box19941_7_gram44
private theorem box19941_7_gram42_checked : box19941_7_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram42_run box19941_7_gram42_left_eq box19941_7_gram42_right_eq box19941_7_gram43_checked box19941_7_gram44_checked

private def box19941_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram41_right.bind (run row19941Orientation.signs 28 0x84b0612061b460b4b073605270b150b140b1b671612061b460b47183b073653264b170b170816571612060b481b3b652b671b251b051b731))).map Grid.toRows)
private def box19941_7_gram45_run0 : Option (Grid 12) := box19941_7_gram45_run0Rows.map Grid.ofRows
private theorem box19941_7_gram45_run0_eq : (box19941_7_gram41_right.bind (run row19941Orientation.signs 28 0x84b0612061b460b4b073605270b150b140b1b671612061b460b47183b073653264b170b170816571612060b481b3b652b671b251b051b731)) = box19941_7_gram45_run0 := by decide +kernel

private theorem box19941_7_gram45_run : box19941_7_gram41_right.bind (run row19941Orientation.signs 28 0x84b0612061b460b4b073605270b150b140b1b671612061b460b47183b073653264b170b170816571612060b481b3b652b671b251b051b731) = box19941_7_gram45_run0 :=
  box19941_7_gram45_run0_eq

private def box19941_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram45_run0 0 0 3 11 (-146547105933032) false).map Grid.toRows)
private def box19941_7_gram45_left : Option (Grid 12) := box19941_7_gram45_leftRows.map Grid.ofRows
private theorem box19941_7_gram45_left_eq : splitChild? row19941Orientation.signs box19941_7_gram45_run0 0 0 3 11 (-146547105933032) false = box19941_7_gram45_left := by decide +kernel

private def box19941_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram45_run0 0 0 3 11 (-146547105933032) true).map Grid.toRows)
private def box19941_7_gram45_right : Option (Grid 12) := box19941_7_gram45_rightRows.map Grid.ofRows
private theorem box19941_7_gram45_right_eq : splitChild? row19941Orientation.signs box19941_7_gram45_run0 0 0 3 11 (-146547105933032) true = box19941_7_gram45_right := by decide +kernel

private def box19941_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram45_left.bind (run row19941Orientation.signs 32 0x409884968694809480739062605250b140b186719231903184b064b021306120321093b861b460b4918487b381b371b380b370b3b073215364b153b1b671b731b031))).map Grid.toRows)
private def box19941_7_gram46_run0 : Option (Grid 12) := box19941_7_gram46_run0Rows.map Grid.ofRows
private theorem box19941_7_gram46_run0_eq : (box19941_7_gram45_left.bind (run row19941Orientation.signs 32 0x409884968694809480739062605250b140b186719231903184b064b021306120321093b861b460b4918487b381b371b380b370b3b073215364b153b1b671b731b031)) = box19941_7_gram46_run0 := by decide +kernel

private def box19941_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram46_run0.bind (run row19941Orientation.signs 1 0x4098))).map Grid.toRows)
private def box19941_7_gram46_run32 : Option (Grid 12) := box19941_7_gram46_run32Rows.map Grid.ofRows
private theorem box19941_7_gram46_run32_eq : (box19941_7_gram46_run0.bind (run row19941Orientation.signs 1 0x4098)) = box19941_7_gram46_run32 := by decide +kernel

private theorem box19941_7_gram46_run : box19941_7_gram45_left.bind (run row19941Orientation.signs 33 0x409884968694809480739062605250b140b186719231903184b064b021306120321093b861b460b4918487b381b371b380b370b3b073215364b153b1b671b731b031) = box19941_7_gram46_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x409884968694809480739062605250b140b186719231903184b064b021306120321093b861b460b4918487b381b371b380b370b3b073215364b153b1b671b731b031 box19941_7_gram46_run0_eq (box19941_7_gram46_run32_eq)

def box19941_7_gram46 : Tree 12 := .close 33 0x409884968694809480739062605250b140b186719231903184b064b021306120321093b861b460b4918487b381b371b380b370b3b073215364b153b1b671b731b031
private theorem box19941_7_gram46_checked : box19941_7_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram46_run (by decide +kernel)

private def box19941_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram45_right.bind (run row19941Orientation.signs 32 0xb0939062b0519231903193b0b980b940913093b890b860b490625062b671b0519231b680b94061b460b48694918490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b087b381b3b073))).map Grid.toRows)
private def box19941_7_gram47_run0 : Option (Grid 12) := box19941_7_gram47_run0Rows.map Grid.ofRows
private theorem box19941_7_gram47_run0_eq : (box19941_7_gram45_right.bind (run row19941Orientation.signs 32 0xb0939062b0519231903193b0b980b940913093b890b860b490625062b671b0519231b680b94061b460b48694918490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b087b381b3b073)) = box19941_7_gram47_run0 := by decide +kernel

private def box19941_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram47_run0.bind (run row19941Orientation.signs 13 0xb0939062b0519231903193b0b980b940913093b890b860b49062))).map Grid.toRows)
private def box19941_7_gram47_run32 : Option (Grid 12) := box19941_7_gram47_run32Rows.map Grid.ofRows
private theorem box19941_7_gram47_run32_eq : (box19941_7_gram47_run0.bind (run row19941Orientation.signs 13 0xb0939062b0519231903193b0b980b940913093b890b860b49062)) = box19941_7_gram47_run32 := by decide +kernel

private theorem box19941_7_gram47_run : box19941_7_gram45_right.bind (run row19941Orientation.signs 45 0xb0939062b0519231903193b0b980b940913093b890b860b490625062b671b0519231b680b94061b460b48694918490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b087b381b3b073) = box19941_7_gram47_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb0939062b0519231903193b0b980b940913093b890b860b490625062b671b0519231b680b94061b460b48694918490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b087b381b3b073 box19941_7_gram47_run0_eq (box19941_7_gram47_run32_eq)

def box19941_7_gram47 : Tree 12 := .close 45 0xb0939062b0519231903193b0b980b940913093b890b860b490625062b671b0519231b680b94061b460b48694918490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b087b381b3b073
private theorem box19941_7_gram47_checked : box19941_7_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram47_run (by decide +kernel)

def box19941_7_gram45 : Tree 12 := .split 28 0x84b0612061b460b4b073605270b150b140b1b671612061b460b47183b073653264b170b170816571612060b481b3b652b671b251b051b731 3 11 (-146547105933032) box19941_7_gram46 box19941_7_gram47
private theorem box19941_7_gram45_checked : box19941_7_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram45_run box19941_7_gram45_left_eq box19941_7_gram45_right_eq box19941_7_gram46_checked box19941_7_gram47_checked

def box19941_7_gram41 : Tree 12 := .split 5 0xb073705175baa5b454b1 1 11 (52597472599888) box19941_7_gram42 box19941_7_gram45
private theorem box19941_7_gram41_checked : box19941_7_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram41_run box19941_7_gram41_left_eq box19941_7_gram41_right_eq box19941_7_gram42_checked box19941_7_gram45_checked

private def box19941_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram40_right.bind (run row19941Orientation.signs 32 0x74ba71bab7a474b1b7a474b1b74174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474baa1b474b1))).map Grid.toRows)
private def box19941_7_gram48_run0 : Option (Grid 12) := box19941_7_gram48_run0Rows.map Grid.ofRows
private theorem box19941_7_gram48_run0_eq : (box19941_7_gram40_right.bind (run row19941Orientation.signs 32 0x74ba71bab7a474b1b7a474b1b74174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474baa1b474b1)) = box19941_7_gram48_run0 := by decide +kernel

private def box19941_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram48_run0.bind (run row19941Orientation.signs 4 0x74ba71bab7a474b1))).map Grid.toRows)
private def box19941_7_gram48_run32 : Option (Grid 12) := box19941_7_gram48_run32Rows.map Grid.ofRows
private theorem box19941_7_gram48_run32_eq : (box19941_7_gram48_run0.bind (run row19941Orientation.signs 4 0x74ba71bab7a474b1)) = box19941_7_gram48_run32 := by decide +kernel

private theorem box19941_7_gram48_run : box19941_7_gram40_right.bind (run row19941Orientation.signs 36 0x74ba71bab7a474b1b7a474b1b74174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474baa1b474b1) = box19941_7_gram48_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x74ba71bab7a474b1b7a474b1b74174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474baa1b474b1 box19941_7_gram48_run0_eq (box19941_7_gram48_run32_eq)

private def box19941_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram48_run32 0 0 1 11 (52597472599888) false).map Grid.toRows)
private def box19941_7_gram48_left : Option (Grid 12) := box19941_7_gram48_leftRows.map Grid.ofRows
private theorem box19941_7_gram48_left_eq : splitChild? row19941Orientation.signs box19941_7_gram48_run32 0 0 1 11 (52597472599888) false = box19941_7_gram48_left := by decide +kernel

private def box19941_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram48_run32 0 0 1 11 (52597472599888) true).map Grid.toRows)
private def box19941_7_gram48_right : Option (Grid 12) := box19941_7_gram48_rightRows.map Grid.ofRows
private theorem box19941_7_gram48_right_eq : splitChild? row19941Orientation.signs box19941_7_gram48_run32 0 0 1 11 (52597472599888) true = box19941_7_gram48_right := by decide +kernel

private def box19941_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram48_left.bind (run row19941Orientation.signs 5 0xb1a7a1b4b7a474b1b741))).map Grid.toRows)
private def box19941_7_gram49_run0 : Option (Grid 12) := box19941_7_gram49_run0Rows.map Grid.ofRows
private theorem box19941_7_gram49_run0_eq : (box19941_7_gram48_left.bind (run row19941Orientation.signs 5 0xb1a7a1b4b7a474b1b741)) = box19941_7_gram49_run0 := by decide +kernel

private theorem box19941_7_gram49_run : box19941_7_gram48_left.bind (run row19941Orientation.signs 5 0xb1a7a1b4b7a474b1b741) = box19941_7_gram49_run0 :=
  box19941_7_gram49_run0_eq

def box19941_7_gram49 : Tree 12 := .close 5 0xb1a7a1b4b7a474b1b741
private theorem box19941_7_gram49_checked : box19941_7_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram49_run (by decide +kernel)

private def box19941_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram48_right.bind (run row19941Orientation.signs 4 0x71bab7a474b1b731))).map Grid.toRows)
private def box19941_7_gram50_run0 : Option (Grid 12) := box19941_7_gram50_run0Rows.map Grid.ofRows
private theorem box19941_7_gram50_run0_eq : (box19941_7_gram48_right.bind (run row19941Orientation.signs 4 0x71bab7a474b1b731)) = box19941_7_gram50_run0 := by decide +kernel

private theorem box19941_7_gram50_run : box19941_7_gram48_right.bind (run row19941Orientation.signs 4 0x71bab7a474b1b731) = box19941_7_gram50_run0 :=
  box19941_7_gram50_run0_eq

def box19941_7_gram50 : Tree 12 := .close 4 0x71bab7a474b1b731
private theorem box19941_7_gram50_checked : box19941_7_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram50_run (by decide +kernel)

def box19941_7_gram48 : Tree 12 := .split 36 0x74ba71bab7a474b1b7a474b1b74174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474b174bab7a474baa1b474b1 1 11 (52597472599888) box19941_7_gram49 box19941_7_gram50
private theorem box19941_7_gram48_checked : box19941_7_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram48_run box19941_7_gram48_left_eq box19941_7_gram48_right_eq box19941_7_gram49_checked box19941_7_gram50_checked

def box19941_7_gram40 : Tree 12 := .split 4 0x817393b887b3b731 4 11 (40853768433245) box19941_7_gram41 box19941_7_gram48
private theorem box19941_7_gram40_checked : box19941_7_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram40_run box19941_7_gram40_left_eq box19941_7_gram40_right_eq box19941_7_gram41_checked box19941_7_gram48_checked

private theorem box19941_7_gram51_run : box19941_7_gram39_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram39_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram39_right

private def box19941_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram39_right 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram51_left : Option (Grid 12) := box19941_7_gram51_leftRows.map Grid.ofRows
private theorem box19941_7_gram51_left_eq : splitChild? row19941Orientation.signs box19941_7_gram39_right 0 0 4 11 (40853768433245) false = box19941_7_gram51_left := by decide +kernel

private def box19941_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram39_right 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram51_right : Option (Grid 12) := box19941_7_gram51_rightRows.map Grid.ofRows
private theorem box19941_7_gram51_right_eq : splitChild? row19941Orientation.signs box19941_7_gram39_right 0 0 4 11 (40853768433245) true = box19941_7_gram51_right := by decide +kernel

private theorem box19941_7_gram52_run : box19941_7_gram51_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram51_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram51_left

private def box19941_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram51_left 0 0 1 11 (52597472599888) false).map Grid.toRows)
private def box19941_7_gram52_left : Option (Grid 12) := box19941_7_gram52_leftRows.map Grid.ofRows
private theorem box19941_7_gram52_left_eq : splitChild? row19941Orientation.signs box19941_7_gram51_left 0 0 1 11 (52597472599888) false = box19941_7_gram52_left := by decide +kernel

private def box19941_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram51_left 0 0 1 11 (52597472599888) true).map Grid.toRows)
private def box19941_7_gram52_right : Option (Grid 12) := box19941_7_gram52_rightRows.map Grid.ofRows
private theorem box19941_7_gram52_right_eq : splitChild? row19941Orientation.signs box19941_7_gram51_left 0 0 1 11 (52597472599888) true = box19941_7_gram52_right := by decide +kernel

private def box19941_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram52_left.bind (run row19941Orientation.signs 32 0x60436052653263b143b164b061b0b640634064306320b310321043b5b4532153b6526052653250b140b1b6715341b7315431b031b310b210b04343b14371435174b154b1b051))).map Grid.toRows)
private def box19941_7_gram53_run0 : Option (Grid 12) := box19941_7_gram53_run0Rows.map Grid.ofRows
private theorem box19941_7_gram53_run0_eq : (box19941_7_gram52_left.bind (run row19941Orientation.signs 32 0x60436052653263b143b164b061b0b640634064306320b310321043b5b4532153b6526052653250b140b1b6715341b7315431b031b310b210b04343b14371435174b154b1b051)) = box19941_7_gram53_run0 := by decide +kernel

private def box19941_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram53_run0.bind (run row19941Orientation.signs 3 0x604360526532))).map Grid.toRows)
private def box19941_7_gram53_run32 : Option (Grid 12) := box19941_7_gram53_run32Rows.map Grid.ofRows
private theorem box19941_7_gram53_run32_eq : (box19941_7_gram53_run0.bind (run row19941Orientation.signs 3 0x604360526532)) = box19941_7_gram53_run32 := by decide +kernel

private theorem box19941_7_gram53_run : box19941_7_gram52_left.bind (run row19941Orientation.signs 35 0x60436052653263b143b164b061b0b640634064306320b310321043b5b4532153b6526052653250b140b1b6715341b7315431b031b310b210b04343b14371435174b154b1b051) = box19941_7_gram53_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x60436052653263b143b164b061b0b640634064306320b310321043b5b4532153b6526052653250b140b1b6715341b7315431b031b310b210b04343b14371435174b154b1b051 box19941_7_gram53_run0_eq (box19941_7_gram53_run32_eq)

def box19941_7_gram53 : Tree 12 := .close 35 0x60436052653263b143b164b061b0b640634064306320b310321043b5b4532153b6526052653250b140b1b6715341b7315431b031b310b210b04343b14371435174b154b1b051
private theorem box19941_7_gram53_checked : box19941_7_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram53_run (by decide +kernel)

private def box19941_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram52_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_7_gram54_run0 : Option (Grid 12) := box19941_7_gram54_run0Rows.map Grid.ofRows
private theorem box19941_7_gram54_run0_eq : (box19941_7_gram52_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731)) = box19941_7_gram54_run0 := by decide +kernel

private theorem box19941_7_gram54_run : box19941_7_gram52_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731) = box19941_7_gram54_run0 :=
  box19941_7_gram54_run0_eq

private def box19941_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram54_run0 0 0 3 11 (-123059697599746) false).map Grid.toRows)
private def box19941_7_gram54_left : Option (Grid 12) := box19941_7_gram54_leftRows.map Grid.ofRows
private theorem box19941_7_gram54_left_eq : splitChild? row19941Orientation.signs box19941_7_gram54_run0 0 0 3 11 (-123059697599746) false = box19941_7_gram54_left := by decide +kernel

private def box19941_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram54_run0 0 0 3 11 (-123059697599746) true).map Grid.toRows)
private def box19941_7_gram54_right : Option (Grid 12) := box19941_7_gram54_rightRows.map Grid.ofRows
private theorem box19941_7_gram54_right_eq : splitChild? row19941Orientation.signs box19941_7_gram54_run0 0 0 3 11 (-123059697599746) true = box19941_7_gram54_right := by decide +kernel

private def box19941_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram54_left.bind (run row19941Orientation.signs 25 0x6540652060b460526532b67164b061b0b73063206052653250b140b1b671b031652050b4b07370b1708187b381b3b073b731))).map Grid.toRows)
private def box19941_7_gram55_run0 : Option (Grid 12) := box19941_7_gram55_run0Rows.map Grid.ofRows
private theorem box19941_7_gram55_run0_eq : (box19941_7_gram54_left.bind (run row19941Orientation.signs 25 0x6540652060b460526532b67164b061b0b73063206052653250b140b1b671b031652050b4b07370b1708187b381b3b073b731)) = box19941_7_gram55_run0 := by decide +kernel

private theorem box19941_7_gram55_run : box19941_7_gram54_left.bind (run row19941Orientation.signs 25 0x6540652060b460526532b67164b061b0b73063206052653250b140b1b671b031652050b4b07370b1708187b381b3b073b731) = box19941_7_gram55_run0 :=
  box19941_7_gram55_run0_eq

def box19941_7_gram55 : Tree 12 := .close 25 0x6540652060b460526532b67164b061b0b73063206052653250b140b1b671b031652050b4b07370b1708187b381b3b073b731
private theorem box19941_7_gram55_checked : box19941_7_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram55_run (by decide +kernel)

private def box19941_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram54_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram56_run0 : Option (Grid 12) := box19941_7_gram56_run0Rows.map Grid.ofRows
private theorem box19941_7_gram56_run0_eq : (box19941_7_gram54_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram56_run0 := by decide +kernel

private theorem box19941_7_gram56_run : box19941_7_gram54_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram56_run0 :=
  box19941_7_gram56_run0_eq

def box19941_7_gram56 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram56_checked : box19941_7_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram56_run (by decide +kernel)

def box19941_7_gram54 : Tree 12 := .split 9 0xb073705175baa5b4b65254b1b251b051b731 3 11 (-123059697599746) box19941_7_gram55 box19941_7_gram56
private theorem box19941_7_gram54_checked : box19941_7_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram54_run box19941_7_gram54_left_eq box19941_7_gram54_right_eq box19941_7_gram55_checked box19941_7_gram56_checked

def box19941_7_gram52 : Tree 12 := .split 0 0x0 1 11 (52597472599888) box19941_7_gram53 box19941_7_gram54
private theorem box19941_7_gram52_checked : box19941_7_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram52_run box19941_7_gram52_left_eq box19941_7_gram52_right_eq box19941_7_gram53_checked box19941_7_gram54_checked

private def box19941_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram51_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_7_gram57_run0 : Option (Grid 12) := box19941_7_gram57_run0Rows.map Grid.ofRows
private theorem box19941_7_gram57_run0_eq : (box19941_7_gram51_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_7_gram57_run0 := by decide +kernel

private theorem box19941_7_gram57_run : box19941_7_gram51_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_7_gram57_run0 :=
  box19941_7_gram57_run0_eq

private def box19941_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram57_run0 0 0 1 11 (52597472599888) false).map Grid.toRows)
private def box19941_7_gram57_left : Option (Grid 12) := box19941_7_gram57_leftRows.map Grid.ofRows
private theorem box19941_7_gram57_left_eq : splitChild? row19941Orientation.signs box19941_7_gram57_run0 0 0 1 11 (52597472599888) false = box19941_7_gram57_left := by decide +kernel

private def box19941_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram57_run0 0 0 1 11 (52597472599888) true).map Grid.toRows)
private def box19941_7_gram57_right : Option (Grid 12) := box19941_7_gram57_rightRows.map Grid.ofRows
private theorem box19941_7_gram57_right_eq : splitChild? row19941Orientation.signs box19941_7_gram57_run0 0 0 1 11 (52597472599888) true = box19941_7_gram57_right := by decide +kernel

private def box19941_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram57_left.bind (run row19941Orientation.signs 32 0xb7a4b75475b354b3b45374b153b143b1b7a15431b7307430b3105310b7a470a474b143b1a0b150b140b14371b031b7a4b07374b14351a051705175baa1b4b7a4a5b174b154b1b051))).map Grid.toRows)
private def box19941_7_gram58_run0 : Option (Grid 12) := box19941_7_gram58_run0Rows.map Grid.ofRows
private theorem box19941_7_gram58_run0_eq : (box19941_7_gram57_left.bind (run row19941Orientation.signs 32 0xb7a4b75475b354b3b45374b153b143b1b7a15431b7307430b3105310b7a470a474b143b1a0b150b140b14371b031b7a4b07374b14351a051705175baa1b4b7a4a5b174b154b1b051)) = box19941_7_gram58_run0 := by decide +kernel

private def box19941_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram58_run0.bind (run row19941Orientation.signs 4 0xb7a4b75475b354b3))).map Grid.toRows)
private def box19941_7_gram58_run32 : Option (Grid 12) := box19941_7_gram58_run32Rows.map Grid.ofRows
private theorem box19941_7_gram58_run32_eq : (box19941_7_gram58_run0.bind (run row19941Orientation.signs 4 0xb7a4b75475b354b3)) = box19941_7_gram58_run32 := by decide +kernel

private theorem box19941_7_gram58_run : box19941_7_gram57_left.bind (run row19941Orientation.signs 36 0xb7a4b75475b354b3b45374b153b143b1b7a15431b7307430b3105310b7a470a474b143b1a0b150b140b14371b031b7a4b07374b14351a051705175baa1b4b7a4a5b174b154b1b051) = box19941_7_gram58_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb7a4b75475b354b3b45374b153b143b1b7a15431b7307430b3105310b7a470a474b143b1a0b150b140b14371b031b7a4b07374b14351a051705175baa1b4b7a4a5b174b154b1b051 box19941_7_gram58_run0_eq (box19941_7_gram58_run32_eq)

def box19941_7_gram58 : Tree 12 := .close 36 0xb7a4b75475b354b3b45374b153b143b1b7a15431b7307430b3105310b7a470a474b143b1a0b150b140b14371b031b7a4b07374b14351a051705175baa1b4b7a4a5b174b154b1b051
private theorem box19941_7_gram58_checked : box19941_7_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram58_run (by decide +kernel)

private def box19941_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram57_right.bind (run row19941Orientation.signs 32 0x64b0b6a0b680a680a860864060b4869480b3b65260526532b671a8b084b064b061b0b7306320b310b21071baa0b4b75480b3605250b140b1b671a051b031703174ba71bab754b07365326571705175ba74ba71bab652a5b174b154b1b251b051b731))).map Grid.toRows)
private def box19941_7_gram59_run0 : Option (Grid 12) := box19941_7_gram59_run0Rows.map Grid.ofRows
private theorem box19941_7_gram59_run0_eq : (box19941_7_gram57_right.bind (run row19941Orientation.signs 32 0x64b0b6a0b680a680a860864060b4869480b3b65260526532b671a8b084b064b061b0b7306320b310b21071baa0b4b75480b3605250b140b1b671a051b031703174ba71bab754b07365326571705175ba74ba71bab652a5b174b154b1b251b051b731)) = box19941_7_gram59_run0 := by decide +kernel

private def box19941_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram59_run0.bind (run row19941Orientation.signs 17 0x64b0b6a0b680a680a860864060b4869480b3b65260526532b671a8b084b064b061b0))).map Grid.toRows)
private def box19941_7_gram59_run32 : Option (Grid 12) := box19941_7_gram59_run32Rows.map Grid.ofRows
private theorem box19941_7_gram59_run32_eq : (box19941_7_gram59_run0.bind (run row19941Orientation.signs 17 0x64b0b6a0b680a680a860864060b4869480b3b65260526532b671a8b084b064b061b0)) = box19941_7_gram59_run32 := by decide +kernel

private theorem box19941_7_gram59_run : box19941_7_gram57_right.bind (run row19941Orientation.signs 49 0x64b0b6a0b680a680a860864060b4869480b3b65260526532b671a8b084b064b061b0b7306320b310b21071baa0b4b75480b3605250b140b1b671a051b031703174ba71bab754b07365326571705175ba74ba71bab652a5b174b154b1b251b051b731) = box19941_7_gram59_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x64b0b6a0b680a680a860864060b4869480b3b65260526532b671a8b084b064b061b0b7306320b310b21071baa0b4b75480b3605250b140b1b671a051b031703174ba71bab754b07365326571705175ba74ba71bab652a5b174b154b1b251b051b731 box19941_7_gram59_run0_eq (box19941_7_gram59_run32_eq)

def box19941_7_gram59 : Tree 12 := .close 49 0x64b0b6a0b680a680a860864060b4869480b3b65260526532b671a8b084b064b061b0b7306320b310b21071baa0b4b75480b3605250b140b1b671a051b031703174ba71bab754b07365326571705175ba74ba71bab652a5b174b154b1b251b051b731
private theorem box19941_7_gram59_checked : box19941_7_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram59_run (by decide +kernel)

def box19941_7_gram57 : Tree 12 := .split 2 0x74baa1b4 1 11 (52597472599888) box19941_7_gram58 box19941_7_gram59
private theorem box19941_7_gram57_checked : box19941_7_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram57_run box19941_7_gram57_left_eq box19941_7_gram57_right_eq box19941_7_gram58_checked box19941_7_gram59_checked

def box19941_7_gram51 : Tree 12 := .split 0 0x0 4 11 (40853768433245) box19941_7_gram52 box19941_7_gram57
private theorem box19941_7_gram51_checked : box19941_7_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram51_run box19941_7_gram51_left_eq box19941_7_gram51_right_eq box19941_7_gram52_checked box19941_7_gram57_checked

def box19941_7_gram39 : Tree 12 := .split 1 0xb731 3 11 (-134803401766389) box19941_7_gram40 box19941_7_gram51
theorem box19941_7_gram39_checked : box19941_7_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram39_run box19941_7_gram39_left_eq box19941_7_gram39_right_eq box19941_7_gram40_checked box19941_7_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
