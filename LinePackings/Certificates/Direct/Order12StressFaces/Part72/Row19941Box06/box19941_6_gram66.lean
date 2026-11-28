module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram65_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_6_gram66_run0 : Option (Grid 12) := box19941_6_gram66_run0Rows.map Grid.ofRows
private theorem box19941_6_gram66_run0_eq : (box19941_6_gram65_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_6_gram66_run0 := by decide +kernel

private theorem box19941_6_gram66_run : box19941_6_gram65_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_6_gram66_run0 :=
  box19941_6_gram66_run0_eq

private def box19941_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram66_run0 0 0 3 11 (-139946946494510) false).map Grid.toRows)
private def box19941_6_gram66_left : Option (Grid 12) := box19941_6_gram66_leftRows.map Grid.ofRows
private theorem box19941_6_gram66_left_eq : splitChild? row19941Orientation.signs box19941_6_gram66_run0 0 0 3 11 (-139946946494510) false = box19941_6_gram66_left := by decide +kernel

private def box19941_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram66_run0 0 0 3 11 (-139946946494510) true).map Grid.toRows)
private def box19941_6_gram66_right : Option (Grid 12) := box19941_6_gram66_rightRows.map Grid.ofRows
private theorem box19941_6_gram66_right_eq : splitChild? row19941Orientation.signs box19941_6_gram66_run0 0 0 3 11 (-139946946494510) true = box19941_6_gram66_right := by decide +kernel

private def box19941_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram66_left.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265918487b381b3b0738073b25321539062b652605253b150b19081b971b6714371b341b73187319231b031703184b09184b18371838173b0319031803184b0918487b381b3b0738073b341b73187317031403184b04371b183718381738031403187b381b3b073b25343b14371b341b731b031b18371838173708193b887b381b3))).map Grid.toRows)
private def box19941_6_gram67_run0 : Option (Grid 12) := box19941_6_gram67_run0Rows.map Grid.ofRows
private theorem box19941_6_gram67_run0_eq : (box19941_6_gram66_left.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265918487b381b3b0738073b25321539062b652605253b150b19081b971b6714371b341b73187319231b031703184b09184b18371838173b0319031803184b0918487b381b3b0738073b341b73187317031403184b04371b183718381738031403187b381b3b073b25343b14371b341b731b031b18371838173708193b887b381b3)) = box19941_6_gram67_run0 := by decide +kernel

private def box19941_6_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram67_run0.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265918487b381b3b0738073b25321539062b652605253b150b19081b971b6714371b341b73187319231b031703184b09184b18371838173b0319031803184b09184))).map Grid.toRows)
private def box19941_6_gram67_run32 : Option (Grid 12) := box19941_6_gram67_run32Rows.map Grid.ofRows
private theorem box19941_6_gram67_run32_eq : (box19941_6_gram67_run0.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265918487b381b3b0738073b25321539062b652605253b150b19081b971b6714371b341b73187319231b031703184b09184b18371838173b0319031803184b09184)) = box19941_6_gram67_run32 := by decide +kernel

private def box19941_6_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram67_run32.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265))).map Grid.toRows)
private def box19941_6_gram67_run64 : Option (Grid 12) := box19941_6_gram67_run64Rows.map Grid.ofRows
private theorem box19941_6_gram67_run64_eq : (box19941_6_gram67_run32.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265)) = box19941_6_gram67_run64 := by decide +kernel

private def box19941_6_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram67_run64.bind (run row19941Orientation.signs 2 0x80948073))).map Grid.toRows)
private def box19941_6_gram67_run96 : Option (Grid 12) := box19941_6_gram67_run96Rows.map Grid.ofRows
private theorem box19941_6_gram67_run96_eq : (box19941_6_gram67_run64.bind (run row19941Orientation.signs 2 0x80948073)) = box19941_6_gram67_run96 := by decide +kernel

private theorem box19941_6_gram67_run : box19941_6_gram66_left.bind (run row19941Orientation.signs 98 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265918487b381b3b0738073b25321539062b652605253b150b19081b971b6714371b341b73187319231b031703184b09184b18371838173b0319031803184b0918487b381b3b0738073b341b73187317031403184b04371b183718381738031403187b381b3b073b25343b14371b341b731b031b18371838173708193b887b381b3) = box19941_6_gram67_run96 :=
  run_from_eq row19941Orientation.signs 32 66 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265918487b381b3b0738073b25321539062b652605253b150b19081b971b6714371b341b73187319231b031703184b09184b18371838173b0319031803184b0918487b381b3b0738073b341b73187317031403184b04371b183718381738031403187b381b3b073b25343b14371b341b731b031b18371838173708193b887b381b3 box19941_6_gram67_run0_eq (run_from_eq row19941Orientation.signs 32 34 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265918487b381b3b0738073b25321539062b652605253b150b19081b971b6714371b341b73187319231b031703184b09184b18371838173b0319031803184b09184 box19941_6_gram67_run32_eq (run_from_eq row19941Orientation.signs 32 2 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265 box19941_6_gram67_run64_eq (box19941_6_gram67_run96_eq)))

def box19941_6_gram67 : Tree 12 := .close 98 0x809480739062605292b150b1408187318490b980b26591b46094b18371838173b073215390626052603292b150b19081b671b341403184b064b0b980213061203210b265918487b381b3b0738073b25321539062b652605253b150b19081b971b6714371b341b73187319231b031703184b09184b18371838173b0319031803184b0918487b381b3b0738073b341b73187317031403184b04371b183718381738031403187b381b3b073b25343b14371b341b731b031b18371838173708193b887b381b3
private theorem box19941_6_gram67_checked : box19941_6_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram67_run (by decide +kernel)

private theorem box19941_6_gram68_run : box19941_6_gram66_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram66_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram66_right

private def box19941_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram66_right 0 0 1 11 (87423006527693) false).map Grid.toRows)
private def box19941_6_gram68_left : Option (Grid 12) := box19941_6_gram68_leftRows.map Grid.ofRows
private theorem box19941_6_gram68_left_eq : splitChild? row19941Orientation.signs box19941_6_gram66_right 0 0 1 11 (87423006527693) false = box19941_6_gram68_left := by decide +kernel

private def box19941_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram66_right 0 0 1 11 (87423006527693) true).map Grid.toRows)
private def box19941_6_gram68_right : Option (Grid 12) := box19941_6_gram68_rightRows.map Grid.ofRows
private theorem box19941_6_gram68_right_eq : splitChild? row19941Orientation.signs box19941_6_gram66_right 0 0 1 11 (87423006527693) true = box19941_6_gram68_right := by decide +kernel

private def box19941_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram68_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_6_gram69_run0 : Option (Grid 12) := box19941_6_gram69_run0Rows.map Grid.ofRows
private theorem box19941_6_gram69_run0_eq : (box19941_6_gram68_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_6_gram69_run0 := by decide +kernel

private theorem box19941_6_gram69_run : box19941_6_gram68_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_6_gram69_run0 :=
  box19941_6_gram69_run0_eq

private def box19941_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram69_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram69_left : Option (Grid 12) := box19941_6_gram69_leftRows.map Grid.ofRows
private theorem box19941_6_gram69_left_eq : splitChild? row19941Orientation.signs box19941_6_gram69_run0 0 0 4 11 (40359845613659) false = box19941_6_gram69_left := by decide +kernel

private def box19941_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram69_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram69_right : Option (Grid 12) := box19941_6_gram69_rightRows.map Grid.ofRows
private theorem box19941_6_gram69_right_eq : splitChild? row19941Orientation.signs box19941_6_gram69_run0 0 0 4 11 (40359845613659) true = box19941_6_gram69_right := by decide +kernel

private def box19941_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram69_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_6_gram70_run0 : Option (Grid 12) := box19941_6_gram70_run0Rows.map Grid.ofRows
private theorem box19941_6_gram70_run0_eq : (box19941_6_gram69_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_6_gram70_run0 := by decide +kernel

private theorem box19941_6_gram70_run : box19941_6_gram69_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_6_gram70_run0 :=
  box19941_6_gram70_run0_eq

private def box19941_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram70_run0 0 0 3 11 (-125450766739610) false).map Grid.toRows)
private def box19941_6_gram70_left : Option (Grid 12) := box19941_6_gram70_leftRows.map Grid.ofRows
private theorem box19941_6_gram70_left_eq : splitChild? row19941Orientation.signs box19941_6_gram70_run0 0 0 3 11 (-125450766739610) false = box19941_6_gram70_left := by decide +kernel

private def box19941_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram70_run0 0 0 3 11 (-125450766739610) true).map Grid.toRows)
private def box19941_6_gram70_right : Option (Grid 12) := box19941_6_gram70_rightRows.map Grid.ofRows
private theorem box19941_6_gram70_right_eq : splitChild? row19941Orientation.signs box19941_6_gram70_run0 0 0 3 11 (-125450766739610) true = box19941_6_gram70_right := by decide +kernel

private def box19941_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram70_left.bind (run row19941Orientation.signs 14 0xa671615265326320605250b1708171838173b073708193b887b381b3))).map Grid.toRows)
private def box19941_6_gram71_run0 : Option (Grid 12) := box19941_6_gram71_run0Rows.map Grid.ofRows
private theorem box19941_6_gram71_run0_eq : (box19941_6_gram70_left.bind (run row19941Orientation.signs 14 0xa671615265326320605250b1708171838173b073708193b887b381b3)) = box19941_6_gram71_run0 := by decide +kernel

private theorem box19941_6_gram71_run : box19941_6_gram70_left.bind (run row19941Orientation.signs 14 0xa671615265326320605250b1708171838173b073708193b887b381b3) = box19941_6_gram71_run0 :=
  box19941_6_gram71_run0_eq

private def box19941_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram71_run0 0 0 1 11 (75657216299184) false).map Grid.toRows)
private def box19941_6_gram71_left : Option (Grid 12) := box19941_6_gram71_leftRows.map Grid.ofRows
private theorem box19941_6_gram71_left_eq : splitChild? row19941Orientation.signs box19941_6_gram71_run0 0 0 1 11 (75657216299184) false = box19941_6_gram71_left := by decide +kernel

private def box19941_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram71_run0 0 0 1 11 (75657216299184) true).map Grid.toRows)
private def box19941_6_gram71_right : Option (Grid 12) := box19941_6_gram71_rightRows.map Grid.ofRows
private theorem box19941_6_gram71_right_eq : splitChild? row19941Orientation.signs box19941_6_gram71_run0 0 0 1 11 (75657216299184) true = box19941_6_gram71_right := by decide +kernel

private def box19941_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram71_left.bind (run row19941Orientation.signs 20 0x80949062923193b8b9409062605292319031918484b060b4b073b65250b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_6_gram72_run0 : Option (Grid 12) := box19941_6_gram72_run0Rows.map Grid.ofRows
private theorem box19941_6_gram72_run0_eq : (box19941_6_gram71_left.bind (run row19941Orientation.signs 20 0x80949062923193b8b9409062605292319031918484b060b4b073b65250b140b1b671b251b051b731)) = box19941_6_gram72_run0 := by decide +kernel

private theorem box19941_6_gram72_run : box19941_6_gram71_left.bind (run row19941Orientation.signs 20 0x80949062923193b8b9409062605292319031918484b060b4b073b65250b140b1b671b251b051b731) = box19941_6_gram72_run0 :=
  box19941_6_gram72_run0_eq

def box19941_6_gram72 : Tree 12 := .close 20 0x80949062923193b8b9409062605292319031918484b060b4b073b65250b140b1b671b251b051b731
private theorem box19941_6_gram72_checked : box19941_6_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram72_run (by decide +kernel)

private def box19941_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram71_right.bind (run row19941Orientation.signs 32 0x743043104098849674968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731))).map Grid.toRows)
private def box19941_6_gram73_run0 : Option (Grid 12) := box19941_6_gram73_run0Rows.map Grid.ofRows
private theorem box19941_6_gram73_run0_eq : (box19941_6_gram71_right.bind (run row19941Orientation.signs 32 0x743043104098849674968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731)) = box19941_6_gram73_run0 := by decide +kernel

private def box19941_6_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram73_run0.bind (run row19941Orientation.signs 14 0x743043104098849674968694809490626052653263b19231903186b0))).map Grid.toRows)
private def box19941_6_gram73_run32 : Option (Grid 12) := box19941_6_gram73_run32Rows.map Grid.ofRows
private theorem box19941_6_gram73_run32_eq : (box19941_6_gram73_run0.bind (run row19941Orientation.signs 14 0x743043104098849674968694809490626052653263b19231903186b0)) = box19941_6_gram73_run32 := by decide +kernel

private theorem box19941_6_gram73_run : box19941_6_gram71_right.bind (run row19941Orientation.signs 46 0x743043104098849674968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731) = box19941_6_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x743043104098849674968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731 box19941_6_gram73_run0_eq (box19941_6_gram73_run32_eq)

def box19941_6_gram73 : Tree 12 := .close 46 0x743043104098849674968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731
private theorem box19941_6_gram73_checked : box19941_6_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram71_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram73_run (by decide +kernel)

def box19941_6_gram71 : Tree 12 := .split 14 0xa671615265326320605250b1708171838173b073708193b887b381b3 1 11 (75657216299184) box19941_6_gram72 box19941_6_gram73
private theorem box19941_6_gram71_checked : box19941_6_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram71_run box19941_6_gram71_left_eq box19941_6_gram71_right_eq box19941_6_gram72_checked box19941_6_gram73_checked

private def box19941_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram70_right.bind (run row19941Orientation.signs 11 0x65326320b073605250b170818173b073708187b381b3))).map Grid.toRows)
private def box19941_6_gram74_run0 : Option (Grid 12) := box19941_6_gram74_run0Rows.map Grid.ofRows
private theorem box19941_6_gram74_run0_eq : (box19941_6_gram70_right.bind (run row19941Orientation.signs 11 0x65326320b073605250b170818173b073708187b381b3)) = box19941_6_gram74_run0 := by decide +kernel

private theorem box19941_6_gram74_run : box19941_6_gram70_right.bind (run row19941Orientation.signs 11 0x65326320b073605250b170818173b073708187b381b3) = box19941_6_gram74_run0 :=
  box19941_6_gram74_run0_eq

private def box19941_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram74_run0 0 0 1 11 (75657216299184) false).map Grid.toRows)
private def box19941_6_gram74_left : Option (Grid 12) := box19941_6_gram74_leftRows.map Grid.ofRows
private theorem box19941_6_gram74_left_eq : splitChild? row19941Orientation.signs box19941_6_gram74_run0 0 0 1 11 (75657216299184) false = box19941_6_gram74_left := by decide +kernel

private def box19941_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram74_run0 0 0 1 11 (75657216299184) true).map Grid.toRows)
private def box19941_6_gram74_right : Option (Grid 12) := box19941_6_gram74_rightRows.map Grid.ofRows
private theorem box19941_6_gram74_right_eq : splitChild? row19941Orientation.signs box19941_6_gram74_run0 0 0 1 11 (75657216299184) true = box19941_6_gram74_right := by decide +kernel

private def box19941_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram74_left.bind (run row19941Orientation.signs 22 0xb42042969286869482b3b253b25184b064b021505310b21080b3b652605250b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_6_gram75_run0 : Option (Grid 12) := box19941_6_gram75_run0Rows.map Grid.ofRows
private theorem box19941_6_gram75_run0_eq : (box19941_6_gram74_left.bind (run row19941Orientation.signs 22 0xb42042969286869482b3b253b25184b064b021505310b21080b3b652605250b140b1b671b251b051b731b031)) = box19941_6_gram75_run0 := by decide +kernel

private theorem box19941_6_gram75_run : box19941_6_gram74_left.bind (run row19941Orientation.signs 22 0xb42042969286869482b3b253b25184b064b021505310b21080b3b652605250b140b1b671b251b051b731b031) = box19941_6_gram75_run0 :=
  box19941_6_gram75_run0_eq

def box19941_6_gram75 : Tree 12 := .close 22 0xb42042969286869482b3b253b25184b064b021505310b21080b3b652605250b140b1b671b251b051b731b031
private theorem box19941_6_gram75_checked : box19941_6_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram74_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram75_run (by decide +kernel)

private def box19941_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram74_right.bind (run row19941Orientation.signs 32 0x6420649840b68496429642b5926560b486949564b65486b3b6a3b2a3a263b653956260526532954184b064b063b0b630a630b6a760b49184b654a0b380736052a6326532a0b150b140b1b680b7306320b6a7869487b3b073a073a2536052653250b1b671a34184b064b0b7306320b6a770b3b07370b1b671a67143516120a2b5a5b4a1b4b073605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_6_gram76_run0 : Option (Grid 12) := box19941_6_gram76_run0Rows.map Grid.ofRows
private theorem box19941_6_gram76_run0_eq : (box19941_6_gram74_right.bind (run row19941Orientation.signs 32 0x6420649840b68496429642b5926560b486949564b65486b3b6a3b2a3a263b653956260526532954184b064b063b0b630a630b6a760b49184b654a0b380736052a6326532a0b150b140b1b680b7306320b6a7869487b3b073a073a2536052653250b1b671a34184b064b0b7306320b6a770b3b07370b1b671a67143516120a2b5a5b4a1b4b073605254b150b1b251b051b731)) = box19941_6_gram76_run0 := by decide +kernel

private def box19941_6_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram76_run0.bind (run row19941Orientation.signs 32 0x6420649840b68496429642b5926560b486949564b65486b3b6a3b2a3a263b653956260526532954184b064b063b0b630a630b6a760b49184b654a0b380736052a6326532a0b150b140b1b680b7306320b6a7))).map Grid.toRows)
private def box19941_6_gram76_run32 : Option (Grid 12) := box19941_6_gram76_run32Rows.map Grid.ofRows
private theorem box19941_6_gram76_run32_eq : (box19941_6_gram76_run0.bind (run row19941Orientation.signs 32 0x6420649840b68496429642b5926560b486949564b65486b3b6a3b2a3a263b653956260526532954184b064b063b0b630a630b6a760b49184b654a0b380736052a6326532a0b150b140b1b680b7306320b6a7)) = box19941_6_gram76_run32 := by decide +kernel

private def box19941_6_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram76_run32.bind (run row19941Orientation.signs 9 0x6420649840b68496429642b5926560b48694))).map Grid.toRows)
private def box19941_6_gram76_run64 : Option (Grid 12) := box19941_6_gram76_run64Rows.map Grid.ofRows
private theorem box19941_6_gram76_run64_eq : (box19941_6_gram76_run32.bind (run row19941Orientation.signs 9 0x6420649840b68496429642b5926560b48694)) = box19941_6_gram76_run64 := by decide +kernel

private theorem box19941_6_gram76_run : box19941_6_gram74_right.bind (run row19941Orientation.signs 73 0x6420649840b68496429642b5926560b486949564b65486b3b6a3b2a3a263b653956260526532954184b064b063b0b630a630b6a760b49184b654a0b380736052a6326532a0b150b140b1b680b7306320b6a7869487b3b073a073a2536052653250b1b671a34184b064b0b7306320b6a770b3b07370b1b671a67143516120a2b5a5b4a1b4b073605254b150b1b251b051b731) = box19941_6_gram76_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x6420649840b68496429642b5926560b486949564b65486b3b6a3b2a3a263b653956260526532954184b064b063b0b630a630b6a760b49184b654a0b380736052a6326532a0b150b140b1b680b7306320b6a7869487b3b073a073a2536052653250b1b671a34184b064b0b7306320b6a770b3b07370b1b671a67143516120a2b5a5b4a1b4b073605254b150b1b251b051b731 box19941_6_gram76_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x6420649840b68496429642b5926560b486949564b65486b3b6a3b2a3a263b653956260526532954184b064b063b0b630a630b6a760b49184b654a0b380736052a6326532a0b150b140b1b680b7306320b6a7 box19941_6_gram76_run32_eq (box19941_6_gram76_run64_eq))

def box19941_6_gram76 : Tree 12 := .close 73 0x6420649840b68496429642b5926560b486949564b65486b3b6a3b2a3a263b653956260526532954184b064b063b0b630a630b6a760b49184b654a0b380736052a6326532a0b150b140b1b680b7306320b6a7869487b3b073a073a2536052653250b1b671a34184b064b0b7306320b6a770b3b07370b1b671a67143516120a2b5a5b4a1b4b073605254b150b1b251b051b731
private theorem box19941_6_gram76_checked : box19941_6_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram74_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram76_run (by decide +kernel)

def box19941_6_gram74 : Tree 12 := .split 11 0x65326320b073605250b170818173b073708187b381b3 1 11 (75657216299184) box19941_6_gram75 box19941_6_gram76
private theorem box19941_6_gram74_checked : box19941_6_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram74_run box19941_6_gram74_left_eq box19941_6_gram74_right_eq box19941_6_gram75_checked box19941_6_gram76_checked

def box19941_6_gram70 : Tree 12 := .split 1 0xa1b4 3 11 (-125450766739610) box19941_6_gram71 box19941_6_gram74
private theorem box19941_6_gram70_checked : box19941_6_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram70_run box19941_6_gram70_left_eq box19941_6_gram70_right_eq box19941_6_gram71_checked box19941_6_gram74_checked

private def box19941_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram69_right.bind (run row19941Orientation.signs 27 0x70b171ba70b4b754b07374ba70b4b754b07374ba70b4b754b07375ba74bab754a34174ba70b4b754435175ba74baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_6_gram77_run0 : Option (Grid 12) := box19941_6_gram77_run0Rows.map Grid.ofRows
private theorem box19941_6_gram77_run0_eq : (box19941_6_gram69_right.bind (run row19941Orientation.signs 27 0x70b171ba70b4b754b07374ba70b4b754b07374ba70b4b754b07375ba74bab754a34174ba70b4b754435175ba74baa5b4a1b474b154b1)) = box19941_6_gram77_run0 := by decide +kernel

private theorem box19941_6_gram77_run : box19941_6_gram69_right.bind (run row19941Orientation.signs 27 0x70b171ba70b4b754b07374ba70b4b754b07374ba70b4b754b07375ba74bab754a34174ba70b4b754435175ba74baa5b4a1b474b154b1) = box19941_6_gram77_run0 :=
  box19941_6_gram77_run0_eq

private def box19941_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram77_run0 0 0 3 11 (-125450766739610) false).map Grid.toRows)
private def box19941_6_gram77_left : Option (Grid 12) := box19941_6_gram77_leftRows.map Grid.ofRows
private theorem box19941_6_gram77_left_eq : splitChild? row19941Orientation.signs box19941_6_gram77_run0 0 0 3 11 (-125450766739610) false = box19941_6_gram77_left := by decide +kernel

private def box19941_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram77_run0 0 0 3 11 (-125450766739610) true).map Grid.toRows)
private def box19941_6_gram77_right : Option (Grid 12) := box19941_6_gram77_rightRows.map Grid.ofRows
private theorem box19941_6_gram77_right_eq : splitChild? row19941Orientation.signs box19941_6_gram77_run0 0 0 3 11 (-125450766739610) true = box19941_6_gram77_right := by decide +kernel

private def box19941_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram77_left.bind (run row19941Orientation.signs 32 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671612061b460b464b1b6a7a6536532b6716320612075b4605250b140b184b074ba71baa3b7b073b7317031))).map Grid.toRows)
private def box19941_6_gram78_run0 : Option (Grid 12) := box19941_6_gram78_run0Rows.map Grid.ofRows
private theorem box19941_6_gram78_run0_eq : (box19941_6_gram77_left.bind (run row19941Orientation.signs 32 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671612061b460b464b1b6a7a6536532b6716320612075b4605250b140b184b074ba71baa3b7b073b7317031)) = box19941_6_gram78_run0 := by decide +kernel

private def box19941_6_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram78_run0.bind (run row19941Orientation.signs 9 0xb6a761b460b4a67464b1b6716120b6a761b4))).map Grid.toRows)
private def box19941_6_gram78_run32 : Option (Grid 12) := box19941_6_gram78_run32Rows.map Grid.ofRows
private theorem box19941_6_gram78_run32_eq : (box19941_6_gram78_run0.bind (run row19941Orientation.signs 9 0xb6a761b460b4a67464b1b6716120b6a761b4)) = box19941_6_gram78_run32 := by decide +kernel

private theorem box19941_6_gram78_run : box19941_6_gram77_left.bind (run row19941Orientation.signs 41 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671612061b460b464b1b6a7a6536532b6716320612075b4605250b140b184b074ba71baa3b7b073b7317031) = box19941_6_gram78_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671612061b460b464b1b6a7a6536532b6716320612075b4605250b140b184b074ba71baa3b7b073b7317031 box19941_6_gram78_run0_eq (box19941_6_gram78_run32_eq)

private def box19941_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram78_run32 0 0 1 11 (75657216299184) false).map Grid.toRows)
private def box19941_6_gram78_left : Option (Grid 12) := box19941_6_gram78_leftRows.map Grid.ofRows
private theorem box19941_6_gram78_left_eq : splitChild? row19941Orientation.signs box19941_6_gram78_run32 0 0 1 11 (75657216299184) false = box19941_6_gram78_left := by decide +kernel

private def box19941_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram78_run32 0 0 1 11 (75657216299184) true).map Grid.toRows)
private def box19941_6_gram78_right : Option (Grid 12) := box19941_6_gram78_rightRows.map Grid.ofRows
private theorem box19941_6_gram78_right_eq : splitChild? row19941Orientation.signs box19941_6_gram78_run32 0 0 1 11 (75657216299184) true = box19941_6_gram78_right := by decide +kernel

private def box19941_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram78_left.bind (run row19941Orientation.signs 32 0xb064b654b054b07350626052653250b140b1b6a1b74164b0b6806370613074bab6a7637561b460b48694b654b07360526532a6b1b741703184b064b0b680612074ba71bab6a76375a1b461b460b48694a674605275b174b164b154b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_6_gram79_run0 : Option (Grid 12) := box19941_6_gram79_run0Rows.map Grid.ofRows
private theorem box19941_6_gram79_run0_eq : (box19941_6_gram78_left.bind (run row19941Orientation.signs 32 0xb064b654b054b07350626052653250b140b1b6a1b74164b0b6806370613074bab6a7637561b460b48694b654b07360526532a6b1b741703184b064b0b680612074ba71bab6a76375a1b461b460b48694a674605275b174b164b154b150b140b1b671b051b731)) = box19941_6_gram79_run0 := by decide +kernel

private def box19941_6_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram79_run0.bind (run row19941Orientation.signs 19 0xb064b654b054b07350626052653250b140b1b6a1b74164b0b6806370613074bab6a7637561b4))).map Grid.toRows)
private def box19941_6_gram79_run32 : Option (Grid 12) := box19941_6_gram79_run32Rows.map Grid.ofRows
private theorem box19941_6_gram79_run32_eq : (box19941_6_gram79_run0.bind (run row19941Orientation.signs 19 0xb064b654b054b07350626052653250b140b1b6a1b74164b0b6806370613074bab6a7637561b4)) = box19941_6_gram79_run32 := by decide +kernel

private theorem box19941_6_gram79_run : box19941_6_gram78_left.bind (run row19941Orientation.signs 51 0xb064b654b054b07350626052653250b140b1b6a1b74164b0b6806370613074bab6a7637561b460b48694b654b07360526532a6b1b741703184b064b0b680612074ba71bab6a76375a1b461b460b48694a674605275b174b164b154b150b140b1b671b051b731) = box19941_6_gram79_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xb064b654b054b07350626052653250b140b1b6a1b74164b0b6806370613074bab6a7637561b460b48694b654b07360526532a6b1b741703184b064b0b680612074ba71bab6a76375a1b461b460b48694a674605275b174b164b154b150b140b1b671b051b731 box19941_6_gram79_run0_eq (box19941_6_gram79_run32_eq)

def box19941_6_gram79 : Tree 12 := .close 51 0xb064b654b054b07350626052653250b140b1b6a1b74164b0b6806370613074bab6a7637561b460b48694b654b07360526532a6b1b741703184b064b0b680612074ba71bab6a76375a1b461b460b48694a674605275b174b164b154b150b140b1b671b051b731
private theorem box19941_6_gram79_checked : box19941_6_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram79_run (by decide +kernel)

private def box19941_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram78_right.bind (run row19941Orientation.signs 32 0x76306310637561b460b4b654b054b07350626052653275b163b150b140b1b341703164b043b0612071bab6a7a1b460b4b0736052a6b164b154b150b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_6_gram80_run0 : Option (Grid 12) := box19941_6_gram80_run0Rows.map Grid.ofRows
private theorem box19941_6_gram80_run0_eq : (box19941_6_gram78_right.bind (run row19941Orientation.signs 32 0x76306310637561b460b4b654b054b07350626052653275b163b150b140b1b341703164b043b0612071bab6a7a1b460b4b0736052a6b164b154b150b140b1b671b051b7316120)) = box19941_6_gram80_run0 := by decide +kernel

private def box19941_6_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram80_run0.bind (run row19941Orientation.signs 3 0x763063106375))).map Grid.toRows)
private def box19941_6_gram80_run32 : Option (Grid 12) := box19941_6_gram80_run32Rows.map Grid.ofRows
private theorem box19941_6_gram80_run32_eq : (box19941_6_gram80_run0.bind (run row19941Orientation.signs 3 0x763063106375)) = box19941_6_gram80_run32 := by decide +kernel

private theorem box19941_6_gram80_run : box19941_6_gram78_right.bind (run row19941Orientation.signs 35 0x76306310637561b460b4b654b054b07350626052653275b163b150b140b1b341703164b043b0612071bab6a7a1b460b4b0736052a6b164b154b150b140b1b671b051b7316120) = box19941_6_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x76306310637561b460b4b654b054b07350626052653275b163b150b140b1b341703164b043b0612071bab6a7a1b460b4b0736052a6b164b154b150b140b1b671b051b7316120 box19941_6_gram80_run0_eq (box19941_6_gram80_run32_eq)

def box19941_6_gram80 : Tree 12 := .close 35 0x76306310637561b460b4b654b054b07350626052653275b163b150b140b1b341703164b043b0612071bab6a7a1b460b4b0736052a6b164b154b150b140b1b671b051b7316120
private theorem box19941_6_gram80_checked : box19941_6_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram80_run (by decide +kernel)

def box19941_6_gram78 : Tree 12 := .split 41 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b671612061b460b464b1b6a7a6536532b6716320612075b4605250b140b184b074ba71baa3b7b073b7317031 1 11 (75657216299184) box19941_6_gram79 box19941_6_gram80
private theorem box19941_6_gram78_checked : box19941_6_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram77_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram78_run box19941_6_gram78_left_eq box19941_6_gram78_right_eq box19941_6_gram79_checked box19941_6_gram80_checked

private def box19941_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram77_right.bind (run row19941Orientation.signs 26 0x869464b0b6a7a6536532b671632075b461526052653250b184b0632074ba71bab073605250b140b1b730b073b730b073b7307031))).map Grid.toRows)
private def box19941_6_gram81_run0 : Option (Grid 12) := box19941_6_gram81_run0Rows.map Grid.ofRows
private theorem box19941_6_gram81_run0_eq : (box19941_6_gram77_right.bind (run row19941Orientation.signs 26 0x869464b0b6a7a6536532b671632075b461526052653250b184b0632074ba71bab073605250b140b1b730b073b730b073b7307031)) = box19941_6_gram81_run0 := by decide +kernel

private theorem box19941_6_gram81_run : box19941_6_gram77_right.bind (run row19941Orientation.signs 26 0x869464b0b6a7a6536532b671632075b461526052653250b184b0632074ba71bab073605250b140b1b730b073b730b073b7307031) = box19941_6_gram81_run0 :=
  box19941_6_gram81_run0_eq

private def box19941_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram81_run0 0 0 1 11 (75657216299184) false).map Grid.toRows)
private def box19941_6_gram81_left : Option (Grid 12) := box19941_6_gram81_leftRows.map Grid.ofRows
private theorem box19941_6_gram81_left_eq : splitChild? row19941Orientation.signs box19941_6_gram81_run0 0 0 1 11 (75657216299184) false = box19941_6_gram81_left := by decide +kernel

private def box19941_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram81_run0 0 0 1 11 (75657216299184) true).map Grid.toRows)
private def box19941_6_gram81_right : Option (Grid 12) := box19941_6_gram81_rightRows.map Grid.ofRows
private theorem box19941_6_gram81_right_eq : splitChild? row19941Orientation.signs box19941_6_gram81_run0 0 0 1 11 (75657216299184) true = box19941_6_gram81_right := by decide +kernel

private def box19941_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram81_left.bind (run row19941Orientation.signs 11 0x65326350654065206320531060b4605250b140b1b031))).map Grid.toRows)
private def box19941_6_gram82_run0 : Option (Grid 12) := box19941_6_gram82_run0Rows.map Grid.ofRows
private theorem box19941_6_gram82_run0_eq : (box19941_6_gram81_left.bind (run row19941Orientation.signs 11 0x65326350654065206320531060b4605250b140b1b031)) = box19941_6_gram82_run0 := by decide +kernel

private theorem box19941_6_gram82_run : box19941_6_gram81_left.bind (run row19941Orientation.signs 11 0x65326350654065206320531060b4605250b140b1b031) = box19941_6_gram82_run0 :=
  box19941_6_gram82_run0_eq

def box19941_6_gram82 : Tree 12 := .close 11 0x65326350654065206320531060b4605250b140b1b031
private theorem box19941_6_gram82_checked : box19941_6_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram81_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram82_run (by decide +kernel)

private def box19941_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram81_right.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a163b061b0b640b630b6a761b460b4b654a654b073a65360526532a5b150b140b1a34164b043b0b680b73063205310b6a7a1b4b75480b3b073a6536052a5b174b154b1a3b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_6_gram83_run0 : Option (Grid 12) := box19941_6_gram83_run0Rows.map Grid.ofRows
private theorem box19941_6_gram83_run0_eq : (box19941_6_gram81_right.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a163b061b0b640b630b6a761b460b4b654a654b073a65360526532a5b150b140b1a34164b043b0b680b73063205310b6a7a1b4b75480b3b073a6536052a5b174b154b1a3b150b140b1b671b051b731)) = box19941_6_gram83_run0 := by decide +kernel

private def box19941_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram83_run0.bind (run row19941Orientation.signs 12 0x6052653265b150b1b6a163b061b0b640b630b6a761b460b4))).map Grid.toRows)
private def box19941_6_gram83_run32 : Option (Grid 12) := box19941_6_gram83_run32Rows.map Grid.ofRows
private theorem box19941_6_gram83_run32_eq : (box19941_6_gram83_run0.bind (run row19941Orientation.signs 12 0x6052653265b150b1b6a163b061b0b640b630b6a761b460b4)) = box19941_6_gram83_run32 := by decide +kernel

private theorem box19941_6_gram83_run : box19941_6_gram81_right.bind (run row19941Orientation.signs 44 0x6052653265b150b1b6a163b061b0b640b630b6a761b460b4b654a654b073a65360526532a5b150b140b1a34164b043b0b680b73063205310b6a7a1b4b75480b3b073a6536052a5b174b154b1a3b150b140b1b671b051b731) = box19941_6_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x6052653265b150b1b6a163b061b0b640b630b6a761b460b4b654a654b073a65360526532a5b150b140b1a34164b043b0b680b73063205310b6a7a1b4b75480b3b073a6536052a5b174b154b1a3b150b140b1b671b051b731 box19941_6_gram83_run0_eq (box19941_6_gram83_run32_eq)

def box19941_6_gram83 : Tree 12 := .close 44 0x6052653265b150b1b6a163b061b0b640b630b6a761b460b4b654a654b073a65360526532a5b150b140b1a34164b043b0b680b73063205310b6a7a1b4b75480b3b073a6536052a5b174b154b1a3b150b140b1b671b051b731
private theorem box19941_6_gram83_checked : box19941_6_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram81_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram83_run (by decide +kernel)

def box19941_6_gram81 : Tree 12 := .split 26 0x869464b0b6a7a6536532b671632075b461526052653250b184b0632074ba71bab073605250b140b1b730b073b730b073b7307031 1 11 (75657216299184) box19941_6_gram82 box19941_6_gram83
private theorem box19941_6_gram81_checked : box19941_6_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram77_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram81_run box19941_6_gram81_left_eq box19941_6_gram81_right_eq box19941_6_gram82_checked box19941_6_gram83_checked

def box19941_6_gram77 : Tree 12 := .split 27 0x70b171ba70b4b754b07374ba70b4b754b07374ba70b4b754b07375ba74bab754a34174ba70b4b754435175ba74baa5b4a1b474b154b1 3 11 (-125450766739610) box19941_6_gram78 box19941_6_gram81
private theorem box19941_6_gram77_checked : box19941_6_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram77_run box19941_6_gram77_left_eq box19941_6_gram77_right_eq box19941_6_gram78_checked box19941_6_gram81_checked

def box19941_6_gram69 : Tree 12 := .split 2 0xb051b731 4 11 (40359845613659) box19941_6_gram70 box19941_6_gram77
private theorem box19941_6_gram69_checked : box19941_6_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram69_run box19941_6_gram69_left_eq box19941_6_gram69_right_eq box19941_6_gram70_checked box19941_6_gram77_checked

private def box19941_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram68_right.bind (run row19941Orientation.signs 11 0x65326320605250b1b073708187b381b3b251b051b731))).map Grid.toRows)
private def box19941_6_gram84_run0 : Option (Grid 12) := box19941_6_gram84_run0Rows.map Grid.ofRows
private theorem box19941_6_gram84_run0_eq : (box19941_6_gram68_right.bind (run row19941Orientation.signs 11 0x65326320605250b1b073708187b381b3b251b051b731)) = box19941_6_gram84_run0 := by decide +kernel

private theorem box19941_6_gram84_run : box19941_6_gram68_right.bind (run row19941Orientation.signs 11 0x65326320605250b1b073708187b381b3b251b051b731) = box19941_6_gram84_run0 :=
  box19941_6_gram84_run0_eq

private def box19941_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram84_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram84_left : Option (Grid 12) := box19941_6_gram84_leftRows.map Grid.ofRows
private theorem box19941_6_gram84_left_eq : splitChild? row19941Orientation.signs box19941_6_gram84_run0 0 0 4 11 (40359845613659) false = box19941_6_gram84_left := by decide +kernel

private def box19941_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram84_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram84_right : Option (Grid 12) := box19941_6_gram84_rightRows.map Grid.ofRows
private theorem box19941_6_gram84_right_eq : splitChild? row19941Orientation.signs box19941_6_gram84_run0 0 0 4 11 (40359845613659) true = box19941_6_gram84_right := by decide +kernel

private def box19941_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram84_left.bind (run row19941Orientation.signs 32 0x60b4506264b060b4b654b67164b06120b6a760b4a6326532b67164b063206120b6a760b46052a632b6716320b6a750b4a653a2536052a3414031a2b5a5b4a1b450b454b143b1))).map Grid.toRows)
private def box19941_6_gram85_run0 : Option (Grid 12) := box19941_6_gram85_run0Rows.map Grid.ofRows
private theorem box19941_6_gram85_run0_eq : (box19941_6_gram84_left.bind (run row19941Orientation.signs 32 0x60b4506264b060b4b654b67164b06120b6a760b4a6326532b67164b063206120b6a760b46052a632b6716320b6a750b4a653a2536052a3414031a2b5a5b4a1b450b454b143b1)) = box19941_6_gram85_run0 := by decide +kernel

private def box19941_6_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram85_run0.bind (run row19941Orientation.signs 3 0x60b4506264b0))).map Grid.toRows)
private def box19941_6_gram85_run32 : Option (Grid 12) := box19941_6_gram85_run32Rows.map Grid.ofRows
private theorem box19941_6_gram85_run32_eq : (box19941_6_gram85_run0.bind (run row19941Orientation.signs 3 0x60b4506264b0)) = box19941_6_gram85_run32 := by decide +kernel

private theorem box19941_6_gram85_run : box19941_6_gram84_left.bind (run row19941Orientation.signs 35 0x60b4506264b060b4b654b67164b06120b6a760b4a6326532b67164b063206120b6a760b46052a632b6716320b6a750b4a653a2536052a3414031a2b5a5b4a1b450b454b143b1) = box19941_6_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x60b4506264b060b4b654b67164b06120b6a760b4a6326532b67164b063206120b6a760b46052a632b6716320b6a750b4a653a2536052a3414031a2b5a5b4a1b450b454b143b1 box19941_6_gram85_run0_eq (box19941_6_gram85_run32_eq)

private def box19941_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram85_run32 0 0 3 11 (-125450766739610) false).map Grid.toRows)
private def box19941_6_gram85_left : Option (Grid 12) := box19941_6_gram85_leftRows.map Grid.ofRows
private theorem box19941_6_gram85_left_eq : splitChild? row19941Orientation.signs box19941_6_gram85_run32 0 0 3 11 (-125450766739610) false = box19941_6_gram85_left := by decide +kernel

private def box19941_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram85_run32 0 0 3 11 (-125450766739610) true).map Grid.toRows)
private def box19941_6_gram85_right : Option (Grid 12) := box19941_6_gram85_rightRows.map Grid.ofRows
private theorem box19941_6_gram85_right_eq : splitChild? row19941Orientation.signs box19941_6_gram85_run32 0 0 3 11 (-125450766739610) true = box19941_6_gram85_right := by decide +kernel

private def box19941_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram85_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram86_run0 : Option (Grid 12) := box19941_6_gram86_run0Rows.map Grid.ofRows
private theorem box19941_6_gram86_run0_eq : (box19941_6_gram85_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram86_run0 := by decide +kernel

private theorem box19941_6_gram86_run : box19941_6_gram85_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram86_run0 :=
  box19941_6_gram86_run0_eq

def box19941_6_gram86 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram86_checked : box19941_6_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram86_run (by decide +kernel)

private def box19941_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram85_right.bind (run row19941Orientation.signs 32 0x429642b592659564b2a3a2636532954164b063b06370b6a760b49184b65470b36052a6326532b051403184b064b0637043ba60b450b4a2b370b3b073b2535062b051))).map Grid.toRows)
private def box19941_6_gram87_run0 : Option (Grid 12) := box19941_6_gram87_run0Rows.map Grid.ofRows
private theorem box19941_6_gram87_run0_eq : (box19941_6_gram85_right.bind (run row19941Orientation.signs 32 0x429642b592659564b2a3a2636532954164b063b06370b6a760b49184b65470b36052a6326532b051403184b064b0637043ba60b450b4a2b370b3b073b2535062b051)) = box19941_6_gram87_run0 := by decide +kernel

private def box19941_6_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram87_run0.bind (run row19941Orientation.signs 1 0x4296))).map Grid.toRows)
private def box19941_6_gram87_run32 : Option (Grid 12) := box19941_6_gram87_run32Rows.map Grid.ofRows
private theorem box19941_6_gram87_run32_eq : (box19941_6_gram87_run0.bind (run row19941Orientation.signs 1 0x4296)) = box19941_6_gram87_run32 := by decide +kernel

private theorem box19941_6_gram87_run : box19941_6_gram85_right.bind (run row19941Orientation.signs 33 0x429642b592659564b2a3a2636532954164b063b06370b6a760b49184b65470b36052a6326532b051403184b064b0637043ba60b450b4a2b370b3b073b2535062b051) = box19941_6_gram87_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x429642b592659564b2a3a2636532954164b063b06370b6a760b49184b65470b36052a6326532b051403184b064b0637043ba60b450b4a2b370b3b073b2535062b051 box19941_6_gram87_run0_eq (box19941_6_gram87_run32_eq)

def box19941_6_gram87 : Tree 12 := .close 33 0x429642b592659564b2a3a2636532954164b063b06370b6a760b49184b65470b36052a6326532b051403184b064b0637043ba60b450b4a2b370b3b073b2535062b051
private theorem box19941_6_gram87_checked : box19941_6_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram87_run (by decide +kernel)

def box19941_6_gram85 : Tree 12 := .split 35 0x60b4506264b060b4b654b67164b06120b6a760b4a6326532b67164b063206120b6a760b46052a632b6716320b6a750b4a653a2536052a3414031a2b5a5b4a1b450b454b143b1 3 11 (-125450766739610) box19941_6_gram86 box19941_6_gram87
private theorem box19941_6_gram85_checked : box19941_6_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram84_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram85_run box19941_6_gram85_left_eq box19941_6_gram85_right_eq box19941_6_gram86_checked box19941_6_gram87_checked

private def box19941_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram84_right.bind (run row19941Orientation.signs 32 0x6053536250626052653265b150b15361b65163b061baa1b561b5b16561b460b4b654653264b1b651b05163b054b6a57661b561b4b654b05450626532637560b4b6546532b6a764b56375a6326532b671b6a7a2766375a653a253725361526532a341637575b4605250b14351a25174baa5b4a1b4b07354b1b341))).map Grid.toRows)
private def box19941_6_gram88_run0 : Option (Grid 12) := box19941_6_gram88_run0Rows.map Grid.ofRows
private theorem box19941_6_gram88_run0_eq : (box19941_6_gram84_right.bind (run row19941Orientation.signs 32 0x6053536250626052653265b150b15361b65163b061baa1b561b5b16561b460b4b654653264b1b651b05163b054b6a57661b561b4b654b05450626532637560b4b6546532b6a764b56375a6326532b671b6a7a2766375a653a253725361526532a341637575b4605250b14351a25174baa5b4a1b4b07354b1b341)) = box19941_6_gram88_run0 := by decide +kernel

private def box19941_6_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram88_run0.bind (run row19941Orientation.signs 29 0x6053536250626052653265b150b15361b65163b061baa1b561b5b16561b460b4b654653264b1b651b05163b054b6a57661b561b4b654b0545062))).map Grid.toRows)
private def box19941_6_gram88_run32 : Option (Grid 12) := box19941_6_gram88_run32Rows.map Grid.ofRows
private theorem box19941_6_gram88_run32_eq : (box19941_6_gram88_run0.bind (run row19941Orientation.signs 29 0x6053536250626052653265b150b15361b65163b061baa1b561b5b16561b460b4b654653264b1b651b05163b054b6a57661b561b4b654b0545062)) = box19941_6_gram88_run32 := by decide +kernel

private theorem box19941_6_gram88_run : box19941_6_gram84_right.bind (run row19941Orientation.signs 61 0x6053536250626052653265b150b15361b65163b061baa1b561b5b16561b460b4b654653264b1b651b05163b054b6a57661b561b4b654b05450626532637560b4b6546532b6a764b56375a6326532b671b6a7a2766375a653a253725361526532a341637575b4605250b14351a25174baa5b4a1b4b07354b1b341) = box19941_6_gram88_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x6053536250626052653265b150b15361b65163b061baa1b561b5b16561b460b4b654653264b1b651b05163b054b6a57661b561b4b654b05450626532637560b4b6546532b6a764b56375a6326532b671b6a7a2766375a653a253725361526532a341637575b4605250b14351a25174baa5b4a1b4b07354b1b341 box19941_6_gram88_run0_eq (box19941_6_gram88_run32_eq)

def box19941_6_gram88 : Tree 12 := .close 61 0x6053536250626052653265b150b15361b65163b061baa1b561b5b16561b460b4b654653264b1b651b05163b054b6a57661b561b4b654b05450626532637560b4b6546532b6a764b56375a6326532b671b6a7a2766375a653a253725361526532a341637575b4605250b14351a25174baa5b4a1b4b07354b1b341
private theorem box19941_6_gram88_checked : box19941_6_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram88_run (by decide +kernel)

def box19941_6_gram84 : Tree 12 := .split 11 0x65326320605250b1b073708187b381b3b251b051b731 4 11 (40359845613659) box19941_6_gram85 box19941_6_gram88
private theorem box19941_6_gram84_checked : box19941_6_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram84_run box19941_6_gram84_left_eq box19941_6_gram84_right_eq box19941_6_gram85_checked box19941_6_gram88_checked

def box19941_6_gram68 : Tree 12 := .split 0 0x0 1 11 (87423006527693) box19941_6_gram69 box19941_6_gram84
private theorem box19941_6_gram68_checked : box19941_6_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram68_run box19941_6_gram68_left_eq box19941_6_gram68_right_eq box19941_6_gram69_checked box19941_6_gram84_checked

def box19941_6_gram66 : Tree 12 := .split 1 0xb341 3 11 (-139946946494510) box19941_6_gram67 box19941_6_gram68
theorem box19941_6_gram66_checked : box19941_6_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram65_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram66_run box19941_6_gram66_left_eq box19941_6_gram66_right_eq box19941_6_gram67_checked box19941_6_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
