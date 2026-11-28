module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_18_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram12_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_18_gram28_run0 : Option (Grid 12) := box19941_18_gram28_run0Rows.map Grid.ofRows
private theorem box19941_18_gram28_run0_eq : (box19941_18_gram12_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_18_gram28_run0 := by decide +kernel

private theorem box19941_18_gram28_run : box19941_18_gram12_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_18_gram28_run0 :=
  box19941_18_gram28_run0_eq

private def box19941_18_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram28_run0 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram28_left : Option (Grid 12) := box19941_18_gram28_leftRows.map Grid.ofRows
private theorem box19941_18_gram28_left_eq : splitChild? row19941Orientation.signs box19941_18_gram28_run0 0 0 4 11 (46314921535971) false = box19941_18_gram28_left := by decide +kernel

private def box19941_18_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram28_run0 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram28_right : Option (Grid 12) := box19941_18_gram28_rightRows.map Grid.ofRows
private theorem box19941_18_gram28_right_eq : splitChild? row19941Orientation.signs box19941_18_gram28_run0 0 0 4 11 (46314921535971) true = box19941_18_gram28_right := by decide +kernel

private def box19941_18_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram28_left.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_18_gram29_run0 : Option (Grid 12) := box19941_18_gram29_run0Rows.map Grid.ofRows
private theorem box19941_18_gram29_run0_eq : (box19941_18_gram28_left.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_18_gram29_run0 := by decide +kernel

private theorem box19941_18_gram29_run : box19941_18_gram28_left.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_18_gram29_run0 :=
  box19941_18_gram29_run0_eq

private def box19941_18_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram29_run0 0 0 3 11 (-126806222895173) false).map Grid.toRows)
private def box19941_18_gram29_left : Option (Grid 12) := box19941_18_gram29_leftRows.map Grid.ofRows
private theorem box19941_18_gram29_left_eq : splitChild? row19941Orientation.signs box19941_18_gram29_run0 0 0 3 11 (-126806222895173) false = box19941_18_gram29_left := by decide +kernel

private def box19941_18_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram29_run0 0 0 3 11 (-126806222895173) true).map Grid.toRows)
private def box19941_18_gram29_right : Option (Grid 12) := box19941_18_gram29_rightRows.map Grid.ofRows
private theorem box19941_18_gram29_right_eq : splitChild? row19941Orientation.signs box19941_18_gram29_run0 0 0 3 11 (-126806222895173) true = box19941_18_gram29_right := by decide +kernel

private def box19941_18_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram29_left.bind (run row19941Orientation.signs 3 0x81b093b8b031))).map Grid.toRows)
private def box19941_18_gram30_run0 : Option (Grid 12) := box19941_18_gram30_run0Rows.map Grid.ofRows
private theorem box19941_18_gram30_run0_eq : (box19941_18_gram29_left.bind (run row19941Orientation.signs 3 0x81b093b8b031)) = box19941_18_gram30_run0 := by decide +kernel

private theorem box19941_18_gram30_run : box19941_18_gram29_left.bind (run row19941Orientation.signs 3 0x81b093b8b031) = box19941_18_gram30_run0 :=
  box19941_18_gram30_run0_eq

private def box19941_18_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram30_run0 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram30_left : Option (Grid 12) := box19941_18_gram30_leftRows.map Grid.ofRows
private theorem box19941_18_gram30_left_eq : splitChild? row19941Orientation.signs box19941_18_gram30_run0 0 0 1 11 (34816164198942) false = box19941_18_gram30_left := by decide +kernel

private def box19941_18_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram30_run0 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram30_right : Option (Grid 12) := box19941_18_gram30_rightRows.map Grid.ofRows
private theorem box19941_18_gram30_right_eq : splitChild? row19941Orientation.signs box19941_18_gram30_run0 0 0 1 11 (34816164198942) true = box19941_18_gram30_right := by decide +kernel

private def box19941_18_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram30_left.bind (run row19941Orientation.signs 32 0x60526532635150415431403161b0b6904390b98093b86094904353629062b6526532b940b240324093b890b863946094908442939083b9439243906284b064b093b8b94392436052b6716571803161b093b850b484b381b34253b943b65254b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_18_gram31_run0 : Option (Grid 12) := box19941_18_gram31_run0Rows.map Grid.ofRows
private theorem box19941_18_gram31_run0_eq : (box19941_18_gram30_left.bind (run row19941Orientation.signs 32 0x60526532635150415431403161b0b6904390b98093b86094904353629062b6526532b940b240324093b890b863946094908442939083b9439243906284b064b093b8b94392436052b6716571803161b093b850b484b381b34253b943b65254b143b142b140b1b671b251b731b031)) = box19941_18_gram31_run0 := by decide +kernel

private def box19941_18_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram31_run0.bind (run row19941Orientation.signs 23 0x60526532635150415431403161b0b6904390b98093b86094904353629062b6526532b940b240324093b890b86394))).map Grid.toRows)
private def box19941_18_gram31_run32 : Option (Grid 12) := box19941_18_gram31_run32Rows.map Grid.ofRows
private theorem box19941_18_gram31_run32_eq : (box19941_18_gram31_run0.bind (run row19941Orientation.signs 23 0x60526532635150415431403161b0b6904390b98093b86094904353629062b6526532b940b240324093b890b86394)) = box19941_18_gram31_run32 := by decide +kernel

private theorem box19941_18_gram31_run : box19941_18_gram30_left.bind (run row19941Orientation.signs 55 0x60526532635150415431403161b0b6904390b98093b86094904353629062b6526532b940b240324093b890b863946094908442939083b9439243906284b064b093b8b94392436052b6716571803161b093b850b484b381b34253b943b65254b143b142b140b1b671b251b731b031) = box19941_18_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x60526532635150415431403161b0b6904390b98093b86094904353629062b6526532b940b240324093b890b863946094908442939083b9439243906284b064b093b8b94392436052b6716571803161b093b850b484b381b34253b943b65254b143b142b140b1b671b251b731b031 box19941_18_gram31_run0_eq (box19941_18_gram31_run32_eq)

def box19941_18_gram31 : Tree 12 := .close 55 0x60526532635150415431403161b0b6904390b98093b86094904353629062b6526532b940b240324093b890b863946094908442939083b9439243906284b064b093b8b94392436052b6716571803161b093b850b484b381b34253b943b65254b143b142b140b1b671b251b731b031
private theorem box19941_18_gram31_checked : box19941_18_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram31_run (by decide +kernel)

private def box19941_18_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram30_right.bind (run row19941Orientation.signs 27 0xb680b6408694b65260526532b671635184b064b061b06052653250b1b671803161b0652050b481b354b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_18_gram32_run0 : Option (Grid 12) := box19941_18_gram32_run0Rows.map Grid.ofRows
private theorem box19941_18_gram32_run0_eq : (box19941_18_gram30_right.bind (run row19941Orientation.signs 27 0xb680b6408694b65260526532b671635184b064b061b06052653250b1b671803161b0652050b481b354b140b1b671b251b051b731b031)) = box19941_18_gram32_run0 := by decide +kernel

private theorem box19941_18_gram32_run : box19941_18_gram30_right.bind (run row19941Orientation.signs 27 0xb680b6408694b65260526532b671635184b064b061b06052653250b1b671803161b0652050b481b354b140b1b671b251b051b731b031) = box19941_18_gram32_run0 :=
  box19941_18_gram32_run0_eq

def box19941_18_gram32 : Tree 12 := .close 27 0xb680b6408694b65260526532b671635184b064b061b06052653250b1b671803161b0652050b481b354b140b1b671b251b051b731b031
private theorem box19941_18_gram32_checked : box19941_18_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram32_run (by decide +kernel)

def box19941_18_gram30 : Tree 12 := .split 3 0x81b093b8b031 1 11 (34816164198942) box19941_18_gram31 box19941_18_gram32
private theorem box19941_18_gram30_checked : box19941_18_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram29_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram30_run box19941_18_gram30_left_eq box19941_18_gram30_right_eq box19941_18_gram31_checked box19941_18_gram32_checked

private def box19941_18_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram29_right.bind (run row19941Orientation.signs 4 0x543181b043b1b031))).map Grid.toRows)
private def box19941_18_gram33_run0 : Option (Grid 12) := box19941_18_gram33_run0Rows.map Grid.ofRows
private theorem box19941_18_gram33_run0_eq : (box19941_18_gram29_right.bind (run row19941Orientation.signs 4 0x543181b043b1b031)) = box19941_18_gram33_run0 := by decide +kernel

private theorem box19941_18_gram33_run : box19941_18_gram29_right.bind (run row19941Orientation.signs 4 0x543181b043b1b031) = box19941_18_gram33_run0 :=
  box19941_18_gram33_run0_eq

private def box19941_18_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram33_run0 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram33_left : Option (Grid 12) := box19941_18_gram33_leftRows.map Grid.ofRows
private theorem box19941_18_gram33_left_eq : splitChild? row19941Orientation.signs box19941_18_gram33_run0 0 0 1 11 (34816164198942) false = box19941_18_gram33_left := by decide +kernel

private def box19941_18_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram33_run0 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram33_right : Option (Grid 12) := box19941_18_gram33_rightRows.map Grid.ofRows
private theorem box19941_18_gram33_right_eq : splitChild? row19941Orientation.signs box19941_18_gram33_run0 0 0 1 11 (34816164198942) true = box19941_18_gram33_right := by decide +kernel

private def box19941_18_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram33_left.bind (run row19941Orientation.signs 32 0x906260526094924390439062603240b1502164b021b0321093b8908342532153b9439243b05260526532603242b140b1b671502161b021b06320b210321093b8b943b652b0526052803121b06520b210938484b381b343b150b1b671b731b031))).map Grid.toRows)
private def box19941_18_gram34_run0 : Option (Grid 12) := box19941_18_gram34_run0Rows.map Grid.ofRows
private theorem box19941_18_gram34_run0_eq : (box19941_18_gram33_left.bind (run row19941Orientation.signs 32 0x906260526094924390439062603240b1502164b021b0321093b8908342532153b9439243b05260526532603242b140b1b671502161b021b06320b210321093b8b943b652b0526052803121b06520b210938484b381b343b150b1b671b731b031)) = box19941_18_gram34_run0 := by decide +kernel

private def box19941_18_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram34_run0.bind (run row19941Orientation.signs 16 0x906260526094924390439062603240b1502164b021b0321093b8908342532153))).map Grid.toRows)
private def box19941_18_gram34_run32 : Option (Grid 12) := box19941_18_gram34_run32Rows.map Grid.ofRows
private theorem box19941_18_gram34_run32_eq : (box19941_18_gram34_run0.bind (run row19941Orientation.signs 16 0x906260526094924390439062603240b1502164b021b0321093b8908342532153)) = box19941_18_gram34_run32 := by decide +kernel

private theorem box19941_18_gram34_run : box19941_18_gram33_left.bind (run row19941Orientation.signs 48 0x906260526094924390439062603240b1502164b021b0321093b8908342532153b9439243b05260526532603242b140b1b671502161b021b06320b210321093b8b943b652b0526052803121b06520b210938484b381b343b150b1b671b731b031) = box19941_18_gram34_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x906260526094924390439062603240b1502164b021b0321093b8908342532153b9439243b05260526532603242b140b1b671502161b021b06320b210321093b8b943b652b0526052803121b06520b210938484b381b343b150b1b671b731b031 box19941_18_gram34_run0_eq (box19941_18_gram34_run32_eq)

def box19941_18_gram34 : Tree 12 := .close 48 0x906260526094924390439062603240b1502164b021b0321093b8908342532153b9439243b05260526532603242b140b1b671502161b021b06320b210321093b8b943b652b0526052803121b06520b210938484b381b343b150b1b671b731b031
private theorem box19941_18_gram34_checked : box19941_18_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram33_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram34_run (by decide +kernel)

private def box19941_18_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram33_right.bind (run row19941Orientation.signs 15 0x536253b132404253435153415431652043b553b450b454b143b140b1b051))).map Grid.toRows)
private def box19941_18_gram35_run0 : Option (Grid 12) := box19941_18_gram35_run0Rows.map Grid.ofRows
private theorem box19941_18_gram35_run0_eq : (box19941_18_gram33_right.bind (run row19941Orientation.signs 15 0x536253b132404253435153415431652043b553b450b454b143b140b1b051)) = box19941_18_gram35_run0 := by decide +kernel

private theorem box19941_18_gram35_run : box19941_18_gram33_right.bind (run row19941Orientation.signs 15 0x536253b132404253435153415431652043b553b450b454b143b140b1b051) = box19941_18_gram35_run0 :=
  box19941_18_gram35_run0_eq

def box19941_18_gram35 : Tree 12 := .close 15 0x536253b132404253435153415431652043b553b450b454b143b140b1b051
private theorem box19941_18_gram35_checked : box19941_18_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram35_run (by decide +kernel)

def box19941_18_gram33 : Tree 12 := .split 4 0x543181b043b1b031 1 11 (34816164198942) box19941_18_gram34 box19941_18_gram35
private theorem box19941_18_gram33_checked : box19941_18_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram29_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram33_run box19941_18_gram33_left_eq box19941_18_gram33_right_eq box19941_18_gram34_checked box19941_18_gram35_checked

def box19941_18_gram29 : Tree 12 := .split 2 0x437174b1 3 11 (-126806222895173) box19941_18_gram30 box19941_18_gram33
private theorem box19941_18_gram29_checked : box19941_18_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram28_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram29_run box19941_18_gram29_left_eq box19941_18_gram29_right_eq box19941_18_gram30_checked box19941_18_gram33_checked

private def box19941_18_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram28_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_18_gram36_run0 : Option (Grid 12) := box19941_18_gram36_run0Rows.map Grid.ofRows
private theorem box19941_18_gram36_run0_eq : (box19941_18_gram28_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_18_gram36_run0 := by decide +kernel

private theorem box19941_18_gram36_run : box19941_18_gram28_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_18_gram36_run0 :=
  box19941_18_gram36_run0_eq

private def box19941_18_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram36_run0 0 0 3 11 (-126806222895173) false).map Grid.toRows)
private def box19941_18_gram36_left : Option (Grid 12) := box19941_18_gram36_leftRows.map Grid.ofRows
private theorem box19941_18_gram36_left_eq : splitChild? row19941Orientation.signs box19941_18_gram36_run0 0 0 3 11 (-126806222895173) false = box19941_18_gram36_left := by decide +kernel

private def box19941_18_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram36_run0 0 0 3 11 (-126806222895173) true).map Grid.toRows)
private def box19941_18_gram36_right : Option (Grid 12) := box19941_18_gram36_rightRows.map Grid.ofRows
private theorem box19941_18_gram36_right_eq : splitChild? row19941Orientation.signs box19941_18_gram36_run0 0 0 3 11 (-126806222895173) true = box19941_18_gram36_right := by decide +kernel

private def box19941_18_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram36_left.bind (run row19941Orientation.signs 6 0x81b093b881b340b1b731b031))).map Grid.toRows)
private def box19941_18_gram37_run0 : Option (Grid 12) := box19941_18_gram37_run0Rows.map Grid.ofRows
private theorem box19941_18_gram37_run0_eq : (box19941_18_gram36_left.bind (run row19941Orientation.signs 6 0x81b093b881b340b1b731b031)) = box19941_18_gram37_run0 := by decide +kernel

private theorem box19941_18_gram37_run : box19941_18_gram36_left.bind (run row19941Orientation.signs 6 0x81b093b881b340b1b731b031) = box19941_18_gram37_run0 :=
  box19941_18_gram37_run0_eq

private def box19941_18_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram37_run0 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram37_left : Option (Grid 12) := box19941_18_gram37_leftRows.map Grid.ofRows
private theorem box19941_18_gram37_left_eq : splitChild? row19941Orientation.signs box19941_18_gram37_run0 0 0 4 11 (57813678873000) false = box19941_18_gram37_left := by decide +kernel

private def box19941_18_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram37_run0 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram37_right : Option (Grid 12) := box19941_18_gram37_rightRows.map Grid.ofRows
private theorem box19941_18_gram37_right_eq : splitChild? row19941Orientation.signs box19941_18_gram37_run0 0 0 4 11 (57813678873000) true = box19941_18_gram37_right := by decide +kernel

private def box19941_18_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram37_left.bind (run row19941Orientation.signs 1 0x43b0))).map Grid.toRows)
private def box19941_18_gram38_run0 : Option (Grid 12) := box19941_18_gram38_run0Rows.map Grid.ofRows
private theorem box19941_18_gram38_run0_eq : (box19941_18_gram37_left.bind (run row19941Orientation.signs 1 0x43b0)) = box19941_18_gram38_run0 := by decide +kernel

private theorem box19941_18_gram38_run : box19941_18_gram37_left.bind (run row19941Orientation.signs 1 0x43b0) = box19941_18_gram38_run0 :=
  box19941_18_gram38_run0_eq

private def box19941_18_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram38_run0 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram38_left : Option (Grid 12) := box19941_18_gram38_leftRows.map Grid.ofRows
private theorem box19941_18_gram38_left_eq : splitChild? row19941Orientation.signs box19941_18_gram38_run0 0 0 1 11 (34816164198942) false = box19941_18_gram38_left := by decide +kernel

private def box19941_18_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram38_run0 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram38_right : Option (Grid 12) := box19941_18_gram38_rightRows.map Grid.ofRows
private theorem box19941_18_gram38_right_eq : splitChild? row19941Orientation.signs box19941_18_gram38_run0 0 0 1 11 (34816164198942) true = box19941_18_gram38_right := by decide +kernel

private def box19941_18_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram38_left.bind (run row19941Orientation.signs 32 0x906292769785609487b395439243904390629532603272b142b1b7a164b0213075ba93b871b39083b94395439243b240324093b8b9436052a5b185b1b7a1b67165718031a1b450b4938484b381b3425354b143b142b140b1b731b031))).map Grid.toRows)
private def box19941_18_gram39_run0 : Option (Grid 12) := box19941_18_gram39_run0Rows.map Grid.ofRows
private theorem box19941_18_gram39_run0_eq : (box19941_18_gram38_left.bind (run row19941Orientation.signs 32 0x906292769785609487b395439243904390629532603272b142b1b7a164b0213075ba93b871b39083b94395439243b240324093b8b9436052a5b185b1b7a1b67165718031a1b450b4938484b381b3425354b143b142b140b1b731b031)) = box19941_18_gram39_run0 := by decide +kernel

private def box19941_18_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram39_run0.bind (run row19941Orientation.signs 14 0x906292769785609487b395439243904390629532603272b142b1b7a1))).map Grid.toRows)
private def box19941_18_gram39_run32 : Option (Grid 12) := box19941_18_gram39_run32Rows.map Grid.ofRows
private theorem box19941_18_gram39_run32_eq : (box19941_18_gram39_run0.bind (run row19941Orientation.signs 14 0x906292769785609487b395439243904390629532603272b142b1b7a1)) = box19941_18_gram39_run32 := by decide +kernel

private theorem box19941_18_gram39_run : box19941_18_gram38_left.bind (run row19941Orientation.signs 46 0x906292769785609487b395439243904390629532603272b142b1b7a164b0213075ba93b871b39083b94395439243b240324093b8b9436052a5b185b1b7a1b67165718031a1b450b4938484b381b3425354b143b142b140b1b731b031) = box19941_18_gram39_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x906292769785609487b395439243904390629532603272b142b1b7a164b0213075ba93b871b39083b94395439243b240324093b8b9436052a5b185b1b7a1b67165718031a1b450b4938484b381b3425354b143b142b140b1b731b031 box19941_18_gram39_run0_eq (box19941_18_gram39_run32_eq)

def box19941_18_gram39 : Tree 12 := .close 46 0x906292769785609487b395439243904390629532603272b142b1b7a164b0213075ba93b871b39083b94395439243b240324093b8b9436052a5b185b1b7a1b67165718031a1b450b4938484b381b3425354b143b142b140b1b731b031
private theorem box19941_18_gram39_checked : box19941_18_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram38_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram39_run (by decide +kernel)

private def box19941_18_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram38_right.bind (run row19941Orientation.signs 32 0xb69191b061b0b980b680b940b64060b48694918490626052653260b1b6716351904184b064b061b061b4918484b39243b6526052653250b1b6714351803184b064b061b0b240652071ba42b5a1b450b481b3425354b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_18_gram40_run0 : Option (Grid 12) := box19941_18_gram40_run0Rows.map Grid.ofRows
private theorem box19941_18_gram40_run0_eq : (box19941_18_gram38_right.bind (run row19941Orientation.signs 32 0xb69191b061b0b980b680b940b64060b48694918490626052653260b1b6716351904184b064b061b061b4918484b39243b6526052653250b1b6714351803184b064b061b0b240652071ba42b5a1b450b481b3425354b143b140b1b671b051b731b031)) = box19941_18_gram40_run0 := by decide +kernel

private def box19941_18_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram40_run0.bind (run row19941Orientation.signs 17 0xb69191b061b0b980b680b940b64060b48694918490626052653260b1b67163519041))).map Grid.toRows)
private def box19941_18_gram40_run32 : Option (Grid 12) := box19941_18_gram40_run32Rows.map Grid.ofRows
private theorem box19941_18_gram40_run32_eq : (box19941_18_gram40_run0.bind (run row19941Orientation.signs 17 0xb69191b061b0b980b680b940b64060b48694918490626052653260b1b67163519041)) = box19941_18_gram40_run32 := by decide +kernel

private theorem box19941_18_gram40_run : box19941_18_gram38_right.bind (run row19941Orientation.signs 49 0xb69191b061b0b980b680b940b64060b48694918490626052653260b1b6716351904184b064b061b061b4918484b39243b6526052653250b1b6714351803184b064b061b0b240652071ba42b5a1b450b481b3425354b143b140b1b671b051b731b031) = box19941_18_gram40_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb69191b061b0b980b680b940b64060b48694918490626052653260b1b6716351904184b064b061b061b4918484b39243b6526052653250b1b6714351803184b064b061b0b240652071ba42b5a1b450b481b3425354b143b140b1b671b051b731b031 box19941_18_gram40_run0_eq (box19941_18_gram40_run32_eq)

def box19941_18_gram40 : Tree 12 := .close 49 0xb69191b061b0b980b680b940b64060b48694918490626052653260b1b6716351904184b064b061b061b4918484b39243b6526052653250b1b6714351803184b064b061b0b240652071ba42b5a1b450b481b3425354b143b140b1b671b051b731b031
private theorem box19941_18_gram40_checked : box19941_18_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram38_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram40_run (by decide +kernel)

def box19941_18_gram38 : Tree 12 := .split 1 0x43b0 1 11 (34816164198942) box19941_18_gram39 box19941_18_gram40
private theorem box19941_18_gram38_checked : box19941_18_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram38_run box19941_18_gram38_left_eq box19941_18_gram38_right_eq box19941_18_gram39_checked box19941_18_gram40_checked

private def box19941_18_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram37_right.bind (run row19941Orientation.signs 32 0x637561536152653263756532637565326375653280316375653263758173b0736532637587b371b3653263756532632075ba6052b7a1657150b471b3b07370b1b7a174baa5b4a1b454b143b0))).map Grid.toRows)
private def box19941_18_gram41_run0 : Option (Grid 12) := box19941_18_gram41_run0Rows.map Grid.ofRows
private theorem box19941_18_gram41_run0_eq : (box19941_18_gram37_right.bind (run row19941Orientation.signs 32 0x637561536152653263756532637565326375653280316375653263758173b0736532637587b371b3653263756532632075ba6052b7a1657150b471b3b07370b1b7a174baa5b4a1b454b143b0)) = box19941_18_gram41_run0 := by decide +kernel

private def box19941_18_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram41_run0.bind (run row19941Orientation.signs 6 0x637561536152653263756532))).map Grid.toRows)
private def box19941_18_gram41_run32 : Option (Grid 12) := box19941_18_gram41_run32Rows.map Grid.ofRows
private theorem box19941_18_gram41_run32_eq : (box19941_18_gram41_run0.bind (run row19941Orientation.signs 6 0x637561536152653263756532)) = box19941_18_gram41_run32 := by decide +kernel

private theorem box19941_18_gram41_run : box19941_18_gram37_right.bind (run row19941Orientation.signs 38 0x637561536152653263756532637565326375653280316375653263758173b0736532637587b371b3653263756532632075ba6052b7a1657150b471b3b07370b1b7a174baa5b4a1b454b143b0) = box19941_18_gram41_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x637561536152653263756532637565326375653280316375653263758173b0736532637587b371b3653263756532632075ba6052b7a1657150b471b3b07370b1b7a174baa5b4a1b454b143b0 box19941_18_gram41_run0_eq (box19941_18_gram41_run32_eq)

private def box19941_18_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram41_run32 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram41_left : Option (Grid 12) := box19941_18_gram41_leftRows.map Grid.ofRows
private theorem box19941_18_gram41_left_eq : splitChild? row19941Orientation.signs box19941_18_gram41_run32 0 0 1 11 (34816164198942) false = box19941_18_gram41_left := by decide +kernel

private def box19941_18_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram41_run32 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram41_right : Option (Grid 12) := box19941_18_gram41_rightRows.map Grid.ofRows
private theorem box19941_18_gram41_right_eq : splitChild? row19941Orientation.signs box19941_18_gram41_run32 0 0 1 11 (34816164198942) true = box19941_18_gram41_right := by decide +kernel

private def box19941_18_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram41_left.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b36052653264b1b7a1b671854184b0324075ba649886756375a1b450b4b7a4869487b384b381b371b3b073425361536152653285b174b164b154b143b142b160b140b1b671b731b031b210))).map Grid.toRows)
private def box19941_18_gram42_run0 : Option (Grid 12) := box19941_18_gram42_run0Rows.map Grid.ofRows
private theorem box19941_18_gram42_run0_eq : (box19941_18_gram41_left.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b36052653264b1b7a1b671854184b0324075ba649886756375a1b450b4b7a4869487b384b381b371b3b073425361536152653285b174b164b154b143b142b160b140b1b671b731b031b210)) = box19941_18_gram42_run0 := by decide +kernel

private def box19941_18_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram42_run0.bind (run row19941Orientation.signs 13 0x436063406498849686756375869487b36052653264b1b7a1b671))).map Grid.toRows)
private def box19941_18_gram42_run32 : Option (Grid 12) := box19941_18_gram42_run32Rows.map Grid.ofRows
private theorem box19941_18_gram42_run32_eq : (box19941_18_gram42_run0.bind (run row19941Orientation.signs 13 0x436063406498849686756375869487b36052653264b1b7a1b671)) = box19941_18_gram42_run32 := by decide +kernel

private theorem box19941_18_gram42_run : box19941_18_gram41_left.bind (run row19941Orientation.signs 45 0x436063406498849686756375869487b36052653264b1b7a1b671854184b0324075ba649886756375a1b450b4b7a4869487b384b381b371b3b073425361536152653285b174b164b154b143b142b160b140b1b671b731b031b210) = box19941_18_gram42_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x436063406498849686756375869487b36052653264b1b7a1b671854184b0324075ba649886756375a1b450b4b7a4869487b384b381b371b3b073425361536152653285b174b164b154b143b142b160b140b1b671b731b031b210 box19941_18_gram42_run0_eq (box19941_18_gram42_run32_eq)

def box19941_18_gram42 : Tree 12 := .close 45 0x436063406498849686756375869487b36052653264b1b7a1b671854184b0324075ba649886756375a1b450b4b7a4869487b384b381b371b3b073425361536152653285b174b164b154b143b142b160b140b1b671b731b031b210
private theorem box19941_18_gram42_checked : box19941_18_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram42_run (by decide +kernel)

private def box19941_18_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram41_right.bind (run row19941Orientation.signs 14 0x649884968675647575b4869487b384b3645385b174b154b143b1b7a1))).map Grid.toRows)
private def box19941_18_gram43_run0 : Option (Grid 12) := box19941_18_gram43_run0Rows.map Grid.ofRows
private theorem box19941_18_gram43_run0_eq : (box19941_18_gram41_right.bind (run row19941Orientation.signs 14 0x649884968675647575b4869487b384b3645385b174b154b143b1b7a1)) = box19941_18_gram43_run0 := by decide +kernel

private theorem box19941_18_gram43_run : box19941_18_gram41_right.bind (run row19941Orientation.signs 14 0x649884968675647575b4869487b384b3645385b174b154b143b1b7a1) = box19941_18_gram43_run0 :=
  box19941_18_gram43_run0_eq

def box19941_18_gram43 : Tree 12 := .close 14 0x649884968675647575b4869487b384b3645385b174b154b143b1b7a1
private theorem box19941_18_gram43_checked : box19941_18_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram43_run (by decide +kernel)

def box19941_18_gram41 : Tree 12 := .split 38 0x637561536152653263756532637565326375653280316375653263758173b0736532637587b371b3653263756532632075ba6052b7a1657150b471b3b07370b1b7a174baa5b4a1b454b143b0 1 11 (34816164198942) box19941_18_gram42 box19941_18_gram43
private theorem box19941_18_gram41_checked : box19941_18_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram41_run box19941_18_gram41_left_eq box19941_18_gram41_right_eq box19941_18_gram42_checked box19941_18_gram43_checked

def box19941_18_gram37 : Tree 12 := .split 6 0x81b093b881b340b1b731b031 4 11 (57813678873000) box19941_18_gram38 box19941_18_gram41
private theorem box19941_18_gram37_checked : box19941_18_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram36_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram37_run box19941_18_gram37_left_eq box19941_18_gram37_right_eq box19941_18_gram38_checked box19941_18_gram41_checked

private def box19941_18_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram36_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031))).map Grid.toRows)
private def box19941_18_gram44_run0 : Option (Grid 12) := box19941_18_gram44_run0Rows.map Grid.ofRows
private theorem box19941_18_gram44_run0_eq : (box19941_18_gram36_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031)) = box19941_18_gram44_run0 := by decide +kernel

private theorem box19941_18_gram44_run : box19941_18_gram36_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031) = box19941_18_gram44_run0 :=
  box19941_18_gram44_run0_eq

private def box19941_18_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram44_run0 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram44_left : Option (Grid 12) := box19941_18_gram44_leftRows.map Grid.ofRows
private theorem box19941_18_gram44_left_eq : splitChild? row19941Orientation.signs box19941_18_gram44_run0 0 0 4 11 (57813678873000) false = box19941_18_gram44_left := by decide +kernel

private def box19941_18_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram44_run0 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram44_right : Option (Grid 12) := box19941_18_gram44_rightRows.map Grid.ofRows
private theorem box19941_18_gram44_right_eq : splitChild? row19941Orientation.signs box19941_18_gram44_run0 0 0 4 11 (57813678873000) true = box19941_18_gram44_right := by decide +kernel

private def box19941_18_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram44_left.bind (run row19941Orientation.signs 1 0x6571))).map Grid.toRows)
private def box19941_18_gram45_run0 : Option (Grid 12) := box19941_18_gram45_run0Rows.map Grid.ofRows
private theorem box19941_18_gram45_run0_eq : (box19941_18_gram44_left.bind (run row19941Orientation.signs 1 0x6571)) = box19941_18_gram45_run0 := by decide +kernel

private theorem box19941_18_gram45_run : box19941_18_gram44_left.bind (run row19941Orientation.signs 1 0x6571) = box19941_18_gram45_run0 :=
  box19941_18_gram45_run0_eq

private def box19941_18_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram45_run0 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram45_left : Option (Grid 12) := box19941_18_gram45_leftRows.map Grid.ofRows
private theorem box19941_18_gram45_left_eq : splitChild? row19941Orientation.signs box19941_18_gram45_run0 0 0 1 11 (34816164198942) false = box19941_18_gram45_left := by decide +kernel

private def box19941_18_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram45_run0 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram45_right : Option (Grid 12) := box19941_18_gram45_rightRows.map Grid.ofRows
private theorem box19941_18_gram45_right_eq : splitChild? row19941Orientation.signs box19941_18_gram45_run0 0 0 1 11 (34816164198942) true = box19941_18_gram45_right := by decide +kernel

private def box19941_18_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram45_left.bind (run row19941Orientation.signs 32 0x90439062605293b850b46094b94392439043906240b1903164306320321093b8b9439243b0526052653242b121b06320b21050b49384918484b381b3605254b143b150b140b1b031))).map Grid.toRows)
private def box19941_18_gram46_run0 : Option (Grid 12) := box19941_18_gram46_run0Rows.map Grid.ofRows
private theorem box19941_18_gram46_run0_eq : (box19941_18_gram45_left.bind (run row19941Orientation.signs 32 0x90439062605293b850b46094b94392439043906240b1903164306320321093b8b9439243b0526052653242b121b06320b21050b49384918484b381b3605254b143b150b140b1b031)) = box19941_18_gram46_run0 := by decide +kernel

private def box19941_18_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram46_run0.bind (run row19941Orientation.signs 4 0x90439062605293b8))).map Grid.toRows)
private def box19941_18_gram46_run32 : Option (Grid 12) := box19941_18_gram46_run32Rows.map Grid.ofRows
private theorem box19941_18_gram46_run32_eq : (box19941_18_gram46_run0.bind (run row19941Orientation.signs 4 0x90439062605293b8)) = box19941_18_gram46_run32 := by decide +kernel

private theorem box19941_18_gram46_run : box19941_18_gram45_left.bind (run row19941Orientation.signs 36 0x90439062605293b850b46094b94392439043906240b1903164306320321093b8b9439243b0526052653242b121b06320b21050b49384918484b381b3605254b143b150b140b1b031) = box19941_18_gram46_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x90439062605293b850b46094b94392439043906240b1903164306320321093b8b9439243b0526052653242b121b06320b21050b49384918484b381b3605254b143b150b140b1b031 box19941_18_gram46_run0_eq (box19941_18_gram46_run32_eq)

def box19941_18_gram46 : Tree 12 := .close 36 0x90439062605293b850b46094b94392439043906240b1903164306320321093b8b9439243b0526052653242b121b06320b21050b49384918484b381b3605254b143b150b140b1b031
private theorem box19941_18_gram46_checked : box19941_18_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram45_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram46_run (by decide +kernel)

private def box19941_18_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram45_right.bind (run row19941Orientation.signs 5 0xb451543143b554b143b1))).map Grid.toRows)
private def box19941_18_gram47_run0 : Option (Grid 12) := box19941_18_gram47_run0Rows.map Grid.ofRows
private theorem box19941_18_gram47_run0_eq : (box19941_18_gram45_right.bind (run row19941Orientation.signs 5 0xb451543143b554b143b1)) = box19941_18_gram47_run0 := by decide +kernel

private theorem box19941_18_gram47_run : box19941_18_gram45_right.bind (run row19941Orientation.signs 5 0xb451543143b554b143b1) = box19941_18_gram47_run0 :=
  box19941_18_gram47_run0_eq

def box19941_18_gram47 : Tree 12 := .close 5 0xb451543143b554b143b1
private theorem box19941_18_gram47_checked : box19941_18_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram45_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram47_run (by decide +kernel)

def box19941_18_gram45 : Tree 12 := .split 1 0x6571 1 11 (34816164198942) box19941_18_gram46 box19941_18_gram47
private theorem box19941_18_gram45_checked : box19941_18_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram44_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram45_run box19941_18_gram45_left_eq box19941_18_gram45_right_eq box19941_18_gram46_checked box19941_18_gram47_checked

private def box19941_18_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram44_right.bind (run row19941Orientation.signs 3 0xb7a16571a1b4))).map Grid.toRows)
private def box19941_18_gram48_run0 : Option (Grid 12) := box19941_18_gram48_run0Rows.map Grid.ofRows
private theorem box19941_18_gram48_run0_eq : (box19941_18_gram44_right.bind (run row19941Orientation.signs 3 0xb7a16571a1b4)) = box19941_18_gram48_run0 := by decide +kernel

private theorem box19941_18_gram48_run : box19941_18_gram44_right.bind (run row19941Orientation.signs 3 0xb7a16571a1b4) = box19941_18_gram48_run0 :=
  box19941_18_gram48_run0_eq

private def box19941_18_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram48_run0 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram48_left : Option (Grid 12) := box19941_18_gram48_leftRows.map Grid.ofRows
private theorem box19941_18_gram48_left_eq : splitChild? row19941Orientation.signs box19941_18_gram48_run0 0 0 1 11 (34816164198942) false = box19941_18_gram48_left := by decide +kernel

private def box19941_18_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram48_run0 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram48_right : Option (Grid 12) := box19941_18_gram48_rightRows.map Grid.ofRows
private theorem box19941_18_gram48_right_eq : splitChild? row19941Orientation.signs box19941_18_gram48_run0 0 0 1 11 (34816164198942) true = box19941_18_gram48_right := by decide +kernel

private def box19941_18_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram48_left.bind (run row19941Orientation.signs 32 0x3094409390626032324093b842969276978587b39083b9439543924372b142b140b1b7a121b064306320b210321075ba93b871b32153b943b052605265326032a5b1b7a195418541504121b032406320b210a1b450b4938484b381b371b342539143605254b143b150b140b1b731b031))).map Grid.toRows)
private def box19941_18_gram49_run0 : Option (Grid 12) := box19941_18_gram49_run0Rows.map Grid.ofRows
private theorem box19941_18_gram49_run0_eq : (box19941_18_gram48_left.bind (run row19941Orientation.signs 32 0x3094409390626032324093b842969276978587b39083b9439543924372b142b140b1b7a121b064306320b210321075ba93b871b32153b943b052605265326032a5b1b7a195418541504121b032406320b210a1b450b4938484b381b371b342539143605254b143b150b140b1b731b031)) = box19941_18_gram49_run0 := by decide +kernel

private def box19941_18_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram49_run0.bind (run row19941Orientation.signs 24 0x3094409390626032324093b842969276978587b39083b9439543924372b142b140b1b7a121b064306320b210321075ba))).map Grid.toRows)
private def box19941_18_gram49_run32 : Option (Grid 12) := box19941_18_gram49_run32Rows.map Grid.ofRows
private theorem box19941_18_gram49_run32_eq : (box19941_18_gram49_run0.bind (run row19941Orientation.signs 24 0x3094409390626032324093b842969276978587b39083b9439543924372b142b140b1b7a121b064306320b210321075ba)) = box19941_18_gram49_run32 := by decide +kernel

private theorem box19941_18_gram49_run : box19941_18_gram48_left.bind (run row19941Orientation.signs 56 0x3094409390626032324093b842969276978587b39083b9439543924372b142b140b1b7a121b064306320b210321075ba93b871b32153b943b052605265326032a5b1b7a195418541504121b032406320b210a1b450b4938484b381b371b342539143605254b143b150b140b1b731b031) = box19941_18_gram49_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x3094409390626032324093b842969276978587b39083b9439543924372b142b140b1b7a121b064306320b210321075ba93b871b32153b943b052605265326032a5b1b7a195418541504121b032406320b210a1b450b4938484b381b371b342539143605254b143b150b140b1b731b031 box19941_18_gram49_run0_eq (box19941_18_gram49_run32_eq)

def box19941_18_gram49 : Tree 12 := .close 56 0x3094409390626032324093b842969276978587b39083b9439543924372b142b140b1b7a121b064306320b210321075ba93b871b32153b943b052605265326032a5b1b7a195418541504121b032406320b210a1b450b4938484b381b371b342539143605254b143b150b140b1b731b031
private theorem box19941_18_gram49_checked : box19941_18_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram49_run (by decide +kernel)

private def box19941_18_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram48_right.bind (run row19941Orientation.signs 5 0xb541543143b554b143b1))).map Grid.toRows)
private def box19941_18_gram50_run0 : Option (Grid 12) := box19941_18_gram50_run0Rows.map Grid.ofRows
private theorem box19941_18_gram50_run0_eq : (box19941_18_gram48_right.bind (run row19941Orientation.signs 5 0xb541543143b554b143b1)) = box19941_18_gram50_run0 := by decide +kernel

private theorem box19941_18_gram50_run : box19941_18_gram48_right.bind (run row19941Orientation.signs 5 0xb541543143b554b143b1) = box19941_18_gram50_run0 :=
  box19941_18_gram50_run0_eq

def box19941_18_gram50 : Tree 12 := .close 5 0xb541543143b554b143b1
private theorem box19941_18_gram50_checked : box19941_18_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram50_run (by decide +kernel)

def box19941_18_gram48 : Tree 12 := .split 3 0xb7a16571a1b4 1 11 (34816164198942) box19941_18_gram49 box19941_18_gram50
private theorem box19941_18_gram48_checked : box19941_18_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram44_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram48_run box19941_18_gram48_left_eq box19941_18_gram48_right_eq box19941_18_gram49_checked box19941_18_gram50_checked

def box19941_18_gram44 : Tree 12 := .split 4 0x81b043baa3b1b031 4 11 (57813678873000) box19941_18_gram45 box19941_18_gram48
private theorem box19941_18_gram44_checked : box19941_18_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram36_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram44_run box19941_18_gram44_left_eq box19941_18_gram44_right_eq box19941_18_gram45_checked box19941_18_gram48_checked

def box19941_18_gram36 : Tree 12 := .split 1 0xa1b4 3 11 (-126806222895173) box19941_18_gram37 box19941_18_gram44
private theorem box19941_18_gram36_checked : box19941_18_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram28_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram36_run box19941_18_gram36_left_eq box19941_18_gram36_right_eq box19941_18_gram37_checked box19941_18_gram44_checked

def box19941_18_gram28 : Tree 12 := .split 2 0x817387b3 4 11 (46314921535971) box19941_18_gram29 box19941_18_gram36
theorem box19941_18_gram28_checked : box19941_18_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram28_run box19941_18_gram28_left_eq box19941_18_gram28_right_eq box19941_18_gram29_checked box19941_18_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
