module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram36_run : box19941_20_gram12_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram12_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram12_right

private def box19941_20_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram12_right 0 0 4 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram36_left : Option (Grid 12) := box19941_20_gram36_leftRows.map Grid.ofRows
private theorem box19941_20_gram36_left_eq : splitChild? row19941Orientation.signs box19941_20_gram12_right 0 0 4 11 (47313374026382) false = box19941_20_gram36_left := by decide +kernel

private def box19941_20_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram12_right 0 0 4 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram36_right : Option (Grid 12) := box19941_20_gram36_rightRows.map Grid.ofRows
private theorem box19941_20_gram36_right_eq : splitChild? row19941Orientation.signs box19941_20_gram12_right 0 0 4 11 (47313374026382) true = box19941_20_gram36_right := by decide +kernel

private def box19941_20_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram36_left.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_20_gram37_run0 : Option (Grid 12) := box19941_20_gram37_run0Rows.map Grid.ofRows
private theorem box19941_20_gram37_run0_eq : (box19941_20_gram36_left.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_20_gram37_run0 := by decide +kernel

private theorem box19941_20_gram37_run : box19941_20_gram36_left.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_20_gram37_run0 :=
  box19941_20_gram37_run0_eq

private def box19941_20_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram37_run0 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram37_left : Option (Grid 12) := box19941_20_gram37_leftRows.map Grid.ofRows
private theorem box19941_20_gram37_left_eq : splitChild? row19941Orientation.signs box19941_20_gram37_run0 0 0 1 11 (35859546445316) false = box19941_20_gram37_left := by decide +kernel

private def box19941_20_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram37_run0 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram37_right : Option (Grid 12) := box19941_20_gram37_rightRows.map Grid.ofRows
private theorem box19941_20_gram37_right_eq : splitChild? row19941Orientation.signs box19941_20_gram37_run0 0 0 1 11 (35859546445316) true = box19941_20_gram37_right := by decide +kernel

private def box19941_20_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram37_left.bind (run row19941Orientation.signs 8 0x81b0b65254b142b140b1b251b731b031))).map Grid.toRows)
private def box19941_20_gram38_run0 : Option (Grid 12) := box19941_20_gram38_run0Rows.map Grid.ofRows
private theorem box19941_20_gram38_run0_eq : (box19941_20_gram37_left.bind (run row19941Orientation.signs 8 0x81b0b65254b142b140b1b251b731b031)) = box19941_20_gram38_run0 := by decide +kernel

private theorem box19941_20_gram38_run : box19941_20_gram37_left.bind (run row19941Orientation.signs 8 0x81b0b65254b142b140b1b251b731b031) = box19941_20_gram38_run0 :=
  box19941_20_gram38_run0_eq

private def box19941_20_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram38_run0 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram38_left : Option (Grid 12) := box19941_20_gram38_leftRows.map Grid.ofRows
private theorem box19941_20_gram38_left_eq : splitChild? row19941Orientation.signs box19941_20_gram38_run0 0 0 3 11 (-127490167093845) false = box19941_20_gram38_left := by decide +kernel

private def box19941_20_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram38_run0 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram38_right : Option (Grid 12) := box19941_20_gram38_rightRows.map Grid.ofRows
private theorem box19941_20_gram38_right_eq : splitChild? row19941Orientation.signs box19941_20_gram38_run0 0 0 3 11 (-127490167093845) true = box19941_20_gram38_right := by decide +kernel

private def box19941_20_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram38_left.bind (run row19941Orientation.signs 29 0x80944093906260949253954390439062953264b093b89083b9439543924393b8b94393b8b943803193b884b381b3425343b140b1b671b731b031))).map Grid.toRows)
private def box19941_20_gram39_run0 : Option (Grid 12) := box19941_20_gram39_run0Rows.map Grid.ofRows
private theorem box19941_20_gram39_run0_eq : (box19941_20_gram38_left.bind (run row19941Orientation.signs 29 0x80944093906260949253954390439062953264b093b89083b9439543924393b8b94393b8b943803193b884b381b3425343b140b1b671b731b031)) = box19941_20_gram39_run0 := by decide +kernel

private theorem box19941_20_gram39_run : box19941_20_gram38_left.bind (run row19941Orientation.signs 29 0x80944093906260949253954390439062953264b093b89083b9439543924393b8b94393b8b943803193b884b381b3425343b140b1b671b731b031) = box19941_20_gram39_run0 :=
  box19941_20_gram39_run0_eq

def box19941_20_gram39 : Tree 12 := .close 29 0x80944093906260949253954390439062953264b093b89083b9439543924393b8b94393b8b943803193b884b381b3425343b140b1b671b731b031
private theorem box19941_20_gram39_checked : box19941_20_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram38_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram39_run (by decide +kernel)

private def box19941_20_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram38_right.bind (run row19941Orientation.signs 32 0x9062609492439043906293b86094908442939083b94392439062603264b0321093b8b943924342b1b67121b0612093b84253b943605250b4938484b343b1b031))).map Grid.toRows)
private def box19941_20_gram40_run0 : Option (Grid 12) := box19941_20_gram40_run0Rows.map Grid.ofRows
private theorem box19941_20_gram40_run0_eq : (box19941_20_gram38_right.bind (run row19941Orientation.signs 32 0x9062609492439043906293b86094908442939083b94392439062603264b0321093b8b943924342b1b67121b0612093b84253b943605250b4938484b343b1b031)) = box19941_20_gram40_run0 := by decide +kernel

private theorem box19941_20_gram40_run : box19941_20_gram38_right.bind (run row19941Orientation.signs 32 0x9062609492439043906293b86094908442939083b94392439062603264b0321093b8b943924342b1b67121b0612093b84253b943605250b4938484b343b1b031) = box19941_20_gram40_run0 :=
  box19941_20_gram40_run0_eq

def box19941_20_gram40 : Tree 12 := .close 32 0x9062609492439043906293b86094908442939083b94392439062603264b0321093b8b943924342b1b67121b0612093b84253b943605250b4938484b343b1b031
private theorem box19941_20_gram40_checked : box19941_20_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram38_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram40_run (by decide +kernel)

def box19941_20_gram38 : Tree 12 := .split 8 0x81b0b65254b142b140b1b251b731b031 3 11 (-127490167093845) box19941_20_gram39 box19941_20_gram40
private theorem box19941_20_gram38_checked : box19941_20_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram38_run box19941_20_gram38_left_eq box19941_20_gram38_right_eq box19941_20_gram39_checked box19941_20_gram40_checked

private def box19941_20_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram37_right.bind (run row19941Orientation.signs 28 0x6032b6716052653261b063203210215360526532b671534143b150b184b061b06520431050b440b14351b031b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_20_gram41_run0 : Option (Grid 12) := box19941_20_gram41_run0Rows.map Grid.ofRows
private theorem box19941_20_gram41_run0_eq : (box19941_20_gram37_right.bind (run row19941Orientation.signs 28 0x6032b6716052653261b063203210215360526532b671534143b150b184b061b06520431050b440b14351b031b65254b1b671b251b051b731)) = box19941_20_gram41_run0 := by decide +kernel

private theorem box19941_20_gram41_run : box19941_20_gram37_right.bind (run row19941Orientation.signs 28 0x6032b6716052653261b063203210215360526532b671534143b150b184b061b06520431050b440b14351b031b65254b1b671b251b051b731) = box19941_20_gram41_run0 :=
  box19941_20_gram41_run0_eq

private def box19941_20_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram41_run0 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram41_left : Option (Grid 12) := box19941_20_gram41_leftRows.map Grid.ofRows
private theorem box19941_20_gram41_left_eq : splitChild? row19941Orientation.signs box19941_20_gram41_run0 0 0 3 11 (-127490167093845) false = box19941_20_gram41_left := by decide +kernel

private def box19941_20_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram41_run0 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram41_right : Option (Grid 12) := box19941_20_gram41_rightRows.map Grid.ofRows
private theorem box19941_20_gram41_right_eq : splitChild? row19941Orientation.signs box19941_20_gram41_run0 0 0 3 11 (-127490167093845) true = box19941_20_gram41_right := by decide +kernel

private def box19941_20_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram41_left.bind (run row19941Orientation.signs 27 0xb68363b161b0b680b6408694b65260526532b6716351b25164b061b02130321060b484b3215360526532b6716351b73164b061b02130))).map Grid.toRows)
private def box19941_20_gram42_run0 : Option (Grid 12) := box19941_20_gram42_run0Rows.map Grid.ofRows
private theorem box19941_20_gram42_run0_eq : (box19941_20_gram41_left.bind (run row19941Orientation.signs 27 0xb68363b161b0b680b6408694b65260526532b6716351b25164b061b02130321060b484b3215360526532b6716351b73164b061b02130)) = box19941_20_gram42_run0 := by decide +kernel

private theorem box19941_20_gram42_run : box19941_20_gram41_left.bind (run row19941Orientation.signs 27 0xb68363b161b0b680b6408694b65260526532b6716351b25164b061b02130321060b484b3215360526532b6716351b73164b061b02130) = box19941_20_gram42_run0 :=
  box19941_20_gram42_run0_eq

def box19941_20_gram42 : Tree 12 := .close 27 0xb68363b161b0b680b6408694b65260526532b6716351b25164b061b02130321060b484b3215360526532b6716351b73164b061b02130
private theorem box19941_20_gram42_checked : box19941_20_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram42_run (by decide +kernel)

private def box19941_20_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram41_right.bind (run row19941Orientation.signs 14 0x86b0b680b640869484b380b36052653243b150b16351b03164b061b0))).map Grid.toRows)
private def box19941_20_gram43_run0 : Option (Grid 12) := box19941_20_gram43_run0Rows.map Grid.ofRows
private theorem box19941_20_gram43_run0_eq : (box19941_20_gram41_right.bind (run row19941Orientation.signs 14 0x86b0b680b640869484b380b36052653243b150b16351b03164b061b0)) = box19941_20_gram43_run0 := by decide +kernel

private theorem box19941_20_gram43_run : box19941_20_gram41_right.bind (run row19941Orientation.signs 14 0x86b0b680b640869484b380b36052653243b150b16351b03164b061b0) = box19941_20_gram43_run0 :=
  box19941_20_gram43_run0_eq

def box19941_20_gram43 : Tree 12 := .close 14 0x86b0b680b640869484b380b36052653243b150b16351b03164b061b0
private theorem box19941_20_gram43_checked : box19941_20_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram43_run (by decide +kernel)

def box19941_20_gram41 : Tree 12 := .split 28 0x6032b6716052653261b063203210215360526532b671534143b150b184b061b06520431050b440b14351b031b65254b1b671b251b051b731 3 11 (-127490167093845) box19941_20_gram42 box19941_20_gram43
private theorem box19941_20_gram41_checked : box19941_20_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram41_run box19941_20_gram41_left_eq box19941_20_gram41_right_eq box19941_20_gram42_checked box19941_20_gram43_checked

def box19941_20_gram37 : Tree 12 := .split 2 0x437174b1 1 11 (35859546445316) box19941_20_gram38 box19941_20_gram41
private theorem box19941_20_gram37_checked : box19941_20_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram36_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram37_run box19941_20_gram37_left_eq box19941_20_gram37_right_eq box19941_20_gram38_checked box19941_20_gram41_checked

private theorem box19941_20_gram44_run : box19941_20_gram36_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram36_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram36_right

private def box19941_20_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram36_right 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram44_left : Option (Grid 12) := box19941_20_gram44_leftRows.map Grid.ofRows
private theorem box19941_20_gram44_left_eq : splitChild? row19941Orientation.signs box19941_20_gram36_right 0 0 1 11 (35859546445316) false = box19941_20_gram44_left := by decide +kernel

private def box19941_20_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram36_right 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram44_right : Option (Grid 12) := box19941_20_gram44_rightRows.map Grid.ofRows
private theorem box19941_20_gram44_right_eq : splitChild? row19941Orientation.signs box19941_20_gram36_right 0 0 1 11 (35859546445316) true = box19941_20_gram44_right := by decide +kernel

private def box19941_20_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram44_left.bind (run row19941Orientation.signs 8 0x43b081b0b65242b140b1b251b731b031))).map Grid.toRows)
private def box19941_20_gram45_run0 : Option (Grid 12) := box19941_20_gram45_run0Rows.map Grid.ofRows
private theorem box19941_20_gram45_run0_eq : (box19941_20_gram44_left.bind (run row19941Orientation.signs 8 0x43b081b0b65242b140b1b251b731b031)) = box19941_20_gram45_run0 := by decide +kernel

private theorem box19941_20_gram45_run : box19941_20_gram44_left.bind (run row19941Orientation.signs 8 0x43b081b0b65242b140b1b251b731b031) = box19941_20_gram45_run0 :=
  box19941_20_gram45_run0_eq

private def box19941_20_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram45_run0 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram45_left : Option (Grid 12) := box19941_20_gram45_leftRows.map Grid.ofRows
private theorem box19941_20_gram45_left_eq : splitChild? row19941Orientation.signs box19941_20_gram45_run0 0 0 3 11 (-127490167093845) false = box19941_20_gram45_left := by decide +kernel

private def box19941_20_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram45_run0 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram45_right : Option (Grid 12) := box19941_20_gram45_rightRows.map Grid.ofRows
private theorem box19941_20_gram45_right_eq : splitChild? row19941Orientation.signs box19941_20_gram45_run0 0 0 3 11 (-127490167093845) true = box19941_20_gram45_right := by decide +kernel

private def box19941_20_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram45_left.bind (run row19941Orientation.signs 6 0x803161b081b3b671b731b031))).map Grid.toRows)
private def box19941_20_gram46_run0 : Option (Grid 12) := box19941_20_gram46_run0Rows.map Grid.ofRows
private theorem box19941_20_gram46_run0_eq : (box19941_20_gram45_left.bind (run row19941Orientation.signs 6 0x803161b081b3b671b731b031)) = box19941_20_gram46_run0 := by decide +kernel

private theorem box19941_20_gram46_run : box19941_20_gram45_left.bind (run row19941Orientation.signs 6 0x803161b081b3b671b731b031) = box19941_20_gram46_run0 :=
  box19941_20_gram46_run0_eq

private def box19941_20_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram46_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram46_left : Option (Grid 12) := box19941_20_gram46_leftRows.map Grid.ofRows
private theorem box19941_20_gram46_left_eq : splitChild? row19941Orientation.signs box19941_20_gram46_run0 0 0 4 11 (58767201607448) false = box19941_20_gram46_left := by decide +kernel

private def box19941_20_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram46_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram46_right : Option (Grid 12) := box19941_20_gram46_rightRows.map Grid.ofRows
private theorem box19941_20_gram46_right_eq : splitChild? row19941Orientation.signs box19941_20_gram46_run0 0 0 4 11 (58767201607448) true = box19941_20_gram46_right := by decide +kernel

private def box19941_20_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram46_left.bind (run row19941Orientation.signs 29 0x80944093906293b86094b943924390439062603264b0324093b89083b943924393b8b94393b84253b943605250b4938484b354b143b142b140b1))).map Grid.toRows)
private def box19941_20_gram47_run0 : Option (Grid 12) := box19941_20_gram47_run0Rows.map Grid.ofRows
private theorem box19941_20_gram47_run0_eq : (box19941_20_gram46_left.bind (run row19941Orientation.signs 29 0x80944093906293b86094b943924390439062603264b0324093b89083b943924393b8b94393b84253b943605250b4938484b354b143b142b140b1)) = box19941_20_gram47_run0 := by decide +kernel

private theorem box19941_20_gram47_run : box19941_20_gram46_left.bind (run row19941Orientation.signs 29 0x80944093906293b86094b943924390439062603264b0324093b89083b943924393b8b94393b84253b943605250b4938484b354b143b142b140b1) = box19941_20_gram47_run0 :=
  box19941_20_gram47_run0_eq

def box19941_20_gram47 : Tree 12 := .close 29 0x80944093906293b86094b943924390439062603264b0324093b89083b943924393b8b94393b84253b943605250b4938484b354b143b142b140b1
private theorem box19941_20_gram47_checked : box19941_20_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram47_run (by decide +kernel)

private def box19941_20_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram46_right.bind (run row19941Orientation.signs 32 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b486944253215353626052653242b160b140b1b7a1b67184b064b061b032402130b21075ba6375617550b4b67487b371b3b07321536052653274b163b142b160b140b1b7a1b67164b061b032402130b21075ba617575b450b4b67471b3b0734253215360526032a5b174b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_20_gram48_run0 : Option (Grid 12) := box19941_20_gram48_run0Rows.map Grid.ofRows
private theorem box19941_20_gram48_run0_eq : (box19941_20_gram46_right.bind (run row19941Orientation.signs 32 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b486944253215353626052653242b160b140b1b7a1b67184b064b061b032402130b21075ba6375617550b4b67487b371b3b07321536052653274b163b142b160b140b1b7a1b67164b061b032402130b21075ba617575b450b4b67471b3b0734253215360526032a5b174b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1)) = box19941_20_gram48_run0 := by decide +kernel

private def box19941_20_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram48_run0.bind (run row19941Orientation.signs 32 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b486944253215353626052653242b160b140b1b7a1b67184b064b061b032402130b21075ba6375617550b4b67487b371b3b07321536052653274b163b142b160b140b1b7a1b67164b0))).map Grid.toRows)
private def box19941_20_gram48_run32 : Option (Grid 12) := box19941_20_gram48_run32Rows.map Grid.ofRows
private theorem box19941_20_gram48_run32_eq : (box19941_20_gram48_run0.bind (run row19941Orientation.signs 32 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b486944253215353626052653242b160b140b1b7a1b67184b064b061b032402130b21075ba6375617550b4b67487b371b3b07321536052653274b163b142b160b140b1b7a1b67164b0)) = box19941_20_gram48_run32 := by decide +kernel

private def box19941_20_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram48_run32.bind (run row19941Orientation.signs 32 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b48694425321535362))).map Grid.toRows)
private def box19941_20_gram48_run64 : Option (Grid 12) := box19941_20_gram48_run64Rows.map Grid.ofRows
private theorem box19941_20_gram48_run64_eq : (box19941_20_gram48_run32.bind (run row19941Orientation.signs 32 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b48694425321535362)) = box19941_20_gram48_run64 := by decide +kernel

private def box19941_20_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram48_run64.bind (run row19941Orientation.signs 2 0x64206498))).map Grid.toRows)
private def box19941_20_gram48_run96 : Option (Grid 12) := box19941_20_gram48_run96Rows.map Grid.ofRows
private theorem box19941_20_gram48_run96_eq : (box19941_20_gram48_run64.bind (run row19941Orientation.signs 2 0x64206498)) = box19941_20_gram48_run96 := by decide +kernel

private theorem box19941_20_gram48_run : box19941_20_gram46_right.bind (run row19941Orientation.signs 98 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b486944253215353626052653242b160b140b1b7a1b67184b064b061b032402130b21075ba6375617550b4b67487b371b3b07321536052653274b163b142b160b140b1b7a1b67164b061b032402130b21075ba617575b450b4b67471b3b0734253215360526032a5b174b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1) = box19941_20_gram48_run96 :=
  run_from_eq row19941Orientation.signs 32 66 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b486944253215353626052653242b160b140b1b7a1b67184b064b061b032402130b21075ba6375617550b4b67487b371b3b07321536052653274b163b142b160b140b1b7a1b67164b061b032402130b21075ba617575b450b4b67471b3b0734253215360526032a5b174b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1 box19941_20_gram48_run0_eq (run_from_eq row19941Orientation.signs 32 34 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b486944253215353626052653242b160b140b1b7a1b67184b064b061b032402130b21075ba6375617550b4b67487b371b3b07321536052653274b163b142b160b140b1b7a1b67164b0 box19941_20_gram48_run32_eq (run_from_eq row19941Orientation.signs 32 2 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b48694425321535362 box19941_20_gram48_run64_eq (box19941_20_gram48_run96_eq)))

def box19941_20_gram48 : Tree 12 := .close 98 0x6420649884964276867560b4869487b3b073725353626052653274b163b172b142b1b671753184b064b061b0b64032402130b21075ba6498867550b486944253215353626052653242b160b140b1b7a1b67184b064b061b032402130b21075ba6375617550b4b67487b371b3b07321536052653274b163b142b160b140b1b7a1b67164b061b032402130b21075ba617575b450b4b67471b3b0734253215360526032a5b174b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1
private theorem box19941_20_gram48_checked : box19941_20_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram46_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram48_run (by decide +kernel)

def box19941_20_gram46 : Tree 12 := .split 6 0x803161b081b3b671b731b031 4 11 (58767201607448) box19941_20_gram47 box19941_20_gram48
private theorem box19941_20_gram46_checked : box19941_20_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram45_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram46_run box19941_20_gram46_left_eq box19941_20_gram46_right_eq box19941_20_gram47_checked box19941_20_gram48_checked

private def box19941_20_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram45_right.bind (run row19941Orientation.signs 17 0xb67161b03210b67161b021b06320b652b671b21065718031612081b3605250b1b031))).map Grid.toRows)
private def box19941_20_gram49_run0 : Option (Grid 12) := box19941_20_gram49_run0Rows.map Grid.ofRows
private theorem box19941_20_gram49_run0_eq : (box19941_20_gram45_right.bind (run row19941Orientation.signs 17 0xb67161b03210b67161b021b06320b652b671b21065718031612081b3605250b1b031)) = box19941_20_gram49_run0 := by decide +kernel

private theorem box19941_20_gram49_run : box19941_20_gram45_right.bind (run row19941Orientation.signs 17 0xb67161b03210b67161b021b06320b652b671b21065718031612081b3605250b1b031) = box19941_20_gram49_run0 :=
  box19941_20_gram49_run0_eq

private def box19941_20_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram49_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram49_left : Option (Grid 12) := box19941_20_gram49_leftRows.map Grid.ofRows
private theorem box19941_20_gram49_left_eq : splitChild? row19941Orientation.signs box19941_20_gram49_run0 0 0 4 11 (58767201607448) false = box19941_20_gram49_left := by decide +kernel

private def box19941_20_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram49_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram49_right : Option (Grid 12) := box19941_20_gram49_rightRows.map Grid.ofRows
private theorem box19941_20_gram49_right_eq : splitChild? row19941Orientation.signs box19941_20_gram49_run0 0 0 4 11 (58767201607448) true = box19941_20_gram49_right := by decide +kernel

private def box19941_20_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram49_left.bind (run row19941Orientation.signs 32 0x813080944093906293b86094b9439243904390626032903164b0324093b84253b943924391436052653260325341324050b49384918484b3425354b143b142b140b1))).map Grid.toRows)
private def box19941_20_gram50_run0 : Option (Grid 12) := box19941_20_gram50_run0Rows.map Grid.ofRows
private theorem box19941_20_gram50_run0_eq : (box19941_20_gram49_left.bind (run row19941Orientation.signs 32 0x813080944093906293b86094b9439243904390626032903164b0324093b84253b943924391436052653260325341324050b49384918484b3425354b143b142b140b1)) = box19941_20_gram50_run0 := by decide +kernel

private def box19941_20_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram50_run0.bind (run row19941Orientation.signs 1 0x8130))).map Grid.toRows)
private def box19941_20_gram50_run32 : Option (Grid 12) := box19941_20_gram50_run32Rows.map Grid.ofRows
private theorem box19941_20_gram50_run32_eq : (box19941_20_gram50_run0.bind (run row19941Orientation.signs 1 0x8130)) = box19941_20_gram50_run32 := by decide +kernel

private theorem box19941_20_gram50_run : box19941_20_gram49_left.bind (run row19941Orientation.signs 33 0x813080944093906293b86094b9439243904390626032903164b0324093b84253b943924391436052653260325341324050b49384918484b3425354b143b142b140b1) = box19941_20_gram50_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x813080944093906293b86094b9439243904390626032903164b0324093b84253b943924391436052653260325341324050b49384918484b3425354b143b142b140b1 box19941_20_gram50_run0_eq (box19941_20_gram50_run32_eq)

def box19941_20_gram50 : Tree 12 := .close 33 0x813080944093906293b86094b9439243904390626032903164b0324093b84253b943924391436052653260325341324050b49384918484b3425354b143b142b140b1
private theorem box19941_20_gram50_checked : box19941_20_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram49_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram50_run (by decide +kernel)

private def box19941_20_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram49_right.bind (run row19941Orientation.signs 32 0x9043906293b89276609497b3b943924390439062603272b142b1b7a16430632093b871b39083b943924393b8b94360526532b7a150413240a1b450b4938484b3425354b143b140b1))).map Grid.toRows)
private def box19941_20_gram51_run0 : Option (Grid 12) := box19941_20_gram51_run0Rows.map Grid.ofRows
private theorem box19941_20_gram51_run0_eq : (box19941_20_gram49_right.bind (run row19941Orientation.signs 32 0x9043906293b89276609497b3b943924390439062603272b142b1b7a16430632093b871b39083b943924393b8b94360526532b7a150413240a1b450b4938484b3425354b143b140b1)) = box19941_20_gram51_run0 := by decide +kernel

private def box19941_20_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram51_run0.bind (run row19941Orientation.signs 4 0x9043906293b89276))).map Grid.toRows)
private def box19941_20_gram51_run32 : Option (Grid 12) := box19941_20_gram51_run32Rows.map Grid.ofRows
private theorem box19941_20_gram51_run32_eq : (box19941_20_gram51_run0.bind (run row19941Orientation.signs 4 0x9043906293b89276)) = box19941_20_gram51_run32 := by decide +kernel

private theorem box19941_20_gram51_run : box19941_20_gram49_right.bind (run row19941Orientation.signs 36 0x9043906293b89276609497b3b943924390439062603272b142b1b7a16430632093b871b39083b943924393b8b94360526532b7a150413240a1b450b4938484b3425354b143b140b1) = box19941_20_gram51_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x9043906293b89276609497b3b943924390439062603272b142b1b7a16430632093b871b39083b943924393b8b94360526532b7a150413240a1b450b4938484b3425354b143b140b1 box19941_20_gram51_run0_eq (box19941_20_gram51_run32_eq)

def box19941_20_gram51 : Tree 12 := .close 36 0x9043906293b89276609497b3b943924390439062603272b142b1b7a16430632093b871b39083b943924393b8b94360526532b7a150413240a1b450b4938484b3425354b143b140b1
private theorem box19941_20_gram51_checked : box19941_20_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram49_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram51_run (by decide +kernel)

def box19941_20_gram49 : Tree 12 := .split 17 0xb67161b03210b67161b021b06320b652b671b21065718031612081b3605250b1b031 4 11 (58767201607448) box19941_20_gram50 box19941_20_gram51
private theorem box19941_20_gram49_checked : box19941_20_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram45_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram49_run box19941_20_gram49_left_eq box19941_20_gram49_right_eq box19941_20_gram50_checked box19941_20_gram51_checked

def box19941_20_gram45 : Tree 12 := .split 8 0x43b081b0b65242b140b1b251b731b031 3 11 (-127490167093845) box19941_20_gram46 box19941_20_gram49
private theorem box19941_20_gram45_checked : box19941_20_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram44_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram45_run box19941_20_gram45_left_eq box19941_20_gram45_right_eq box19941_20_gram46_checked box19941_20_gram49_checked

private def box19941_20_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram44_right.bind (run row19941Orientation.signs 32 0x61532153605265326032b671635161b021303210215360526532b67161b0632060526532b671534161b06320605243b150b1b67184b043b081b050b4a5b140b14351b031a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_20_gram52_run0 : Option (Grid 12) := box19941_20_gram52_run0Rows.map Grid.ofRows
private theorem box19941_20_gram52_run0_eq : (box19941_20_gram44_right.bind (run row19941Orientation.signs 32 0x61532153605265326032b671635161b021303210215360526532b67161b0632060526532b671534161b06320605243b150b1b67184b043b081b050b4a5b140b14351b031a1b4b65254b1b251b051b731)) = box19941_20_gram52_run0 := by decide +kernel

private def box19941_20_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram52_run0.bind (run row19941Orientation.signs 8 0x61532153605265326032b671635161b0))).map Grid.toRows)
private def box19941_20_gram52_run32 : Option (Grid 12) := box19941_20_gram52_run32Rows.map Grid.ofRows
private theorem box19941_20_gram52_run32_eq : (box19941_20_gram52_run0.bind (run row19941Orientation.signs 8 0x61532153605265326032b671635161b0)) = box19941_20_gram52_run32 := by decide +kernel

private theorem box19941_20_gram52_run : box19941_20_gram44_right.bind (run row19941Orientation.signs 40 0x61532153605265326032b671635161b021303210215360526532b67161b0632060526532b671534161b06320605243b150b1b67184b043b081b050b4a5b140b14351b031a1b4b65254b1b251b051b731) = box19941_20_gram52_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x61532153605265326032b671635161b021303210215360526532b67161b0632060526532b671534161b06320605243b150b1b67184b043b081b050b4a5b140b14351b031a1b4b65254b1b251b051b731 box19941_20_gram52_run0_eq (box19941_20_gram52_run32_eq)

private def box19941_20_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram52_run32 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram52_left : Option (Grid 12) := box19941_20_gram52_leftRows.map Grid.ofRows
private theorem box19941_20_gram52_left_eq : splitChild? row19941Orientation.signs box19941_20_gram52_run32 0 0 3 11 (-127490167093845) false = box19941_20_gram52_left := by decide +kernel

private def box19941_20_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram52_run32 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram52_right : Option (Grid 12) := box19941_20_gram52_rightRows.map Grid.ofRows
private theorem box19941_20_gram52_right_eq : splitChild? row19941Orientation.signs box19941_20_gram52_run32 0 0 3 11 (-127490167093845) true = box19941_20_gram52_right := by decide +kernel

private def box19941_20_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram52_left.bind (run row19941Orientation.signs 32 0x409890b68496b986b086b96560b486949574976495436052653274b163b1b7a1b76186b084b064b061b0b680b64095a48694a9649062b6526052653260b1b671a6716351b251803164b061b02130321074ba71ba84b381b321536052653243b160b1b6716351b73161b021303210))).map Grid.toRows)
private def box19941_20_gram53_run0 : Option (Grid 12) := box19941_20_gram53_run0Rows.map Grid.ofRows
private theorem box19941_20_gram53_run0_eq : (box19941_20_gram52_left.bind (run row19941Orientation.signs 32 0x409890b68496b986b086b96560b486949574976495436052653274b163b1b7a1b76186b084b064b061b0b680b64095a48694a9649062b6526052653260b1b671a6716351b251803164b061b02130321074ba71ba84b381b321536052653243b160b1b6716351b73161b021303210)) = box19941_20_gram53_run0 := by decide +kernel

private def box19941_20_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram53_run0.bind (run row19941Orientation.signs 23 0x409890b68496b986b086b96560b486949574976495436052653274b163b1b7a1b76186b084b064b061b0b680b640))).map Grid.toRows)
private def box19941_20_gram53_run32 : Option (Grid 12) := box19941_20_gram53_run32Rows.map Grid.ofRows
private theorem box19941_20_gram53_run32_eq : (box19941_20_gram53_run0.bind (run row19941Orientation.signs 23 0x409890b68496b986b086b96560b486949574976495436052653274b163b1b7a1b76186b084b064b061b0b680b640)) = box19941_20_gram53_run32 := by decide +kernel

private theorem box19941_20_gram53_run : box19941_20_gram52_left.bind (run row19941Orientation.signs 55 0x409890b68496b986b086b96560b486949574976495436052653274b163b1b7a1b76186b084b064b061b0b680b64095a48694a9649062b6526052653260b1b671a6716351b251803164b061b02130321074ba71ba84b381b321536052653243b160b1b6716351b73161b021303210) = box19941_20_gram53_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x409890b68496b986b086b96560b486949574976495436052653274b163b1b7a1b76186b084b064b061b0b680b64095a48694a9649062b6526052653260b1b671a6716351b251803164b061b02130321074ba71ba84b381b321536052653243b160b1b6716351b73161b021303210 box19941_20_gram53_run0_eq (box19941_20_gram53_run32_eq)

def box19941_20_gram53 : Tree 12 := .close 55 0x409890b68496b986b086b96560b486949574976495436052653274b163b1b7a1b76186b084b064b061b0b680b64095a48694a9649062b6526052653260b1b671a6716351b251803164b061b02130321074ba71ba84b381b321536052653243b160b1b6716351b73161b021303210
private theorem box19941_20_gram53_checked : box19941_20_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram52_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram53_run (by decide +kernel)

private def box19941_20_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram52_right.bind (run row19941Orientation.signs 18 0x849686946453653263b153b186b084b061b0b6406430531084b380b3605243b150b1b031))).map Grid.toRows)
private def box19941_20_gram54_run0 : Option (Grid 12) := box19941_20_gram54_run0Rows.map Grid.ofRows
private theorem box19941_20_gram54_run0_eq : (box19941_20_gram52_right.bind (run row19941Orientation.signs 18 0x849686946453653263b153b186b084b061b0b6406430531084b380b3605243b150b1b031)) = box19941_20_gram54_run0 := by decide +kernel

private theorem box19941_20_gram54_run : box19941_20_gram52_right.bind (run row19941Orientation.signs 18 0x849686946453653263b153b186b084b061b0b6406430531084b380b3605243b150b1b031) = box19941_20_gram54_run0 :=
  box19941_20_gram54_run0_eq

def box19941_20_gram54 : Tree 12 := .close 18 0x849686946453653263b153b186b084b061b0b6406430531084b380b3605243b150b1b031
private theorem box19941_20_gram54_checked : box19941_20_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram52_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram54_run (by decide +kernel)

def box19941_20_gram52 : Tree 12 := .split 40 0x61532153605265326032b671635161b021303210215360526532b67161b0632060526532b671534161b06320605243b150b1b67184b043b081b050b4a5b140b14351b031a1b4b65254b1b251b051b731 3 11 (-127490167093845) box19941_20_gram53 box19941_20_gram54
private theorem box19941_20_gram52_checked : box19941_20_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram44_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram52_run box19941_20_gram52_left_eq box19941_20_gram52_right_eq box19941_20_gram53_checked box19941_20_gram54_checked

def box19941_20_gram44 : Tree 12 := .split 0 0x0 1 11 (35859546445316) box19941_20_gram45 box19941_20_gram52
private theorem box19941_20_gram44_checked : box19941_20_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram36_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram44_run box19941_20_gram44_left_eq box19941_20_gram44_right_eq box19941_20_gram45_checked box19941_20_gram52_checked

def box19941_20_gram36 : Tree 12 := .split 0 0x0 4 11 (47313374026382) box19941_20_gram37 box19941_20_gram44
theorem box19941_20_gram36_checked : box19941_20_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram36_run box19941_20_gram36_left_eq box19941_20_gram36_right_eq box19941_20_gram37_checked box19941_20_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
