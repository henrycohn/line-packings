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
private theorem box19941_23_gram136_run : box19941_23_gram10_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram10_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram10_right

private def box19941_23_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram10_right 0 0 1 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram136_left : Option (Grid 12) := box19941_23_gram136_leftRows.map Grid.ofRows
private theorem box19941_23_gram136_left_eq : splitChild? row19941Orientation.signs box19941_23_gram10_right 0 0 1 11 (48814234817367) false = box19941_23_gram136_left := by decide +kernel

private def box19941_23_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram10_right 0 0 1 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram136_right : Option (Grid 12) := box19941_23_gram136_rightRows.map Grid.ofRows
private theorem box19941_23_gram136_right_eq : splitChild? row19941Orientation.signs box19941_23_gram10_right 0 0 1 11 (48814234817367) true = box19941_23_gram136_right := by decide +kernel

private def box19941_23_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram136_left.bind (run row19941Orientation.signs 4 0x74baa1b4b051b731))).map Grid.toRows)
private def box19941_23_gram137_run0 : Option (Grid 12) := box19941_23_gram137_run0Rows.map Grid.ofRows
private theorem box19941_23_gram137_run0_eq : (box19941_23_gram136_left.bind (run row19941Orientation.signs 4 0x74baa1b4b051b731)) = box19941_23_gram137_run0 := by decide +kernel

private theorem box19941_23_gram137_run : box19941_23_gram136_left.bind (run row19941Orientation.signs 4 0x74baa1b4b051b731) = box19941_23_gram137_run0 :=
  box19941_23_gram137_run0_eq

private def box19941_23_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram137_run0 0 0 3 11 (-139903880076991) false).map Grid.toRows)
private def box19941_23_gram137_left : Option (Grid 12) := box19941_23_gram137_leftRows.map Grid.ofRows
private theorem box19941_23_gram137_left_eq : splitChild? row19941Orientation.signs box19941_23_gram137_run0 0 0 3 11 (-139903880076991) false = box19941_23_gram137_left := by decide +kernel

private def box19941_23_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram137_run0 0 0 3 11 (-139903880076991) true).map Grid.toRows)
private def box19941_23_gram137_right : Option (Grid 12) := box19941_23_gram137_rightRows.map Grid.ofRows
private theorem box19941_23_gram137_right_eq : splitChild? row19941Orientation.signs box19941_23_gram137_run0 0 0 3 11 (-139903880076991) true = box19941_23_gram137_right := by decide +kernel

private def box19941_23_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram137_left.bind (run row19941Orientation.signs 11 0xb74174ba71bab1a7b7a474b1b74174ba71ba74b1b731))).map Grid.toRows)
private def box19941_23_gram138_run0 : Option (Grid 12) := box19941_23_gram138_run0Rows.map Grid.ofRows
private theorem box19941_23_gram138_run0_eq : (box19941_23_gram137_left.bind (run row19941Orientation.signs 11 0xb74174ba71bab1a7b7a474b1b74174ba71ba74b1b731)) = box19941_23_gram138_run0 := by decide +kernel

private theorem box19941_23_gram138_run : box19941_23_gram137_left.bind (run row19941Orientation.signs 11 0xb74174ba71bab1a7b7a474b1b74174ba71ba74b1b731) = box19941_23_gram138_run0 :=
  box19941_23_gram138_run0_eq

def box19941_23_gram138 : Tree 12 := .close 11 0xb74174ba71bab1a7b7a474b1b74174ba71ba74b1b731
private theorem box19941_23_gram138_checked : box19941_23_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram138_run (by decide +kernel)

private theorem box19941_23_gram139_run : box19941_23_gram137_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram137_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram137_right

private def box19941_23_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram137_right 0 0 4 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram139_left : Option (Grid 12) := box19941_23_gram139_leftRows.map Grid.ofRows
private theorem box19941_23_gram139_left_eq : splitChild? row19941Orientation.signs box19941_23_gram137_right 0 0 4 11 (94359057447178) false = box19941_23_gram139_left := by decide +kernel

private def box19941_23_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram137_right 0 0 4 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram139_right : Option (Grid 12) := box19941_23_gram139_rightRows.map Grid.ofRows
private theorem box19941_23_gram139_right_eq : splitChild? row19941Orientation.signs box19941_23_gram137_right 0 0 4 11 (94359057447178) true = box19941_23_gram139_right := by decide +kernel

private theorem box19941_23_gram140_run : box19941_23_gram139_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram139_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram139_left

private def box19941_23_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram139_left 0 0 3 11 (-128517674419538) false).map Grid.toRows)
private def box19941_23_gram140_left : Option (Grid 12) := box19941_23_gram140_leftRows.map Grid.ofRows
private theorem box19941_23_gram140_left_eq : splitChild? row19941Orientation.signs box19941_23_gram139_left 0 0 3 11 (-128517674419538) false = box19941_23_gram140_left := by decide +kernel

private def box19941_23_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram139_left 0 0 3 11 (-128517674419538) true).map Grid.toRows)
private def box19941_23_gram140_right : Option (Grid 12) := box19941_23_gram140_rightRows.map Grid.ofRows
private theorem box19941_23_gram140_right_eq : splitChild? row19941Orientation.signs box19941_23_gram139_left 0 0 3 11 (-128517674419538) true = box19941_23_gram140_right := by decide +kernel

private def box19941_23_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram140_left.bind (run row19941Orientation.signs 5 0xa1b4b7a474ba74b1b731))).map Grid.toRows)
private def box19941_23_gram141_run0 : Option (Grid 12) := box19941_23_gram141_run0Rows.map Grid.ofRows
private theorem box19941_23_gram141_run0_eq : (box19941_23_gram140_left.bind (run row19941Orientation.signs 5 0xa1b4b7a474ba74b1b731)) = box19941_23_gram141_run0 := by decide +kernel

private theorem box19941_23_gram141_run : box19941_23_gram140_left.bind (run row19941Orientation.signs 5 0xa1b4b7a474ba74b1b731) = box19941_23_gram141_run0 :=
  box19941_23_gram141_run0_eq

private def box19941_23_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram141_run0 0 0 4 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram141_left : Option (Grid 12) := box19941_23_gram141_leftRows.map Grid.ofRows
private theorem box19941_23_gram141_left_eq : splitChild? row19941Orientation.signs box19941_23_gram141_run0 0 0 4 11 (82972851789725) false = box19941_23_gram141_left := by decide +kernel

private def box19941_23_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram141_run0 0 0 4 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram141_right : Option (Grid 12) := box19941_23_gram141_rightRows.map Grid.ofRows
private theorem box19941_23_gram141_right_eq : splitChild? row19941Orientation.signs box19941_23_gram141_run0 0 0 4 11 (82972851789725) true = box19941_23_gram141_right := by decide +kernel

private def box19941_23_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram141_left.bind (run row19941Orientation.signs 15 0xb74174ba71b4b17374b1b7a1b731a1b471b4b173b7a1a1b471b474b1b7a1))).map Grid.toRows)
private def box19941_23_gram142_run0 : Option (Grid 12) := box19941_23_gram142_run0Rows.map Grid.ofRows
private theorem box19941_23_gram142_run0_eq : (box19941_23_gram141_left.bind (run row19941Orientation.signs 15 0xb74174ba71b4b17374b1b7a1b731a1b471b4b173b7a1a1b471b474b1b7a1)) = box19941_23_gram142_run0 := by decide +kernel

private theorem box19941_23_gram142_run : box19941_23_gram141_left.bind (run row19941Orientation.signs 15 0xb74174ba71b4b17374b1b7a1b731a1b471b4b173b7a1a1b471b474b1b7a1) = box19941_23_gram142_run0 :=
  box19941_23_gram142_run0_eq

def box19941_23_gram142 : Tree 12 := .close 15 0xb74174ba71b4b17374b1b7a1b731a1b471b4b173b7a1a1b471b474b1b7a1
private theorem box19941_23_gram142_checked : box19941_23_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram142_run (by decide +kernel)

private def box19941_23_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram141_right.bind (run row19941Orientation.signs 3 0xb74174bab7a1))).map Grid.toRows)
private def box19941_23_gram143_run0 : Option (Grid 12) := box19941_23_gram143_run0Rows.map Grid.ofRows
private theorem box19941_23_gram143_run0_eq : (box19941_23_gram141_right.bind (run row19941Orientation.signs 3 0xb74174bab7a1)) = box19941_23_gram143_run0 := by decide +kernel

private theorem box19941_23_gram143_run : box19941_23_gram141_right.bind (run row19941Orientation.signs 3 0xb74174bab7a1) = box19941_23_gram143_run0 :=
  box19941_23_gram143_run0_eq

def box19941_23_gram143 : Tree 12 := .close 3 0xb74174bab7a1
private theorem box19941_23_gram143_checked : box19941_23_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram143_run (by decide +kernel)

def box19941_23_gram141 : Tree 12 := .split 5 0xa1b4b7a474ba74b1b731 4 11 (82972851789725) box19941_23_gram142 box19941_23_gram143
private theorem box19941_23_gram141_checked : box19941_23_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram141_run box19941_23_gram141_left_eq box19941_23_gram141_right_eq box19941_23_gram142_checked box19941_23_gram143_checked

private def box19941_23_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram140_right.bind (run row19941Orientation.signs 3 0x43b081b0b031))).map Grid.toRows)
private def box19941_23_gram144_run0 : Option (Grid 12) := box19941_23_gram144_run0Rows.map Grid.ofRows
private theorem box19941_23_gram144_run0_eq : (box19941_23_gram140_right.bind (run row19941Orientation.signs 3 0x43b081b0b031)) = box19941_23_gram144_run0 := by decide +kernel

private theorem box19941_23_gram144_run : box19941_23_gram140_right.bind (run row19941Orientation.signs 3 0x43b081b0b031) = box19941_23_gram144_run0 :=
  box19941_23_gram144_run0_eq

private def box19941_23_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram144_run0 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram144_left : Option (Grid 12) := box19941_23_gram144_leftRows.map Grid.ofRows
private theorem box19941_23_gram144_left_eq : splitChild? row19941Orientation.signs box19941_23_gram144_run0 0 0 1 11 (37428029159914) false = box19941_23_gram144_left := by decide +kernel

private def box19941_23_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram144_run0 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram144_right : Option (Grid 12) := box19941_23_gram144_rightRows.map Grid.ofRows
private theorem box19941_23_gram144_right_eq : splitChild? row19941Orientation.signs box19941_23_gram144_run0 0 0 1 11 (37428029159914) true = box19941_23_gram144_right := by decide +kernel

private def box19941_23_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram144_left.bind (run row19941Orientation.signs 15 0x75bab671657171b3b652a5b185b1b7a18031b21074baa1b481b3b731b031))).map Grid.toRows)
private def box19941_23_gram145_run0 : Option (Grid 12) := box19941_23_gram145_run0Rows.map Grid.ofRows
private theorem box19941_23_gram145_run0_eq : (box19941_23_gram144_left.bind (run row19941Orientation.signs 15 0x75bab671657171b3b652a5b185b1b7a18031b21074baa1b481b3b731b031)) = box19941_23_gram145_run0 := by decide +kernel

private theorem box19941_23_gram145_run : box19941_23_gram144_left.bind (run row19941Orientation.signs 15 0x75bab671657171b3b652a5b185b1b7a18031b21074baa1b481b3b731b031) = box19941_23_gram145_run0 :=
  box19941_23_gram145_run0_eq

private def box19941_23_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram145_run0 0 0 4 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram145_left : Option (Grid 12) := box19941_23_gram145_leftRows.map Grid.ofRows
private theorem box19941_23_gram145_left_eq : splitChild? row19941Orientation.signs box19941_23_gram145_run0 0 0 4 11 (82972851789725) false = box19941_23_gram145_left := by decide +kernel

private def box19941_23_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram145_run0 0 0 4 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram145_right : Option (Grid 12) := box19941_23_gram145_rightRows.map Grid.ofRows
private theorem box19941_23_gram145_right_eq : splitChild? row19941Orientation.signs box19941_23_gram145_run0 0 0 4 11 (82972851789725) true = box19941_23_gram145_right := by decide +kernel

private def box19941_23_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram145_left.bind (run row19941Orientation.signs 32 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694653274b160b164306498b675867563756175869487b321536052653260b1b671504161b03240643075ba637542536052653240b1b7a1b671504161b0324075ba6375617571b3b0736532603263b140b1b7a1b67161b0324075ba617571b3b0734253605265326032a5b170b1b7a150413240a1b450b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_23_gram146_run0 : Option (Grid 12) := box19941_23_gram146_run0Rows.map Grid.ofRows
private theorem box19941_23_gram146_run0_eq : (box19941_23_gram145_left.bind (run row19941Orientation.signs 32 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694653274b160b164306498b675867563756175869487b321536052653260b1b671504161b03240643075ba637542536052653240b1b7a1b671504161b0324075ba6375617571b3b0736532603263b140b1b7a1b67161b0324075ba617571b3b0734253605265326032a5b170b1b7a150413240a1b450b484b3425354b143b140b1)) = box19941_23_gram146_run0 := by decide +kernel

private def box19941_23_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram146_run0.bind (run row19941Orientation.signs 32 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694653274b160b164306498b675867563756175869487b321536052653260b1b671504161b03240643075ba637542536052653240b1b7a1b671504161b0324075ba))).map Grid.toRows)
private def box19941_23_gram146_run32 : Option (Grid 12) := box19941_23_gram146_run32Rows.map Grid.ofRows
private theorem box19941_23_gram146_run32_eq : (box19941_23_gram146_run0.bind (run row19941Orientation.signs 32 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694653274b160b164306498b675867563756175869487b321536052653260b1b671504161b03240643075ba637542536052653240b1b7a1b671504161b0324075ba)) = box19941_23_gram146_run32 := by decide +kernel

private def box19941_23_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram146_run32.bind (run row19941Orientation.signs 32 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694))).map Grid.toRows)
private def box19941_23_gram146_run64 : Option (Grid 12) := box19941_23_gram146_run64Rows.map Grid.ofRows
private theorem box19941_23_gram146_run64_eq : (box19941_23_gram146_run32.bind (run row19941Orientation.signs 32 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694)) = box19941_23_gram146_run64 := by decide +kernel

private def box19941_23_gram146_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram146_run64.bind (run row19941Orientation.signs 5 0x84606498849686758694))).map Grid.toRows)
private def box19941_23_gram146_run96 : Option (Grid 12) := box19941_23_gram146_run96Rows.map Grid.ofRows
private theorem box19941_23_gram146_run96_eq : (box19941_23_gram146_run64.bind (run row19941Orientation.signs 5 0x84606498849686758694)) = box19941_23_gram146_run96 := by decide +kernel

private theorem box19941_23_gram146_run : box19941_23_gram145_left.bind (run row19941Orientation.signs 101 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694653274b160b164306498b675867563756175869487b321536052653260b1b671504161b03240643075ba637542536052653240b1b7a1b671504161b0324075ba6375617571b3b0736532603263b140b1b7a1b67161b0324075ba617571b3b0734253605265326032a5b170b1b7a150413240a1b450b484b3425354b143b140b1) = box19941_23_gram146_run96 :=
  run_from_eq row19941Orientation.signs 32 69 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694653274b160b164306498b675867563756175869487b321536052653260b1b671504161b03240643075ba637542536052653240b1b7a1b671504161b0324075ba6375617571b3b0736532603263b140b1b7a1b67161b0324075ba617571b3b0734253605265326032a5b170b1b7a150413240a1b450b484b3425354b143b140b1 box19941_23_gram146_run0_eq (run_from_eq row19941Orientation.signs 32 37 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694653274b160b164306498b675867563756175869487b321536052653260b1b671504161b03240643075ba637542536052653240b1b7a1b671504161b0324075ba box19941_23_gram146_run32_eq (run_from_eq row19941Orientation.signs 32 5 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694 box19941_23_gram146_run64_eq (box19941_23_gram146_run96_eq)))

def box19941_23_gram146 : Tree 12 := .close 101 0x8460649884968675869465327531324064306498849642768675637586947253604353626532324064306498427686756375869472536043653272b164302130b2106498867563758694653274b160b164306498b675867563756175869487b321536052653260b1b671504161b03240643075ba637542536052653240b1b7a1b671504161b0324075ba6375617571b3b0736532603263b140b1b7a1b67161b0324075ba617571b3b0734253605265326032a5b170b1b7a150413240a1b450b484b3425354b143b140b1
private theorem box19941_23_gram146_checked : box19941_23_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram146_run (by decide +kernel)

private def box19941_23_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram145_right.bind (run row19941Orientation.signs 32 0x64988496867586946532643075ba649885b786756375869487b360526532504164306375653263b160b140b1b7a1b67161b075ba85b7617587b371b3b07360526532a5b170b1b7a150413240a1b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_23_gram147_run0 : Option (Grid 12) := box19941_23_gram147_run0Rows.map Grid.ofRows
private theorem box19941_23_gram147_run0_eq : (box19941_23_gram145_right.bind (run row19941Orientation.signs 32 0x64988496867586946532643075ba649885b786756375869487b360526532504164306375653263b160b140b1b7a1b67161b075ba85b7617587b371b3b07360526532a5b170b1b7a150413240a1b484b3425354b143b140b1)) = box19941_23_gram147_run0 := by decide +kernel

private def box19941_23_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram147_run0.bind (run row19941Orientation.signs 12 0x64988496867586946532643075ba649885b7867563758694))).map Grid.toRows)
private def box19941_23_gram147_run32 : Option (Grid 12) := box19941_23_gram147_run32Rows.map Grid.ofRows
private theorem box19941_23_gram147_run32_eq : (box19941_23_gram147_run0.bind (run row19941Orientation.signs 12 0x64988496867586946532643075ba649885b7867563758694)) = box19941_23_gram147_run32 := by decide +kernel

private theorem box19941_23_gram147_run : box19941_23_gram145_right.bind (run row19941Orientation.signs 44 0x64988496867586946532643075ba649885b786756375869487b360526532504164306375653263b160b140b1b7a1b67161b075ba85b7617587b371b3b07360526532a5b170b1b7a150413240a1b484b3425354b143b140b1) = box19941_23_gram147_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x64988496867586946532643075ba649885b786756375869487b360526532504164306375653263b160b140b1b7a1b67161b075ba85b7617587b371b3b07360526532a5b170b1b7a150413240a1b484b3425354b143b140b1 box19941_23_gram147_run0_eq (box19941_23_gram147_run32_eq)

def box19941_23_gram147 : Tree 12 := .close 44 0x64988496867586946532643075ba649885b786756375869487b360526532504164306375653263b160b140b1b7a1b67161b075ba85b7617587b371b3b07360526532a5b170b1b7a150413240a1b484b3425354b143b140b1
private theorem box19941_23_gram147_checked : box19941_23_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram147_run (by decide +kernel)

def box19941_23_gram145 : Tree 12 := .split 15 0x75bab671657171b3b652a5b185b1b7a18031b21074baa1b481b3b731b031 4 11 (82972851789725) box19941_23_gram146 box19941_23_gram147
private theorem box19941_23_gram145_checked : box19941_23_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram145_run box19941_23_gram145_left_eq box19941_23_gram145_right_eq box19941_23_gram146_checked box19941_23_gram147_checked

private def box19941_23_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram144_right.bind (run row19941Orientation.signs 32 0x6430649886756375869487b36052653275b164b160b150b1b7a1b671635184b061b085b7617575b487b371b3b0736052653270b150b1b7a1b6716571803161b074ba71baa1b450b4b7a481b3b65274b154b143b140b1b671b051b731b031b210))).map Grid.toRows)
private def box19941_23_gram148_run0 : Option (Grid 12) := box19941_23_gram148_run0Rows.map Grid.ofRows
private theorem box19941_23_gram148_run0_eq : (box19941_23_gram144_right.bind (run row19941Orientation.signs 32 0x6430649886756375869487b36052653275b164b160b150b1b7a1b671635184b061b085b7617575b487b371b3b0736052653270b150b1b7a1b6716571803161b074ba71baa1b450b4b7a481b3b65274b154b143b140b1b671b051b731b031b210)) = box19941_23_gram148_run0 := by decide +kernel

private def box19941_23_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram148_run0.bind (run row19941Orientation.signs 16 0x6430649886756375869487b36052653275b164b160b150b1b7a1b671635184b0))).map Grid.toRows)
private def box19941_23_gram148_run32 : Option (Grid 12) := box19941_23_gram148_run32Rows.map Grid.ofRows
private theorem box19941_23_gram148_run32_eq : (box19941_23_gram148_run0.bind (run row19941Orientation.signs 16 0x6430649886756375869487b36052653275b164b160b150b1b7a1b671635184b0)) = box19941_23_gram148_run32 := by decide +kernel

private theorem box19941_23_gram148_run : box19941_23_gram144_right.bind (run row19941Orientation.signs 48 0x6430649886756375869487b36052653275b164b160b150b1b7a1b671635184b061b085b7617575b487b371b3b0736052653270b150b1b7a1b6716571803161b074ba71baa1b450b4b7a481b3b65274b154b143b140b1b671b051b731b031b210) = box19941_23_gram148_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x6430649886756375869487b36052653275b164b160b150b1b7a1b671635184b061b085b7617575b487b371b3b0736052653270b150b1b7a1b6716571803161b074ba71baa1b450b4b7a481b3b65274b154b143b140b1b671b051b731b031b210 box19941_23_gram148_run0_eq (box19941_23_gram148_run32_eq)

def box19941_23_gram148 : Tree 12 := .close 48 0x6430649886756375869487b36052653275b164b160b150b1b7a1b671635184b061b085b7617575b487b371b3b0736052653270b150b1b7a1b6716571803161b074ba71baa1b450b4b7a481b3b65274b154b143b140b1b671b051b731b031b210
private theorem box19941_23_gram148_checked : box19941_23_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram144_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram148_run (by decide +kernel)

def box19941_23_gram144 : Tree 12 := .split 3 0x43b081b0b031 1 11 (37428029159914) box19941_23_gram145 box19941_23_gram148
private theorem box19941_23_gram144_checked : box19941_23_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram140_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram144_run box19941_23_gram144_left_eq box19941_23_gram144_right_eq box19941_23_gram145_checked box19941_23_gram148_checked

def box19941_23_gram140 : Tree 12 := .split 0 0x0 3 11 (-128517674419538) box19941_23_gram141 box19941_23_gram144
private theorem box19941_23_gram140_checked : box19941_23_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram139_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram140_run box19941_23_gram140_left_eq box19941_23_gram140_right_eq box19941_23_gram141_checked box19941_23_gram144_checked

private def box19941_23_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram139_right.bind (run row19941Orientation.signs 7 0x657143b770b475b371b3b7a1a1b4))).map Grid.toRows)
private def box19941_23_gram149_run0 : Option (Grid 12) := box19941_23_gram149_run0Rows.map Grid.ofRows
private theorem box19941_23_gram149_run0_eq : (box19941_23_gram139_right.bind (run row19941Orientation.signs 7 0x657143b770b475b371b3b7a1a1b4)) = box19941_23_gram149_run0 := by decide +kernel

private theorem box19941_23_gram149_run : box19941_23_gram139_right.bind (run row19941Orientation.signs 7 0x657143b770b475b371b3b7a1a1b4) = box19941_23_gram149_run0 :=
  box19941_23_gram149_run0_eq

private def box19941_23_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram149_run0 0 0 3 11 (-128517674419538) false).map Grid.toRows)
private def box19941_23_gram149_left : Option (Grid 12) := box19941_23_gram149_leftRows.map Grid.ofRows
private theorem box19941_23_gram149_left_eq : splitChild? row19941Orientation.signs box19941_23_gram149_run0 0 0 3 11 (-128517674419538) false = box19941_23_gram149_left := by decide +kernel

private def box19941_23_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram149_run0 0 0 3 11 (-128517674419538) true).map Grid.toRows)
private def box19941_23_gram149_right : Option (Grid 12) := box19941_23_gram149_rightRows.map Grid.ofRows
private theorem box19941_23_gram149_right_eq : splitChild? row19941Orientation.signs box19941_23_gram149_run0 0 0 3 11 (-128517674419538) true = box19941_23_gram149_right := by decide +kernel

private def box19941_23_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram149_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_23_gram150_run0 : Option (Grid 12) := box19941_23_gram150_run0Rows.map Grid.ofRows
private theorem box19941_23_gram150_run0_eq : (box19941_23_gram149_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_23_gram150_run0 := by decide +kernel

private theorem box19941_23_gram150_run : box19941_23_gram149_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_23_gram150_run0 :=
  box19941_23_gram150_run0_eq

def box19941_23_gram150 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_23_gram150_checked : box19941_23_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram150_run (by decide +kernel)

private def box19941_23_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram149_right.bind (run row19941Orientation.signs 30 0x637565326375a1b4b1736532637575b4653274b1b7a1637074baa1b471b3b1736052b7a15071b731703175b4a1b471b3b17374b154b1b7a174ba71b3))).map Grid.toRows)
private def box19941_23_gram151_run0 : Option (Grid 12) := box19941_23_gram151_run0Rows.map Grid.ofRows
private theorem box19941_23_gram151_run0_eq : (box19941_23_gram149_right.bind (run row19941Orientation.signs 30 0x637565326375a1b4b1736532637575b4653274b1b7a1637074baa1b471b3b1736052b7a15071b731703175b4a1b471b3b17374b154b1b7a174ba71b3)) = box19941_23_gram151_run0 := by decide +kernel

private theorem box19941_23_gram151_run : box19941_23_gram149_right.bind (run row19941Orientation.signs 30 0x637565326375a1b4b1736532637575b4653274b1b7a1637074baa1b471b3b1736052b7a15071b731703175b4a1b471b3b17374b154b1b7a174ba71b3) = box19941_23_gram151_run0 :=
  box19941_23_gram151_run0_eq

private def box19941_23_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram151_run0 0 0 4 11 (105745263104631) false).map Grid.toRows)
private def box19941_23_gram151_left : Option (Grid 12) := box19941_23_gram151_leftRows.map Grid.ofRows
private theorem box19941_23_gram151_left_eq : splitChild? row19941Orientation.signs box19941_23_gram151_run0 0 0 4 11 (105745263104631) false = box19941_23_gram151_left := by decide +kernel

private def box19941_23_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram151_run0 0 0 4 11 (105745263104631) true).map Grid.toRows)
private def box19941_23_gram151_right : Option (Grid 12) := box19941_23_gram151_rightRows.map Grid.ofRows
private theorem box19941_23_gram151_right_eq : splitChild? row19941Orientation.signs box19941_23_gram151_run0 0 0 4 11 (105745263104631) true = box19941_23_gram151_right := by decide +kernel

private def box19941_23_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram151_left.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b0316430b21075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073725360526532a5b174b143b140b1b7a1a57153715071b73185b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1637575b4a1b4653274b154b1))).map Grid.toRows)
private def box19941_23_gram152_run0 : Option (Grid 12) := box19941_23_gram152_run0Rows.map Grid.ofRows
private theorem box19941_23_gram152_run0_eq : (box19941_23_gram151_left.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b0316430b21075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073725360526532a5b174b143b140b1b7a1a57153715071b73185b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1637575b4a1b4653274b154b1)) = box19941_23_gram152_run0 := by decide +kernel

private def box19941_23_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram152_run0.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b0316430b21075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173))).map Grid.toRows)
private def box19941_23_gram152_run32 : Option (Grid 12) := box19941_23_gram152_run32Rows.map Grid.ofRows
private theorem box19941_23_gram152_run32_eq : (box19941_23_gram152_run0.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b0316430b21075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173)) = box19941_23_gram152_run32 := by decide +kernel

private def box19941_23_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram152_run32.bind (run row19941Orientation.signs 20 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574))).map Grid.toRows)
private def box19941_23_gram152_run64 : Option (Grid 12) := box19941_23_gram152_run64Rows.map Grid.ofRows
private theorem box19941_23_gram152_run64_eq : (box19941_23_gram152_run32.bind (run row19941Orientation.signs 20 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574)) = box19941_23_gram152_run64 := by decide +kernel

private theorem box19941_23_gram152_run : box19941_23_gram151_left.bind (run row19941Orientation.signs 84 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b0316430b21075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073725360526532a5b174b143b140b1b7a1a57153715071b73185b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1637575b4a1b4653274b154b1) = box19941_23_gram152_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b0316430b21075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073725360526532a5b174b143b140b1b7a1a57153715071b73185b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1637575b4a1b4653274b154b1 box19941_23_gram152_run0_eq (run_from_eq row19941Orientation.signs 32 20 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b0316430b21075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173 box19941_23_gram152_run32_eq (box19941_23_gram152_run64_eq))

def box19941_23_gram152 : Tree 12 := .close 84 0x965395435362653253716340324075ba93b86498a5b784b7849695864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b0316430b21075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073725360526532a5b174b143b140b1b7a1a57153715071b73185b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1637575b4a1b4653274b154b1
private theorem box19941_23_gram152_checked : box19941_23_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram152_run (by decide +kernel)

private def box19941_23_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram151_right.bind (run row19941Orientation.signs 32 0x409884b7408790b68496b986b675867587658694b974b674976487b3b073b6536453804360436052653274b143b170b1b7a18471537150717541b731b03174ba649885b784b754b7a1b781b78675637575b4a1b487b381b371b3b173653274b1b741b73174ba85b754b7637575b4b7a487b371b3b173653274b154b1b7a1b731))).map Grid.toRows)
private def box19941_23_gram153_run0 : Option (Grid 12) := box19941_23_gram153_run0Rows.map Grid.ofRows
private theorem box19941_23_gram153_run0_eq : (box19941_23_gram151_right.bind (run row19941Orientation.signs 32 0x409884b7408790b68496b986b675867587658694b974b674976487b3b073b6536453804360436052653274b143b170b1b7a18471537150717541b731b03174ba649885b784b754b7a1b781b78675637575b4a1b487b381b371b3b173653274b1b741b73174ba85b754b7637575b4b7a487b371b3b173653274b154b1b7a1b731)) = box19941_23_gram153_run0 := by decide +kernel

private def box19941_23_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram153_run0.bind (run row19941Orientation.signs 32 0x409884b7408790b68496b986b675867587658694b974b674976487b3b073b6536453804360436052653274b143b170b1b7a18471537150717541b731b03174ba))).map Grid.toRows)
private def box19941_23_gram153_run32 : Option (Grid 12) := box19941_23_gram153_run32Rows.map Grid.ofRows
private theorem box19941_23_gram153_run32_eq : (box19941_23_gram153_run0.bind (run row19941Orientation.signs 32 0x409884b7408790b68496b986b675867587658694b974b674976487b3b073b6536453804360436052653274b143b170b1b7a18471537150717541b731b03174ba)) = box19941_23_gram153_run32 := by decide +kernel

private theorem box19941_23_gram153_run : box19941_23_gram151_right.bind (run row19941Orientation.signs 64 0x409884b7408790b68496b986b675867587658694b974b674976487b3b073b6536453804360436052653274b143b170b1b7a18471537150717541b731b03174ba649885b784b754b7a1b781b78675637575b4a1b487b381b371b3b173653274b1b741b73174ba85b754b7637575b4b7a487b371b3b173653274b154b1b7a1b731) = box19941_23_gram153_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x409884b7408790b68496b986b675867587658694b974b674976487b3b073b6536453804360436052653274b143b170b1b7a18471537150717541b731b03174ba649885b784b754b7a1b781b78675637575b4a1b487b381b371b3b173653274b1b741b73174ba85b754b7637575b4b7a487b371b3b173653274b154b1b7a1b731 box19941_23_gram153_run0_eq (box19941_23_gram153_run32_eq)

def box19941_23_gram153 : Tree 12 := .close 64 0x409884b7408790b68496b986b675867587658694b974b674976487b3b073b6536453804360436052653274b143b170b1b7a18471537150717541b731b03174ba649885b784b754b7a1b781b78675637575b4a1b487b381b371b3b173653274b1b741b73174ba85b754b7637575b4b7a487b371b3b173653274b154b1b7a1b731
private theorem box19941_23_gram153_checked : box19941_23_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram153_run (by decide +kernel)

def box19941_23_gram151 : Tree 12 := .split 30 0x637565326375a1b4b1736532637575b4653274b1b7a1637074baa1b471b3b1736052b7a15071b731703175b4a1b471b3b17374b154b1b7a174ba71b3 4 11 (105745263104631) box19941_23_gram152 box19941_23_gram153
private theorem box19941_23_gram151_checked : box19941_23_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram149_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram151_run box19941_23_gram151_left_eq box19941_23_gram151_right_eq box19941_23_gram152_checked box19941_23_gram153_checked

def box19941_23_gram149 : Tree 12 := .split 7 0x657143b770b475b371b3b7a1a1b4 3 11 (-128517674419538) box19941_23_gram150 box19941_23_gram151
private theorem box19941_23_gram149_checked : box19941_23_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram149_run box19941_23_gram149_left_eq box19941_23_gram149_right_eq box19941_23_gram150_checked box19941_23_gram151_checked

def box19941_23_gram139 : Tree 12 := .split 0 0x0 4 11 (94359057447178) box19941_23_gram140 box19941_23_gram149
private theorem box19941_23_gram139_checked : box19941_23_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram137_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram139_run box19941_23_gram139_left_eq box19941_23_gram139_right_eq box19941_23_gram140_checked box19941_23_gram149_checked

def box19941_23_gram137 : Tree 12 := .split 4 0x74baa1b4b051b731 3 11 (-139903880076991) box19941_23_gram138 box19941_23_gram139
private theorem box19941_23_gram137_checked : box19941_23_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram136_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram137_run box19941_23_gram137_left_eq box19941_23_gram137_right_eq box19941_23_gram138_checked box19941_23_gram139_checked

private def box19941_23_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram136_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_23_gram154_run0 : Option (Grid 12) := box19941_23_gram154_run0Rows.map Grid.ofRows
private theorem box19941_23_gram154_run0_eq : (box19941_23_gram136_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_23_gram154_run0 := by decide +kernel

private theorem box19941_23_gram154_run : box19941_23_gram136_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_23_gram154_run0 :=
  box19941_23_gram154_run0_eq

private def box19941_23_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram154_run0 0 0 3 11 (-139903880076991) false).map Grid.toRows)
private def box19941_23_gram154_left : Option (Grid 12) := box19941_23_gram154_leftRows.map Grid.ofRows
private theorem box19941_23_gram154_left_eq : splitChild? row19941Orientation.signs box19941_23_gram154_run0 0 0 3 11 (-139903880076991) false = box19941_23_gram154_left := by decide +kernel

private def box19941_23_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram154_run0 0 0 3 11 (-139903880076991) true).map Grid.toRows)
private def box19941_23_gram154_right : Option (Grid 12) := box19941_23_gram154_rightRows.map Grid.ofRows
private theorem box19941_23_gram154_right_eq : splitChild? row19941Orientation.signs box19941_23_gram154_run0 0 0 3 11 (-139903880076991) true = box19941_23_gram154_right := by decide +kernel

private def box19941_23_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram154_left.bind (run row19941Orientation.signs 8 0xb1a7a1b471b4b7a474b1b47174bab731))).map Grid.toRows)
private def box19941_23_gram155_run0 : Option (Grid 12) := box19941_23_gram155_run0Rows.map Grid.ofRows
private theorem box19941_23_gram155_run0_eq : (box19941_23_gram154_left.bind (run row19941Orientation.signs 8 0xb1a7a1b471b4b7a474b1b47174bab731)) = box19941_23_gram155_run0 := by decide +kernel

private theorem box19941_23_gram155_run : box19941_23_gram154_left.bind (run row19941Orientation.signs 8 0xb1a7a1b471b4b7a474b1b47174bab731) = box19941_23_gram155_run0 :=
  box19941_23_gram155_run0_eq

def box19941_23_gram155 : Tree 12 := .close 8 0xb1a7a1b471b4b7a474b1b47174bab731
private theorem box19941_23_gram155_checked : box19941_23_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram154_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram155_run (by decide +kernel)

private theorem box19941_23_gram156_run : box19941_23_gram154_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram154_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram154_right

private def box19941_23_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram154_right 0 0 4 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram156_left : Option (Grid 12) := box19941_23_gram156_leftRows.map Grid.ofRows
private theorem box19941_23_gram156_left_eq : splitChild? row19941Orientation.signs box19941_23_gram154_right 0 0 4 11 (94359057447178) false = box19941_23_gram156_left := by decide +kernel

private def box19941_23_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram154_right 0 0 4 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram156_right : Option (Grid 12) := box19941_23_gram156_rightRows.map Grid.ofRows
private theorem box19941_23_gram156_right_eq : splitChild? row19941Orientation.signs box19941_23_gram154_right 0 0 4 11 (94359057447178) true = box19941_23_gram156_right := by decide +kernel

private theorem box19941_23_gram157_run : box19941_23_gram156_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram156_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram156_left

private def box19941_23_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram156_left 0 0 1 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram157_left : Option (Grid 12) := box19941_23_gram157_leftRows.map Grid.ofRows
private theorem box19941_23_gram157_left_eq : splitChild? row19941Orientation.signs box19941_23_gram156_left 0 0 1 11 (60200440474820) false = box19941_23_gram157_left := by decide +kernel

private def box19941_23_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram156_left 0 0 1 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram157_right : Option (Grid 12) := box19941_23_gram157_rightRows.map Grid.ofRows
private theorem box19941_23_gram157_right_eq : splitChild? row19941Orientation.signs box19941_23_gram156_left 0 0 1 11 (60200440474820) true = box19941_23_gram157_right := by decide +kernel

private def box19941_23_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram157_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_23_gram158_run0 : Option (Grid 12) := box19941_23_gram158_run0Rows.map Grid.ofRows
private theorem box19941_23_gram158_run0_eq : (box19941_23_gram157_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731)) = box19941_23_gram158_run0 := by decide +kernel

private theorem box19941_23_gram158_run : box19941_23_gram157_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731) = box19941_23_gram158_run0 :=
  box19941_23_gram158_run0_eq

def box19941_23_gram158 : Tree 12 := .close 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731
private theorem box19941_23_gram158_checked : box19941_23_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram158_run (by decide +kernel)

private def box19941_23_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram157_right.bind (run row19941Orientation.signs 4 0xb1a771baa1b4b731))).map Grid.toRows)
private def box19941_23_gram159_run0 : Option (Grid 12) := box19941_23_gram159_run0Rows.map Grid.ofRows
private theorem box19941_23_gram159_run0_eq : (box19941_23_gram157_right.bind (run row19941Orientation.signs 4 0xb1a771baa1b4b731)) = box19941_23_gram159_run0 := by decide +kernel

private theorem box19941_23_gram159_run : box19941_23_gram157_right.bind (run row19941Orientation.signs 4 0xb1a771baa1b4b731) = box19941_23_gram159_run0 :=
  box19941_23_gram159_run0_eq

def box19941_23_gram159 : Tree 12 := .close 4 0xb1a771baa1b4b731
private theorem box19941_23_gram159_checked : box19941_23_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram159_run (by decide +kernel)

def box19941_23_gram157 : Tree 12 := .split 0 0x0 1 11 (60200440474820) box19941_23_gram158 box19941_23_gram159
private theorem box19941_23_gram157_checked : box19941_23_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram156_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram157_run box19941_23_gram157_left_eq box19941_23_gram157_right_eq box19941_23_gram158_checked box19941_23_gram159_checked

private def box19941_23_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram156_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_23_gram160_run0 : Option (Grid 12) := box19941_23_gram160_run0Rows.map Grid.ofRows
private theorem box19941_23_gram160_run0_eq : (box19941_23_gram156_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1)) = box19941_23_gram160_run0 := by decide +kernel

private theorem box19941_23_gram160_run : box19941_23_gram156_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1) = box19941_23_gram160_run0 :=
  box19941_23_gram160_run0_eq

def box19941_23_gram160 : Tree 12 := .close 5 0x71bab1a7a1b4b7a474b1
private theorem box19941_23_gram160_checked : box19941_23_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram156_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram160_run (by decide +kernel)

def box19941_23_gram156 : Tree 12 := .split 0 0x0 4 11 (94359057447178) box19941_23_gram157 box19941_23_gram160
private theorem box19941_23_gram156_checked : box19941_23_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram154_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram156_run box19941_23_gram156_left_eq box19941_23_gram156_right_eq box19941_23_gram157_checked box19941_23_gram160_checked

def box19941_23_gram154 : Tree 12 := .split 2 0x74bab731 3 11 (-139903880076991) box19941_23_gram155 box19941_23_gram156
private theorem box19941_23_gram154_checked : box19941_23_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram154_run box19941_23_gram154_left_eq box19941_23_gram154_right_eq box19941_23_gram155_checked box19941_23_gram156_checked

def box19941_23_gram136 : Tree 12 := .split 0 0x0 1 11 (48814234817367) box19941_23_gram137 box19941_23_gram154
theorem box19941_23_gram136_checked : box19941_23_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram136_run box19941_23_gram136_left_eq box19941_23_gram136_right_eq box19941_23_gram137_checked box19941_23_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
