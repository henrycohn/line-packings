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
private theorem box19941_23_gram37_run : box19941_23_gram36_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram36_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram36_left

private def box19941_23_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram36_left 0 0 3 11 (-128517674419538) false).map Grid.toRows)
private def box19941_23_gram37_left : Option (Grid 12) := box19941_23_gram37_leftRows.map Grid.ofRows
private theorem box19941_23_gram37_left_eq : splitChild? row19941Orientation.signs box19941_23_gram36_left 0 0 3 11 (-128517674419538) false = box19941_23_gram37_left := by decide +kernel

private def box19941_23_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram36_left 0 0 3 11 (-128517674419538) true).map Grid.toRows)
private def box19941_23_gram37_right : Option (Grid 12) := box19941_23_gram37_rightRows.map Grid.ofRows
private theorem box19941_23_gram37_right_eq : splitChild? row19941Orientation.signs box19941_23_gram36_left 0 0 3 11 (-128517674419538) true = box19941_23_gram37_right := by decide +kernel

private def box19941_23_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram37_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731))).map Grid.toRows)
private def box19941_23_gram38_run0 : Option (Grid 12) := box19941_23_gram38_run0Rows.map Grid.ofRows
private theorem box19941_23_gram38_run0_eq : (box19941_23_gram37_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731)) = box19941_23_gram38_run0 := by decide +kernel

private theorem box19941_23_gram38_run : box19941_23_gram37_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731) = box19941_23_gram38_run0 :=
  box19941_23_gram38_run0_eq

private def box19941_23_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram38_run0 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram38_left : Option (Grid 12) := box19941_23_gram38_leftRows.map Grid.ofRows
private theorem box19941_23_gram38_left_eq : splitChild? row19941Orientation.signs box19941_23_gram38_run0 0 0 1 11 (37428029159914) false = box19941_23_gram38_left := by decide +kernel

private def box19941_23_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram38_run0 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram38_right : Option (Grid 12) := box19941_23_gram38_rightRows.map Grid.ofRows
private theorem box19941_23_gram38_right_eq : splitChild? row19941Orientation.signs box19941_23_gram38_run0 0 0 1 11 (37428029159914) true = box19941_23_gram38_right := by decide +kernel

private def box19941_23_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram38_left.bind (run row19941Orientation.signs 15 0xb67161b0615381b34253b65254b143b142b140b1b671b251b731b03181b0))).map Grid.toRows)
private def box19941_23_gram39_run0 : Option (Grid 12) := box19941_23_gram39_run0Rows.map Grid.ofRows
private theorem box19941_23_gram39_run0_eq : (box19941_23_gram38_left.bind (run row19941Orientation.signs 15 0xb67161b0615381b34253b65254b143b142b140b1b671b251b731b03181b0)) = box19941_23_gram39_run0 := by decide +kernel

private theorem box19941_23_gram39_run : box19941_23_gram38_left.bind (run row19941Orientation.signs 15 0xb67161b0615381b34253b65254b143b142b140b1b671b251b731b03181b0) = box19941_23_gram39_run0 :=
  box19941_23_gram39_run0_eq

private def box19941_23_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram39_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram39_left : Option (Grid 12) := box19941_23_gram39_leftRows.map Grid.ofRows
private theorem box19941_23_gram39_left_eq : splitChild? row19941Orientation.signs box19941_23_gram39_run0 0 0 4 11 (37428029159914) false = box19941_23_gram39_left := by decide +kernel

private def box19941_23_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram39_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram39_right : Option (Grid 12) := box19941_23_gram39_rightRows.map Grid.ofRows
private theorem box19941_23_gram39_right_eq : splitChild? row19941Orientation.signs box19941_23_gram39_run0 0 0 4 11 (37428029159914) true = box19941_23_gram39_right := by decide +kernel

private def box19941_23_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram39_left.bind (run row19941Orientation.signs 30 0x409390626052653263b1503193b86094b943924390439062605260b15341903154ba93b8a5b461b450b4918484b3b943924354b143b142b140b164b0))).map Grid.toRows)
private def box19941_23_gram40_run0 : Option (Grid 12) := box19941_23_gram40_run0Rows.map Grid.ofRows
private theorem box19941_23_gram40_run0_eq : (box19941_23_gram39_left.bind (run row19941Orientation.signs 30 0x409390626052653263b1503193b86094b943924390439062605260b15341903154ba93b8a5b461b450b4918484b3b943924354b143b142b140b164b0)) = box19941_23_gram40_run0 := by decide +kernel

private theorem box19941_23_gram40_run : box19941_23_gram39_left.bind (run row19941Orientation.signs 30 0x409390626052653263b1503193b86094b943924390439062605260b15341903154ba93b8a5b461b450b4918484b3b943924354b143b142b140b164b0) = box19941_23_gram40_run0 :=
  box19941_23_gram40_run0_eq

def box19941_23_gram40 : Tree 12 := .close 30 0x409390626052653263b1503193b86094b943924390439062605260b15341903154ba93b8a5b461b450b4918484b3b943924354b143b142b140b164b0
private theorem box19941_23_gram40_checked : box19941_23_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram39_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram40_run (by decide +kernel)

private def box19941_23_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram39_right.bind (run row19941Orientation.signs 23 0x84908430809490626094924390439062903164b093b8b9439243605293b850b4918484b34253b94354b143b184b0))).map Grid.toRows)
private def box19941_23_gram41_run0 : Option (Grid 12) := box19941_23_gram41_run0Rows.map Grid.ofRows
private theorem box19941_23_gram41_run0_eq : (box19941_23_gram39_right.bind (run row19941Orientation.signs 23 0x84908430809490626094924390439062903164b093b8b9439243605293b850b4918484b34253b94354b143b184b0)) = box19941_23_gram41_run0 := by decide +kernel

private theorem box19941_23_gram41_run : box19941_23_gram39_right.bind (run row19941Orientation.signs 23 0x84908430809490626094924390439062903164b093b8b9439243605293b850b4918484b34253b94354b143b184b0) = box19941_23_gram41_run0 :=
  box19941_23_gram41_run0_eq

def box19941_23_gram41 : Tree 12 := .close 23 0x84908430809490626094924390439062903164b093b8b9439243605293b850b4918484b34253b94354b143b184b0
private theorem box19941_23_gram41_checked : box19941_23_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram39_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram41_run (by decide +kernel)

def box19941_23_gram39 : Tree 12 := .split 15 0xb67161b0615381b34253b65254b143b142b140b1b671b251b731b03181b0 4 11 (37428029159914) box19941_23_gram40 box19941_23_gram41
private theorem box19941_23_gram39_checked : box19941_23_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram39_run box19941_23_gram39_left_eq box19941_23_gram39_right_eq box19941_23_gram40_checked box19941_23_gram41_checked

private def box19941_23_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram38_right.bind (run row19941Orientation.signs 32 0xb064b05450626052653260b150b140b1b051b680635061b48694506264b160b161b0b68061b4869460526532635184b064b061b0b68060b48694b65260526532b6716351b251803164b061b02130321060b481b321536052653250b1b6716571534184b064b081b061b050b484b354b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram42_run0 : Option (Grid 12) := box19941_23_gram42_run0Rows.map Grid.ofRows
private theorem box19941_23_gram42_run0_eq : (box19941_23_gram38_right.bind (run row19941Orientation.signs 32 0xb064b05450626052653260b150b140b1b051b680635061b48694506264b160b161b0b68061b4869460526532635184b064b061b0b68060b48694b65260526532b6716351b251803164b061b02130321060b481b321536052653250b1b6716571534184b064b081b061b050b484b354b143b140b1b671b731b031)) = box19941_23_gram42_run0 := by decide +kernel

private def box19941_23_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram42_run0.bind (run row19941Orientation.signs 29 0xb064b05450626052653260b150b140b1b051b680635061b48694506264b160b161b0b68061b4869460526532635184b064b061b0b68060b48694))).map Grid.toRows)
private def box19941_23_gram42_run32 : Option (Grid 12) := box19941_23_gram42_run32Rows.map Grid.ofRows
private theorem box19941_23_gram42_run32_eq : (box19941_23_gram42_run0.bind (run row19941Orientation.signs 29 0xb064b05450626052653260b150b140b1b051b680635061b48694506264b160b161b0b68061b4869460526532635184b064b061b0b68060b48694)) = box19941_23_gram42_run32 := by decide +kernel

private theorem box19941_23_gram42_run : box19941_23_gram38_right.bind (run row19941Orientation.signs 61 0xb064b05450626052653260b150b140b1b051b680635061b48694506264b160b161b0b68061b4869460526532635184b064b061b0b68060b48694b65260526532b6716351b251803164b061b02130321060b481b321536052653250b1b6716571534184b064b081b061b050b484b354b143b140b1b671b731b031) = box19941_23_gram42_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb064b05450626052653260b150b140b1b051b680635061b48694506264b160b161b0b68061b4869460526532635184b064b061b0b68060b48694b65260526532b6716351b251803164b061b02130321060b481b321536052653250b1b6716571534184b064b081b061b050b484b354b143b140b1b671b731b031 box19941_23_gram42_run0_eq (box19941_23_gram42_run32_eq)

def box19941_23_gram42 : Tree 12 := .close 61 0xb064b05450626052653260b150b140b1b051b680635061b48694506264b160b161b0b68061b4869460526532635184b064b061b0b68060b48694b65260526532b6716351b251803164b061b02130321060b481b321536052653250b1b6716571534184b064b081b061b050b484b354b143b140b1b671b731b031
private theorem box19941_23_gram42_checked : box19941_23_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram38_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram42_run (by decide +kernel)

def box19941_23_gram38 : Tree 12 := .split 8 0x431040b1b031b073708393b887b3b731 1 11 (37428029159914) box19941_23_gram39 box19941_23_gram42
private theorem box19941_23_gram38_checked : box19941_23_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram38_run box19941_23_gram38_left_eq box19941_23_gram38_right_eq box19941_23_gram39_checked box19941_23_gram42_checked

private def box19941_23_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram37_right.bind (run row19941Orientation.signs 4 0x81b0431040b1b031))).map Grid.toRows)
private def box19941_23_gram43_run0 : Option (Grid 12) := box19941_23_gram43_run0Rows.map Grid.ofRows
private theorem box19941_23_gram43_run0_eq : (box19941_23_gram37_right.bind (run row19941Orientation.signs 4 0x81b0431040b1b031)) = box19941_23_gram43_run0 := by decide +kernel

private theorem box19941_23_gram43_run : box19941_23_gram37_right.bind (run row19941Orientation.signs 4 0x81b0431040b1b031) = box19941_23_gram43_run0 :=
  box19941_23_gram43_run0_eq

private def box19941_23_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram43_run0 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram43_left : Option (Grid 12) := box19941_23_gram43_leftRows.map Grid.ofRows
private theorem box19941_23_gram43_left_eq : splitChild? row19941Orientation.signs box19941_23_gram43_run0 0 0 1 11 (37428029159914) false = box19941_23_gram43_left := by decide +kernel

private def box19941_23_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram43_run0 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram43_right : Option (Grid 12) := box19941_23_gram43_rightRows.map Grid.ofRows
private theorem box19941_23_gram43_right_eq : splitChild? row19941Orientation.signs box19941_23_gram43_run0 0 0 1 11 (37428029159914) true = box19941_23_gram43_right := by decide +kernel

private def box19941_23_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram43_left.bind (run row19941Orientation.signs 18 0xb6526052b671657161b06120b21050b4938484b381b3605254b143b150b140b1b731b031))).map Grid.toRows)
private def box19941_23_gram44_run0 : Option (Grid 12) := box19941_23_gram44_run0Rows.map Grid.ofRows
private theorem box19941_23_gram44_run0_eq : (box19941_23_gram43_left.bind (run row19941Orientation.signs 18 0xb6526052b671657161b06120b21050b4938484b381b3605254b143b150b140b1b731b031)) = box19941_23_gram44_run0 := by decide +kernel

private theorem box19941_23_gram44_run : box19941_23_gram43_left.bind (run row19941Orientation.signs 18 0xb6526052b671657161b06120b21050b4938484b381b3605254b143b150b140b1b731b031) = box19941_23_gram44_run0 :=
  box19941_23_gram44_run0_eq

private def box19941_23_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram44_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram44_left : Option (Grid 12) := box19941_23_gram44_leftRows.map Grid.ofRows
private theorem box19941_23_gram44_left_eq : splitChild? row19941Orientation.signs box19941_23_gram44_run0 0 0 4 11 (37428029159914) false = box19941_23_gram44_left := by decide +kernel

private def box19941_23_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram44_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram44_right : Option (Grid 12) := box19941_23_gram44_rightRows.map Grid.ofRows
private theorem box19941_23_gram44_right_eq : splitChild? row19941Orientation.signs box19941_23_gram44_run0 0 0 4 11 (37428029159914) true = box19941_23_gram44_right := by decide +kernel

private def box19941_23_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram44_left.bind (run row19941Orientation.signs 26 0x209660949243904390626052653260329031503164b06320321093b891b42153b94392439143534154ba93b8b94343b142b140b1))).map Grid.toRows)
private def box19941_23_gram45_run0 : Option (Grid 12) := box19941_23_gram45_run0Rows.map Grid.ofRows
private theorem box19941_23_gram45_run0_eq : (box19941_23_gram44_left.bind (run row19941Orientation.signs 26 0x209660949243904390626052653260329031503164b06320321093b891b42153b94392439143534154ba93b8b94343b142b140b1)) = box19941_23_gram45_run0 := by decide +kernel

private theorem box19941_23_gram45_run : box19941_23_gram44_left.bind (run row19941Orientation.signs 26 0x209660949243904390626052653260329031503164b06320321093b891b42153b94392439143534154ba93b8b94343b142b140b1) = box19941_23_gram45_run0 :=
  box19941_23_gram45_run0_eq

def box19941_23_gram45 : Tree 12 := .close 26 0x209660949243904390626052653260329031503164b06320321093b891b42153b94392439143534154ba93b8b94343b142b140b1
private theorem box19941_23_gram45_checked : box19941_23_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram45_run (by decide +kernel)

private def box19941_23_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram44_right.bind (run row19941Orientation.signs 30 0x4093906293b86094b943924390439062903164b093b8b943924360526532603263b1534161b0321050b49384918484b3425354b143b142b1b67161b0))).map Grid.toRows)
private def box19941_23_gram46_run0 : Option (Grid 12) := box19941_23_gram46_run0Rows.map Grid.ofRows
private theorem box19941_23_gram46_run0_eq : (box19941_23_gram44_right.bind (run row19941Orientation.signs 30 0x4093906293b86094b943924390439062903164b093b8b943924360526532603263b1534161b0321050b49384918484b3425354b143b142b1b67161b0)) = box19941_23_gram46_run0 := by decide +kernel

private theorem box19941_23_gram46_run : box19941_23_gram44_right.bind (run row19941Orientation.signs 30 0x4093906293b86094b943924390439062903164b093b8b943924360526532603263b1534161b0321050b49384918484b3425354b143b142b1b67161b0) = box19941_23_gram46_run0 :=
  box19941_23_gram46_run0_eq

def box19941_23_gram46 : Tree 12 := .close 30 0x4093906293b86094b943924390439062903164b093b8b943924360526532603263b1534161b0321050b49384918484b3425354b143b142b1b67161b0
private theorem box19941_23_gram46_checked : box19941_23_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram44_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram46_run (by decide +kernel)

def box19941_23_gram44 : Tree 12 := .split 18 0xb6526052b671657161b06120b21050b4938484b381b3605254b143b150b140b1b731b031 4 11 (37428029159914) box19941_23_gram45 box19941_23_gram46
private theorem box19941_23_gram44_checked : box19941_23_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram43_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram44_run box19941_23_gram44_left_eq box19941_23_gram44_right_eq box19941_23_gram45_checked box19941_23_gram46_checked

private def box19941_23_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram43_right.bind (run row19941Orientation.signs 32 0x9064645390436043536290626052653264b163b160b1b631903161b0b640634093b891846153b9439243b652605265326032b671635184b064b061b0b2103210938484b3425321536052653250b1b67143515341803184b061b0652050b481b354b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_23_gram47_run0 : Option (Grid 12) := box19941_23_gram47_run0Rows.map Grid.ofRows
private theorem box19941_23_gram47_run0_eq : (box19941_23_gram43_right.bind (run row19941Orientation.signs 32 0x9064645390436043536290626052653264b163b160b1b631903161b0b640634093b891846153b9439243b652605265326032b671635184b064b061b0b2103210938484b3425321536052653250b1b67143515341803184b061b0652050b481b354b143b140b1b671b051b731b031)) = box19941_23_gram47_run0 := by decide +kernel

private def box19941_23_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram47_run0.bind (run row19941Orientation.signs 23 0x9064645390436043536290626052653264b163b160b1b631903161b0b640634093b891846153b9439243b6526052))).map Grid.toRows)
private def box19941_23_gram47_run32 : Option (Grid 12) := box19941_23_gram47_run32Rows.map Grid.ofRows
private theorem box19941_23_gram47_run32_eq : (box19941_23_gram47_run0.bind (run row19941Orientation.signs 23 0x9064645390436043536290626052653264b163b160b1b631903161b0b640634093b891846153b9439243b6526052)) = box19941_23_gram47_run32 := by decide +kernel

private theorem box19941_23_gram47_run : box19941_23_gram43_right.bind (run row19941Orientation.signs 55 0x9064645390436043536290626052653264b163b160b1b631903161b0b640634093b891846153b9439243b652605265326032b671635184b064b061b0b2103210938484b3425321536052653250b1b67143515341803184b061b0652050b481b354b143b140b1b671b051b731b031) = box19941_23_gram47_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x9064645390436043536290626052653264b163b160b1b631903161b0b640634093b891846153b9439243b652605265326032b671635184b064b061b0b2103210938484b3425321536052653250b1b67143515341803184b061b0652050b481b354b143b140b1b671b051b731b031 box19941_23_gram47_run0_eq (box19941_23_gram47_run32_eq)

def box19941_23_gram47 : Tree 12 := .close 55 0x9064645390436043536290626052653264b163b160b1b631903161b0b640634093b891846153b9439243b652605265326032b671635184b064b061b0b2103210938484b3425321536052653250b1b67143515341803184b061b0652050b481b354b143b140b1b671b051b731b031
private theorem box19941_23_gram47_checked : box19941_23_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram43_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram47_run (by decide +kernel)

def box19941_23_gram43 : Tree 12 := .split 4 0x81b0431040b1b031 1 11 (37428029159914) box19941_23_gram44 box19941_23_gram47
private theorem box19941_23_gram43_checked : box19941_23_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram43_run box19941_23_gram43_left_eq box19941_23_gram43_right_eq box19941_23_gram44_checked box19941_23_gram47_checked

def box19941_23_gram37 : Tree 12 := .split 0 0x0 3 11 (-128517674419538) box19941_23_gram38 box19941_23_gram43
theorem box19941_23_gram37_checked : box19941_23_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram36_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram37_run box19941_23_gram37_left_eq box19941_23_gram37_right_eq box19941_23_gram38_checked box19941_23_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
