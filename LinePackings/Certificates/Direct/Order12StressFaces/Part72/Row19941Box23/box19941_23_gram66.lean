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
private def box19941_23_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram65_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731))).map Grid.toRows)
private def box19941_23_gram66_run0 : Option (Grid 12) := box19941_23_gram66_run0Rows.map Grid.ofRows
private theorem box19941_23_gram66_run0_eq : (box19941_23_gram65_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731)) = box19941_23_gram66_run0 := by decide +kernel

private theorem box19941_23_gram66_run : box19941_23_gram65_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731) = box19941_23_gram66_run0 :=
  box19941_23_gram66_run0_eq

private def box19941_23_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram66_run0 0 0 4 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram66_left : Option (Grid 12) := box19941_23_gram66_leftRows.map Grid.ofRows
private theorem box19941_23_gram66_left_eq : splitChild? row19941Orientation.signs box19941_23_gram66_run0 0 0 4 11 (48814234817367) false = box19941_23_gram66_left := by decide +kernel

private def box19941_23_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram66_run0 0 0 4 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram66_right : Option (Grid 12) := box19941_23_gram66_rightRows.map Grid.ofRows
private theorem box19941_23_gram66_right_eq : splitChild? row19941Orientation.signs box19941_23_gram66_run0 0 0 4 11 (48814234817367) true = box19941_23_gram66_right := by decide +kernel

private def box19941_23_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram66_left.bind (run row19941Orientation.signs 3 0x708171838173))).map Grid.toRows)
private def box19941_23_gram67_run0 : Option (Grid 12) := box19941_23_gram67_run0Rows.map Grid.ofRows
private theorem box19941_23_gram67_run0_eq : (box19941_23_gram66_left.bind (run row19941Orientation.signs 3 0x708171838173)) = box19941_23_gram67_run0 := by decide +kernel

private theorem box19941_23_gram67_run : box19941_23_gram66_left.bind (run row19941Orientation.signs 3 0x708171838173) = box19941_23_gram67_run0 :=
  box19941_23_gram67_run0_eq

private def box19941_23_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram67_run0 0 0 1 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram67_left : Option (Grid 12) := box19941_23_gram67_leftRows.map Grid.ofRows
private theorem box19941_23_gram67_left_eq : splitChild? row19941Orientation.signs box19941_23_gram67_run0 0 0 1 11 (60200440474820) false = box19941_23_gram67_left := by decide +kernel

private def box19941_23_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram67_run0 0 0 1 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram67_right : Option (Grid 12) := box19941_23_gram67_rightRows.map Grid.ofRows
private theorem box19941_23_gram67_right_eq : splitChild? row19941Orientation.signs box19941_23_gram67_run0 0 0 1 11 (60200440474820) true = box19941_23_gram67_right := by decide +kernel

private def box19941_23_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram67_left.bind (run row19941Orientation.signs 9 0x21303210215321303210215353b1b731b031))).map Grid.toRows)
private def box19941_23_gram68_run0 : Option (Grid 12) := box19941_23_gram68_run0Rows.map Grid.ofRows
private theorem box19941_23_gram68_run0_eq : (box19941_23_gram67_left.bind (run row19941Orientation.signs 9 0x21303210215321303210215353b1b731b031)) = box19941_23_gram68_run0 := by decide +kernel

private theorem box19941_23_gram68_run : box19941_23_gram67_left.bind (run row19941Orientation.signs 9 0x21303210215321303210215353b1b731b031) = box19941_23_gram68_run0 :=
  box19941_23_gram68_run0_eq

private def box19941_23_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram68_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram68_left : Option (Grid 12) := box19941_23_gram68_leftRows.map Grid.ofRows
private theorem box19941_23_gram68_left_eq : splitChild? row19941Orientation.signs box19941_23_gram68_run0 0 0 4 11 (37428029159914) false = box19941_23_gram68_left := by decide +kernel

private def box19941_23_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram68_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram68_right : Option (Grid 12) := box19941_23_gram68_rightRows.map Grid.ofRows
private theorem box19941_23_gram68_right_eq : splitChild? row19941Orientation.signs box19941_23_gram68_run0 0 0 4 11 (37428029159914) true = box19941_23_gram68_right := by decide +kernel

private def box19941_23_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram68_left.bind (run row19941Orientation.signs 32 0x40b1b67184b0b07340b1b341703143ba718387b381b3b341612043bab341a3412130321043baa1b460b4b0732153b652605243b1b671b251b341502121303210))).map Grid.toRows)
private def box19941_23_gram69_run0 : Option (Grid 12) := box19941_23_gram69_run0Rows.map Grid.ofRows
private theorem box19941_23_gram69_run0_eq : (box19941_23_gram68_left.bind (run row19941Orientation.signs 32 0x40b1b67184b0b07340b1b341703143ba718387b381b3b341612043bab341a3412130321043baa1b460b4b0732153b652605243b1b671b251b341502121303210)) = box19941_23_gram69_run0 := by decide +kernel

private theorem box19941_23_gram69_run : box19941_23_gram68_left.bind (run row19941Orientation.signs 32 0x40b1b67184b0b07340b1b341703143ba718387b381b3b341612043bab341a3412130321043baa1b460b4b0732153b652605243b1b671b251b341502121303210) = box19941_23_gram69_run0 :=
  box19941_23_gram69_run0_eq

private def box19941_23_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram69_run0 0 0 3 11 (-147696381991026) false).map Grid.toRows)
private def box19941_23_gram69_left : Option (Grid 12) := box19941_23_gram69_leftRows.map Grid.ofRows
private theorem box19941_23_gram69_left_eq : splitChild? row19941Orientation.signs box19941_23_gram69_run0 0 0 3 11 (-147696381991026) false = box19941_23_gram69_left := by decide +kernel

private def box19941_23_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram69_run0 0 0 3 11 (-147696381991026) true).map Grid.toRows)
private def box19941_23_gram69_right : Option (Grid 12) := box19941_23_gram69_rightRows.map Grid.ofRows
private theorem box19941_23_gram69_right_eq : splitChild? row19941Orientation.signs box19941_23_gram69_run0 0 0 3 11 (-147696381991026) true = box19941_23_gram69_right := by decide +kernel

private def box19941_23_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram69_left.bind (run row19941Orientation.signs 28 0x809480a3906260526532a341923190314031502184b02130321093b860b49184a8b381b3a0b380b3b0732153a043a3b153b143b1a0b1b031))).map Grid.toRows)
private def box19941_23_gram70_run0 : Option (Grid 12) := box19941_23_gram70_run0Rows.map Grid.ofRows
private theorem box19941_23_gram70_run0_eq : (box19941_23_gram69_left.bind (run row19941Orientation.signs 28 0x809480a3906260526532a341923190314031502184b02130321093b860b49184a8b381b3a0b380b3b0732153a043a3b153b143b1a0b1b031)) = box19941_23_gram70_run0 := by decide +kernel

private theorem box19941_23_gram70_run : box19941_23_gram69_left.bind (run row19941Orientation.signs 28 0x809480a3906260526532a341923190314031502184b02130321093b860b49184a8b381b3a0b380b3b0732153a043a3b153b143b1a0b1b031) = box19941_23_gram70_run0 :=
  box19941_23_gram70_run0_eq

def box19941_23_gram70 : Tree 12 := .close 28 0x809480a3906260526532a341923190314031502184b02130321093b860b49184a8b381b3a0b380b3b0732153a043a3b153b143b1a0b1b031
private theorem box19941_23_gram70_checked : box19941_23_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram70_run (by decide +kernel)

private def box19941_23_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram69_right.bind (run row19941Orientation.signs 32 0x30b880949062923193b860b4b671b940612060b491849062b671923184b060b49184718381736052653264b163b150b140b1b67184b0612060b487b381b3b073))).map Grid.toRows)
private def box19941_23_gram71_run0 : Option (Grid 12) := box19941_23_gram71_run0Rows.map Grid.ofRows
private theorem box19941_23_gram71_run0_eq : (box19941_23_gram69_right.bind (run row19941Orientation.signs 32 0x30b880949062923193b860b4b671b940612060b491849062b671923184b060b49184718381736052653264b163b150b140b1b67184b0612060b487b381b3b073)) = box19941_23_gram71_run0 := by decide +kernel

private theorem box19941_23_gram71_run : box19941_23_gram69_right.bind (run row19941Orientation.signs 32 0x30b880949062923193b860b4b671b940612060b491849062b671923184b060b49184718381736052653264b163b150b140b1b67184b0612060b487b381b3b073) = box19941_23_gram71_run0 :=
  box19941_23_gram71_run0_eq

def box19941_23_gram71 : Tree 12 := .close 32 0x30b880949062923193b860b4b671b940612060b491849062b671923184b060b49184718381736052653264b163b150b140b1b67184b0612060b487b381b3b073
private theorem box19941_23_gram71_checked : box19941_23_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram71_run (by decide +kernel)

def box19941_23_gram69 : Tree 12 := .split 32 0x40b1b67184b0b07340b1b341703143ba718387b381b3b341612043bab341a3412130321043baa1b460b4b0732153b652605243b1b671b251b341502121303210 3 11 (-147696381991026) box19941_23_gram70 box19941_23_gram71
private theorem box19941_23_gram69_checked : box19941_23_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram69_run box19941_23_gram69_left_eq box19941_23_gram69_right_eq box19941_23_gram70_checked box19941_23_gram71_checked

private def box19941_23_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram68_right.bind (run row19941Orientation.signs 21 0x612060b4b671612060b4718340b1b671612087b381b3b073b3412153b652605243b1b251502121303210))).map Grid.toRows)
private def box19941_23_gram72_run0 : Option (Grid 12) := box19941_23_gram72_run0Rows.map Grid.ofRows
private theorem box19941_23_gram72_run0_eq : (box19941_23_gram68_right.bind (run row19941Orientation.signs 21 0x612060b4b671612060b4718340b1b671612087b381b3b073b3412153b652605243b1b251502121303210)) = box19941_23_gram72_run0 := by decide +kernel

private theorem box19941_23_gram72_run : box19941_23_gram68_right.bind (run row19941Orientation.signs 21 0x612060b4b671612060b4718340b1b671612087b381b3b073b3412153b652605243b1b251502121303210) = box19941_23_gram72_run0 :=
  box19941_23_gram72_run0_eq

private def box19941_23_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram72_run0 0 0 3 11 (-148135992621541) false).map Grid.toRows)
private def box19941_23_gram72_left : Option (Grid 12) := box19941_23_gram72_leftRows.map Grid.ofRows
private theorem box19941_23_gram72_left_eq : splitChild? row19941Orientation.signs box19941_23_gram72_run0 0 0 3 11 (-148135992621541) false = box19941_23_gram72_left := by decide +kernel

private def box19941_23_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram72_run0 0 0 3 11 (-148135992621541) true).map Grid.toRows)
private def box19941_23_gram72_right : Option (Grid 12) := box19941_23_gram72_rightRows.map Grid.ofRows
private theorem box19941_23_gram72_right_eq : splitChild? row19941Orientation.signs box19941_23_gram72_run0 0 0 3 11 (-148135992621541) true = box19941_23_gram72_right := by decide +kernel

private def box19941_23_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram72_left.bind (run row19941Orientation.signs 11 0x215353622130321063752153653275b163b153b1b731))).map Grid.toRows)
private def box19941_23_gram73_run0 : Option (Grid 12) := box19941_23_gram73_run0Rows.map Grid.ofRows
private theorem box19941_23_gram73_run0_eq : (box19941_23_gram72_left.bind (run row19941Orientation.signs 11 0x215353622130321063752153653275b163b153b1b731)) = box19941_23_gram73_run0 := by decide +kernel

private theorem box19941_23_gram73_run : box19941_23_gram72_left.bind (run row19941Orientation.signs 11 0x215353622130321063752153653275b163b153b1b731) = box19941_23_gram73_run0 :=
  box19941_23_gram73_run0_eq

def box19941_23_gram73 : Tree 12 := .close 11 0x215353622130321063752153653275b163b153b1b731
private theorem box19941_23_gram73_checked : box19941_23_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram73_run (by decide +kernel)

private def box19941_23_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram72_right.bind (run row19941Orientation.signs 28 0x813080949062923193b860b4b9409062b6719231612060b49184b67184b0612060b4718381736052653263b150b140b1b67187b381b3b073))).map Grid.toRows)
private def box19941_23_gram74_run0 : Option (Grid 12) := box19941_23_gram74_run0Rows.map Grid.ofRows
private theorem box19941_23_gram74_run0_eq : (box19941_23_gram72_right.bind (run row19941Orientation.signs 28 0x813080949062923193b860b4b9409062b6719231612060b49184b67184b0612060b4718381736052653263b150b140b1b67187b381b3b073)) = box19941_23_gram74_run0 := by decide +kernel

private theorem box19941_23_gram74_run : box19941_23_gram72_right.bind (run row19941Orientation.signs 28 0x813080949062923193b860b4b9409062b6719231612060b49184b67184b0612060b4718381736052653263b150b140b1b67187b381b3b073) = box19941_23_gram74_run0 :=
  box19941_23_gram74_run0_eq

def box19941_23_gram74 : Tree 12 := .close 28 0x813080949062923193b860b4b9409062b6719231612060b49184b67184b0612060b4718381736052653263b150b140b1b67187b381b3b073
private theorem box19941_23_gram74_checked : box19941_23_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram72_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram74_run (by decide +kernel)

def box19941_23_gram72 : Tree 12 := .split 21 0x612060b4b671612060b4718340b1b671612087b381b3b073b3412153b652605243b1b251502121303210 3 11 (-148135992621541) box19941_23_gram73 box19941_23_gram74
private theorem box19941_23_gram72_checked : box19941_23_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram72_run box19941_23_gram72_left_eq box19941_23_gram72_right_eq box19941_23_gram73_checked box19941_23_gram74_checked

def box19941_23_gram68 : Tree 12 := .split 9 0x21303210215321303210215353b1b731b031 4 11 (37428029159914) box19941_23_gram69 box19941_23_gram72
private theorem box19941_23_gram68_checked : box19941_23_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram67_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram68_run box19941_23_gram68_left_eq box19941_23_gram68_right_eq box19941_23_gram69_checked box19941_23_gram72_checked

private def box19941_23_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram67_right.bind (run row19941Orientation.signs 11 0x205150312130321021535362653221303210215353b1))).map Grid.toRows)
private def box19941_23_gram75_run0 : Option (Grid 12) := box19941_23_gram75_run0Rows.map Grid.ofRows
private theorem box19941_23_gram75_run0_eq : (box19941_23_gram67_right.bind (run row19941Orientation.signs 11 0x205150312130321021535362653221303210215353b1)) = box19941_23_gram75_run0 := by decide +kernel

private theorem box19941_23_gram75_run : box19941_23_gram67_right.bind (run row19941Orientation.signs 11 0x205150312130321021535362653221303210215353b1) = box19941_23_gram75_run0 :=
  box19941_23_gram75_run0_eq

def box19941_23_gram75 : Tree 12 := .close 11 0x205150312130321021535362653221303210215353b1
private theorem box19941_23_gram75_checked : box19941_23_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram75_run (by decide +kernel)

def box19941_23_gram67 : Tree 12 := .split 3 0x708171838173 1 11 (60200440474820) box19941_23_gram68 box19941_23_gram75
private theorem box19941_23_gram67_checked : box19941_23_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram67_run box19941_23_gram67_left_eq box19941_23_gram67_right_eq box19941_23_gram68_checked box19941_23_gram75_checked

private def box19941_23_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram66_right.bind (run row19941Orientation.signs 3 0x703171baa1b4))).map Grid.toRows)
private def box19941_23_gram76_run0 : Option (Grid 12) := box19941_23_gram76_run0Rows.map Grid.ofRows
private theorem box19941_23_gram76_run0_eq : (box19941_23_gram66_right.bind (run row19941Orientation.signs 3 0x703171baa1b4)) = box19941_23_gram76_run0 := by decide +kernel

private theorem box19941_23_gram76_run : box19941_23_gram66_right.bind (run row19941Orientation.signs 3 0x703171baa1b4) = box19941_23_gram76_run0 :=
  box19941_23_gram76_run0_eq

private def box19941_23_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram76_run0 0 0 1 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram76_left : Option (Grid 12) := box19941_23_gram76_leftRows.map Grid.ofRows
private theorem box19941_23_gram76_left_eq : splitChild? row19941Orientation.signs box19941_23_gram76_run0 0 0 1 11 (60200440474820) false = box19941_23_gram76_left := by decide +kernel

private def box19941_23_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram76_run0 0 0 1 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram76_right : Option (Grid 12) := box19941_23_gram76_rightRows.map Grid.ofRows
private theorem box19941_23_gram76_right_eq : splitChild? row19941Orientation.signs box19941_23_gram76_run0 0 0 1 11 (60200440474820) true = box19941_23_gram76_right := by decide +kernel

private def box19941_23_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram76_left.bind (run row19941Orientation.signs 32 0x60b421536052b6715021213032106152653263702130321060b42153b671615260526532502163702130321060b42153b67121306120321060b421536052b671502121306120321060b495a42153605240b1b6717031502121306120321074ba71baa1b4b0732153b652a5b154b153b1b251b731b031))).map Grid.toRows)
private def box19941_23_gram77_run0 : Option (Grid 12) := box19941_23_gram77_run0Rows.map Grid.ofRows
private theorem box19941_23_gram77_run0_eq : (box19941_23_gram76_left.bind (run row19941Orientation.signs 32 0x60b421536052b6715021213032106152653263702130321060b42153b671615260526532502163702130321060b42153b67121306120321060b421536052b671502121306120321060b495a42153605240b1b6717031502121306120321074ba71baa1b4b0732153b652a5b154b153b1b251b731b031)) = box19941_23_gram77_run0 := by decide +kernel

private def box19941_23_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram77_run0.bind (run row19941Orientation.signs 27 0x60b421536052b6715021213032106152653263702130321060b42153b671615260526532502163702130321060b42153b67121306120))).map Grid.toRows)
private def box19941_23_gram77_run32 : Option (Grid 12) := box19941_23_gram77_run32Rows.map Grid.ofRows
private theorem box19941_23_gram77_run32_eq : (box19941_23_gram77_run0.bind (run row19941Orientation.signs 27 0x60b421536052b6715021213032106152653263702130321060b42153b671615260526532502163702130321060b42153b67121306120)) = box19941_23_gram77_run32 := by decide +kernel

private theorem box19941_23_gram77_run : box19941_23_gram76_left.bind (run row19941Orientation.signs 59 0x60b421536052b6715021213032106152653263702130321060b42153b671615260526532502163702130321060b42153b67121306120321060b421536052b671502121306120321060b495a42153605240b1b6717031502121306120321074ba71baa1b4b0732153b652a5b154b153b1b251b731b031) = box19941_23_gram77_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x60b421536052b6715021213032106152653263702130321060b42153b671615260526532502163702130321060b42153b67121306120321060b421536052b671502121306120321060b495a42153605240b1b6717031502121306120321074ba71baa1b4b0732153b652a5b154b153b1b251b731b031 box19941_23_gram77_run0_eq (box19941_23_gram77_run32_eq)

private def box19941_23_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram77_run32 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram77_left : Option (Grid 12) := box19941_23_gram77_leftRows.map Grid.ofRows
private theorem box19941_23_gram77_left_eq : splitChild? row19941Orientation.signs box19941_23_gram77_run32 0 0 4 11 (60200440474820) false = box19941_23_gram77_left := by decide +kernel

private def box19941_23_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram77_run32 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram77_right : Option (Grid 12) := box19941_23_gram77_rightRows.map Grid.ofRows
private theorem box19941_23_gram77_right_eq : splitChild? row19941Orientation.signs box19941_23_gram77_run32 0 0 4 11 (60200440474820) true = box19941_23_gram77_right := by decide +kernel

private def box19941_23_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram77_left.bind (run row19941Orientation.signs 32 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b5976595749764215353626152653264b1b6716371726175312130321061b421535362b6526152653264b1b671b25163702130321021b5b26561b460b46152653264b1b671637060b461526532b671637060b49184b65261526052653275b174b1b6717031502184b063702130321075ba71baa5b4a1b460b4215361526052653254b140b1b2515021637021303210))).map Grid.toRows)
private def box19941_23_gram78_run0 : Option (Grid 12) := box19941_23_gram78_run0Rows.map Grid.ofRows
private theorem box19941_23_gram78_run0_eq : (box19941_23_gram77_left.bind (run row19941Orientation.signs 32 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b5976595749764215353626152653264b1b6716371726175312130321061b421535362b6526152653264b1b671b25163702130321021b5b26561b460b46152653264b1b671637060b461526532b671637060b49184b65261526052653275b174b1b6717031502184b063702130321075ba71baa5b4a1b460b4215361526052653254b140b1b2515021637021303210)) = box19941_23_gram78_run0 := by decide +kernel

private def box19941_23_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram78_run0.bind (run row19941Orientation.signs 32 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b5976595749764215353626152653264b1b6716371726175312130321061b421535362b6526152653264b1b671b25163702130321021b5b26561b460b46152653264b1b671637060b461526532b671))).map Grid.toRows)
private def box19941_23_gram78_run32 : Option (Grid 12) := box19941_23_gram78_run32Rows.map Grid.ofRows
private theorem box19941_23_gram78_run32_eq : (box19941_23_gram78_run0.bind (run row19941Orientation.signs 32 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b5976595749764215353626152653264b1b6716371726175312130321061b421535362b6526152653264b1b671b25163702130321021b5b26561b460b46152653264b1b671637060b461526532b671)) = box19941_23_gram78_run32 := by decide +kernel

private def box19941_23_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram78_run32.bind (run row19941Orientation.signs 32 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b59765957497642153536261526532))).map Grid.toRows)
private def box19941_23_gram78_run64 : Option (Grid 12) := box19941_23_gram78_run64Rows.map Grid.ofRows
private theorem box19941_23_gram78_run64_eq : (box19941_23_gram78_run32.bind (run row19941Orientation.signs 32 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b59765957497642153536261526532)) = box19941_23_gram78_run64 := by decide +kernel

private def box19941_23_gram78_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram78_run64.bind (run row19941Orientation.signs 8 0x931093b8917490749162906261526052))).map Grid.toRows)
private def box19941_23_gram78_run96 : Option (Grid 12) := box19941_23_gram78_run96Rows.map Grid.ofRows
private theorem box19941_23_gram78_run96_eq : (box19941_23_gram78_run64.bind (run row19941Orientation.signs 8 0x931093b8917490749162906261526052)) = box19941_23_gram78_run96 := by decide +kernel

private theorem box19941_23_gram78_run : box19941_23_gram77_left.bind (run row19941Orientation.signs 104 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b5976595749764215353626152653264b1b6716371726175312130321061b421535362b6526152653264b1b671b25163702130321021b5b26561b460b46152653264b1b671637060b461526532b671637060b49184b65261526052653275b174b1b6717031502184b063702130321075ba71baa5b4a1b460b4215361526052653254b140b1b2515021637021303210) = box19941_23_gram78_run96 :=
  run_from_eq row19941Orientation.signs 32 72 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b5976595749764215353626152653264b1b6716371726175312130321061b421535362b6526152653264b1b671b25163702130321021b5b26561b460b46152653264b1b671637060b461526532b671637060b49184b65261526052653275b174b1b6717031502184b063702130321075ba71baa5b4a1b460b4215361526052653254b140b1b2515021637021303210 box19941_23_gram78_run0_eq (run_from_eq row19941Orientation.signs 32 40 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b5976595749764215353626152653264b1b6716371726175312130321061b421535362b6526152653264b1b671b25163702130321021b5b26561b460b46152653264b1b671637060b461526532b671 box19941_23_gram78_run32_eq (run_from_eq row19941Orientation.signs 32 8 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b59765957497642153536261526532 box19941_23_gram78_run64_eq (box19941_23_gram78_run96_eq)))

def box19941_23_gram78 : Tree 12 := .close 104 0x931093b891749074916290626152605265326371b961976192616051503150212130321061b491a492749174a9642153536261526532a6b1b6a1b6716371321042b5976595749764215353626152653264b1b6716371726175312130321061b421535362b6526152653264b1b671b25163702130321021b5b26561b460b46152653264b1b671637060b461526532b671637060b49184b65261526052653275b174b1b6717031502184b063702130321075ba71baa5b4a1b460b4215361526052653254b140b1b2515021637021303210
private theorem box19941_23_gram78_checked : box19941_23_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram78_run (by decide +kernel)

private def box19941_23_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram77_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_23_gram79_run0 : Option (Grid 12) := box19941_23_gram79_run0Rows.map Grid.ofRows
private theorem box19941_23_gram79_run0_eq : (box19941_23_gram77_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_23_gram79_run0 := by decide +kernel

private theorem box19941_23_gram79_run : box19941_23_gram77_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_23_gram79_run0 :=
  box19941_23_gram79_run0_eq

def box19941_23_gram79 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_23_gram79_checked : box19941_23_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram79_run (by decide +kernel)

def box19941_23_gram77 : Tree 12 := .split 59 0x60b421536052b6715021213032106152653263702130321060b42153b671615260526532502163702130321060b42153b67121306120321060b421536052b671502121306120321060b495a42153605240b1b6717031502121306120321074ba71baa1b4b0732153b652a5b154b153b1b251b731b031 4 11 (60200440474820) box19941_23_gram78 box19941_23_gram79
private theorem box19941_23_gram77_checked : box19941_23_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram77_run box19941_23_gram77_left_eq box19941_23_gram77_right_eq box19941_23_gram78_checked box19941_23_gram79_checked

private def box19941_23_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram76_right.bind (run row19941Orientation.signs 11 0x205150312130321021535362653221303210215353b1))).map Grid.toRows)
private def box19941_23_gram80_run0 : Option (Grid 12) := box19941_23_gram80_run0Rows.map Grid.ofRows
private theorem box19941_23_gram80_run0_eq : (box19941_23_gram76_right.bind (run row19941Orientation.signs 11 0x205150312130321021535362653221303210215353b1)) = box19941_23_gram80_run0 := by decide +kernel

private theorem box19941_23_gram80_run : box19941_23_gram76_right.bind (run row19941Orientation.signs 11 0x205150312130321021535362653221303210215353b1) = box19941_23_gram80_run0 :=
  box19941_23_gram80_run0_eq

def box19941_23_gram80 : Tree 12 := .close 11 0x205150312130321021535362653221303210215353b1
private theorem box19941_23_gram80_checked : box19941_23_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram76_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram80_run (by decide +kernel)

def box19941_23_gram76 : Tree 12 := .split 3 0x703171baa1b4 1 11 (60200440474820) box19941_23_gram77 box19941_23_gram80
private theorem box19941_23_gram76_checked : box19941_23_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram76_run box19941_23_gram76_left_eq box19941_23_gram76_right_eq box19941_23_gram77_checked box19941_23_gram80_checked

def box19941_23_gram66 : Tree 12 := .split 5 0x708193b887b381b3b731 4 11 (48814234817367) box19941_23_gram67 box19941_23_gram76
theorem box19941_23_gram66_checked : box19941_23_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram65_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram66_run box19941_23_gram66_left_eq box19941_23_gram66_right_eq box19941_23_gram67_checked box19941_23_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
