module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram66_left.bind (run row19941Orientation.signs 3 0x718387b381b3))).map Grid.toRows)
private def box19941_30_gram67_run0 : Option (Grid 12) := box19941_30_gram67_run0Rows.map Grid.ofRows
private theorem box19941_30_gram67_run0_eq : (box19941_30_gram66_left.bind (run row19941Orientation.signs 3 0x718387b381b3)) = box19941_30_gram67_run0 := by decide +kernel

private theorem box19941_30_gram67_run : box19941_30_gram66_left.bind (run row19941Orientation.signs 3 0x718387b381b3) = box19941_30_gram67_run0 :=
  box19941_30_gram67_run0_eq

private def box19941_30_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram67_run0 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram67_left : Option (Grid 12) := box19941_30_gram67_leftRows.map Grid.ofRows
private theorem box19941_30_gram67_left_eq : splitChild? row19941Orientation.signs box19941_30_gram67_run0 0 0 1 11 (63558453405296) false = box19941_30_gram67_left := by decide +kernel

private def box19941_30_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram67_run0 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram67_right : Option (Grid 12) := box19941_30_gram67_rightRows.map Grid.ofRows
private theorem box19941_30_gram67_right_eq : splitChild? row19941Orientation.signs box19941_30_gram67_run0 0 0 1 11 (63558453405296) true = box19941_30_gram67_right := by decide +kernel

private def box19941_30_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram67_left.bind (run row19941Orientation.signs 5 0x708165b2b671b251b731))).map Grid.toRows)
private def box19941_30_gram68_run0 : Option (Grid 12) := box19941_30_gram68_run0Rows.map Grid.ofRows
private theorem box19941_30_gram68_run0_eq : (box19941_30_gram67_left.bind (run row19941Orientation.signs 5 0x708165b2b671b251b731)) = box19941_30_gram68_run0 := by decide +kernel

private theorem box19941_30_gram68_run : box19941_30_gram67_left.bind (run row19941Orientation.signs 5 0x708165b2b671b251b731) = box19941_30_gram68_run0 :=
  box19941_30_gram68_run0_eq

private def box19941_30_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram68_run0 0 0 4 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram68_left : Option (Grid 12) := box19941_30_gram68_leftRows.map Grid.ofRows
private theorem box19941_30_gram68_left_eq : splitChild? row19941Orientation.signs box19941_30_gram68_run0 0 0 4 11 (41103732437500) false = box19941_30_gram68_left := by decide +kernel

private def box19941_30_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram68_run0 0 0 4 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram68_right : Option (Grid 12) := box19941_30_gram68_rightRows.map Grid.ofRows
private theorem box19941_30_gram68_right_eq : splitChild? row19941Orientation.signs box19941_30_gram68_run0 0 0 4 11 (41103732437500) true = box19941_30_gram68_right := by decide +kernel

private def box19941_30_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram68_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_30_gram69_run0 : Option (Grid 12) := box19941_30_gram69_run0Rows.map Grid.ofRows
private theorem box19941_30_gram69_run0_eq : (box19941_30_gram68_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_30_gram69_run0 := by decide +kernel

private theorem box19941_30_gram69_run : box19941_30_gram68_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_30_gram69_run0 :=
  box19941_30_gram69_run0_eq

private def box19941_30_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram69_run0 0 0 1 11 (57944773163347) false).map Grid.toRows)
private def box19941_30_gram69_left : Option (Grid 12) := box19941_30_gram69_leftRows.map Grid.ofRows
private theorem box19941_30_gram69_left_eq : splitChild? row19941Orientation.signs box19941_30_gram69_run0 0 0 1 11 (57944773163347) false = box19941_30_gram69_left := by decide +kernel

private def box19941_30_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram69_run0 0 0 1 11 (57944773163347) true).map Grid.toRows)
private def box19941_30_gram69_right : Option (Grid 12) := box19941_30_gram69_rightRows.map Grid.ofRows
private theorem box19941_30_gram69_right_eq : splitChild? row19941Orientation.signs box19941_30_gram69_run0 0 0 1 11 (57944773163347) true = box19941_30_gram69_right := by decide +kernel

private def box19941_30_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram69_left.bind (run row19941Orientation.signs 32 0x2153b652b2512130321061b460b42153b652b671b25121306120321060b42153b67184b064b0213061203210b652605250b140b1b671b251534143baa5b4b073215354b1a3b153b1b731b031))).map Grid.toRows)
private def box19941_30_gram70_run0 : Option (Grid 12) := box19941_30_gram70_run0Rows.map Grid.ofRows
private theorem box19941_30_gram70_run0_eq : (box19941_30_gram69_left.bind (run row19941Orientation.signs 32 0x2153b652b2512130321061b460b42153b652b671b25121306120321060b42153b67184b064b0213061203210b652605250b140b1b671b251534143baa5b4b073215354b1a3b153b1b731b031)) = box19941_30_gram70_run0 := by decide +kernel

private def box19941_30_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram70_run0.bind (run row19941Orientation.signs 6 0x2153b652b2512130321061b4))).map Grid.toRows)
private def box19941_30_gram70_run32 : Option (Grid 12) := box19941_30_gram70_run32Rows.map Grid.ofRows
private theorem box19941_30_gram70_run32_eq : (box19941_30_gram70_run0.bind (run row19941Orientation.signs 6 0x2153b652b2512130321061b4)) = box19941_30_gram70_run32 := by decide +kernel

private theorem box19941_30_gram70_run : box19941_30_gram69_left.bind (run row19941Orientation.signs 38 0x2153b652b2512130321061b460b42153b652b671b25121306120321060b42153b67184b064b0213061203210b652605250b140b1b671b251534143baa5b4b073215354b1a3b153b1b731b031) = box19941_30_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x2153b652b2512130321061b460b42153b652b671b25121306120321060b42153b67184b064b0213061203210b652605250b140b1b671b251534143baa5b4b073215354b1a3b153b1b731b031 box19941_30_gram70_run0_eq (box19941_30_gram70_run32_eq)

private def box19941_30_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram70_run32 0 0 3 11 (-136536296550635) false).map Grid.toRows)
private def box19941_30_gram70_left : Option (Grid 12) := box19941_30_gram70_leftRows.map Grid.ofRows
private theorem box19941_30_gram70_left_eq : splitChild? row19941Orientation.signs box19941_30_gram70_run32 0 0 3 11 (-136536296550635) false = box19941_30_gram70_left := by decide +kernel

private def box19941_30_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram70_run32 0 0 3 11 (-136536296550635) true).map Grid.toRows)
private def box19941_30_gram70_right : Option (Grid 12) := box19941_30_gram70_rightRows.map Grid.ofRows
private theorem box19941_30_gram70_right_eq : splitChild? row19941Orientation.signs box19941_30_gram70_run32 0 0 3 11 (-136536296550635) true = box19941_30_gram70_right := by decide +kernel

private def box19941_30_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram70_left.bind (run row19941Orientation.signs 24 0x10535362502121303210637521535362653263b153412130321075ba43ba215361526532a3b163b153b1b73121303210))).map Grid.toRows)
private def box19941_30_gram71_run0 : Option (Grid 12) := box19941_30_gram71_run0Rows.map Grid.ofRows
private theorem box19941_30_gram71_run0_eq : (box19941_30_gram70_left.bind (run row19941Orientation.signs 24 0x10535362502121303210637521535362653263b153412130321075ba43ba215361526532a3b163b153b1b73121303210)) = box19941_30_gram71_run0 := by decide +kernel

private theorem box19941_30_gram71_run : box19941_30_gram70_left.bind (run row19941Orientation.signs 24 0x10535362502121303210637521535362653263b153412130321075ba43ba215361526532a3b163b153b1b73121303210) = box19941_30_gram71_run0 :=
  box19941_30_gram71_run0_eq

def box19941_30_gram71 : Tree 12 := .close 24 0x10535362502121303210637521535362653263b153412130321075ba43ba215361526532a3b163b153b1b73121303210
private theorem box19941_30_gram71_checked : box19941_30_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram70_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram71_run (by decide +kernel)

private def box19941_30_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram70_right.bind (run row19941Orientation.signs 32 0x6540653060b4b0545062605253b1b671534164b061b0b680652060b4869484b380b3b7a35062b6526052653264b1a3b163b143b160b150b140b1b671b251b031213061203210))).map Grid.toRows)
private def box19941_30_gram72_run0 : Option (Grid 12) := box19941_30_gram72_run0Rows.map Grid.ofRows
private theorem box19941_30_gram72_run0_eq : (box19941_30_gram70_right.bind (run row19941Orientation.signs 32 0x6540653060b4b0545062605253b1b671534164b061b0b680652060b4869484b380b3b7a35062b6526052653264b1a3b163b143b160b150b140b1b671b251b031213061203210)) = box19941_30_gram72_run0 := by decide +kernel

private def box19941_30_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram72_run0.bind (run row19941Orientation.signs 3 0x6540653060b4))).map Grid.toRows)
private def box19941_30_gram72_run32 : Option (Grid 12) := box19941_30_gram72_run32Rows.map Grid.ofRows
private theorem box19941_30_gram72_run32_eq : (box19941_30_gram72_run0.bind (run row19941Orientation.signs 3 0x6540653060b4)) = box19941_30_gram72_run32 := by decide +kernel

private theorem box19941_30_gram72_run : box19941_30_gram70_right.bind (run row19941Orientation.signs 35 0x6540653060b4b0545062605253b1b671534164b061b0b680652060b4869484b380b3b7a35062b6526052653264b1a3b163b143b160b150b140b1b671b251b031213061203210) = box19941_30_gram72_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x6540653060b4b0545062605253b1b671534164b061b0b680652060b4869484b380b3b7a35062b6526052653264b1a3b163b143b160b150b140b1b671b251b031213061203210 box19941_30_gram72_run0_eq (box19941_30_gram72_run32_eq)

def box19941_30_gram72 : Tree 12 := .close 35 0x6540653060b4b0545062605253b1b671534164b061b0b680652060b4869484b380b3b7a35062b6526052653264b1a3b163b143b160b150b140b1b671b251b031213061203210
private theorem box19941_30_gram72_checked : box19941_30_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram70_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram72_run (by decide +kernel)

def box19941_30_gram70 : Tree 12 := .split 38 0x2153b652b2512130321061b460b42153b652b671b25121306120321060b42153b67184b064b0213061203210b652605250b140b1b671b251534143baa5b4b073215354b1a3b153b1b731b031 3 11 (-136536296550635) box19941_30_gram71 box19941_30_gram72
private theorem box19941_30_gram70_checked : box19941_30_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram69_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram70_run box19941_30_gram70_left_eq box19941_30_gram70_right_eq box19941_30_gram71_checked box19941_30_gram72_checked

private def box19941_30_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram69_right.bind (run row19941Orientation.signs 24 0x105353625021213032102153536221303210215353626532213063203210215353412130321043ba215354b1a3b153b1))).map Grid.toRows)
private def box19941_30_gram73_run0 : Option (Grid 12) := box19941_30_gram73_run0Rows.map Grid.ofRows
private theorem box19941_30_gram73_run0_eq : (box19941_30_gram69_right.bind (run row19941Orientation.signs 24 0x105353625021213032102153536221303210215353626532213063203210215353412130321043ba215354b1a3b153b1)) = box19941_30_gram73_run0 := by decide +kernel

private theorem box19941_30_gram73_run : box19941_30_gram69_right.bind (run row19941Orientation.signs 24 0x105353625021213032102153536221303210215353626532213063203210215353412130321043ba215354b1a3b153b1) = box19941_30_gram73_run0 :=
  box19941_30_gram73_run0_eq

def box19941_30_gram73 : Tree 12 := .close 24 0x105353625021213032102153536221303210215353626532213063203210215353412130321043ba215354b1a3b153b1
private theorem box19941_30_gram73_checked : box19941_30_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram73_run (by decide +kernel)

def box19941_30_gram69 : Tree 12 := .split 1 0xa1b4 1 11 (57944773163347) box19941_30_gram70 box19941_30_gram73
private theorem box19941_30_gram69_checked : box19941_30_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram69_run box19941_30_gram69_left_eq box19941_30_gram69_right_eq box19941_30_gram70_checked box19941_30_gram73_checked

private theorem box19941_30_gram74_run : box19941_30_gram68_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram68_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram68_right

private def box19941_30_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram68_right 0 0 1 11 (57944773163347) false).map Grid.toRows)
private def box19941_30_gram74_left : Option (Grid 12) := box19941_30_gram74_leftRows.map Grid.ofRows
private theorem box19941_30_gram74_left_eq : splitChild? row19941Orientation.signs box19941_30_gram68_right 0 0 1 11 (57944773163347) false = box19941_30_gram74_left := by decide +kernel

private def box19941_30_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram68_right 0 0 1 11 (57944773163347) true).map Grid.toRows)
private def box19941_30_gram74_right : Option (Grid 12) := box19941_30_gram74_rightRows.map Grid.ofRows
private theorem box19941_30_gram74_right_eq : splitChild? row19941Orientation.signs box19941_30_gram68_right 0 0 1 11 (57944773163347) true = box19941_30_gram74_right := by decide +kernel

private def box19941_30_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram74_left.bind (run row19941Orientation.signs 26 0x60b42153b671213061203210215321303210215364b0213032102153b6526052a5b150b140b13210a1b4b073215353b1b731b031))).map Grid.toRows)
private def box19941_30_gram75_run0 : Option (Grid 12) := box19941_30_gram75_run0Rows.map Grid.ofRows
private theorem box19941_30_gram75_run0_eq : (box19941_30_gram74_left.bind (run row19941Orientation.signs 26 0x60b42153b671213061203210215321303210215364b0213032102153b6526052a5b150b140b13210a1b4b073215353b1b731b031)) = box19941_30_gram75_run0 := by decide +kernel

private theorem box19941_30_gram75_run : box19941_30_gram74_left.bind (run row19941Orientation.signs 26 0x60b42153b671213061203210215321303210215364b0213032102153b6526052a5b150b140b13210a1b4b073215353b1b731b031) = box19941_30_gram75_run0 :=
  box19941_30_gram75_run0_eq

private def box19941_30_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram75_run0 0 0 3 11 (-136536296550635) false).map Grid.toRows)
private def box19941_30_gram75_left : Option (Grid 12) := box19941_30_gram75_leftRows.map Grid.ofRows
private theorem box19941_30_gram75_left_eq : splitChild? row19941Orientation.signs box19941_30_gram75_run0 0 0 3 11 (-136536296550635) false = box19941_30_gram75_left := by decide +kernel

private def box19941_30_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram75_run0 0 0 3 11 (-136536296550635) true).map Grid.toRows)
private def box19941_30_gram75_right : Option (Grid 12) := box19941_30_gram75_rightRows.map Grid.ofRows
private theorem box19941_30_gram75_right_eq : splitChild? row19941Orientation.signs box19941_30_gram75_run0 0 0 3 11 (-136536296550635) true = box19941_30_gram75_right := by decide +kernel

private def box19941_30_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram75_left.bind (run row19941Orientation.signs 32 0x321032b882b621b5869482b382a3b2535362b65264b1b6715361b25184b0213061203210a2b561b460b47183807321535362b6526052653264b163b182b150b140b1b671b25121306120321061b460b4a8b387b381b370b3b0732153a3b153b170b1b671b731b031213061203210))).map Grid.toRows)
private def box19941_30_gram76_run0 : Option (Grid 12) := box19941_30_gram76_run0Rows.map Grid.ofRows
private theorem box19941_30_gram76_run0_eq : (box19941_30_gram75_left.bind (run row19941Orientation.signs 32 0x321032b882b621b5869482b382a3b2535362b65264b1b6715361b25184b0213061203210a2b561b460b47183807321535362b6526052653264b163b182b150b140b1b671b25121306120321061b460b4a8b387b381b370b3b0732153a3b153b170b1b671b731b031213061203210)) = box19941_30_gram76_run0 := by decide +kernel

private def box19941_30_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram76_run0.bind (run row19941Orientation.signs 23 0x321032b882b621b5869482b382a3b2535362b65264b1b6715361b25184b0213061203210a2b561b460b471838073))).map Grid.toRows)
private def box19941_30_gram76_run32 : Option (Grid 12) := box19941_30_gram76_run32Rows.map Grid.ofRows
private theorem box19941_30_gram76_run32_eq : (box19941_30_gram76_run0.bind (run row19941Orientation.signs 23 0x321032b882b621b5869482b382a3b2535362b65264b1b6715361b25184b0213061203210a2b561b460b471838073)) = box19941_30_gram76_run32 := by decide +kernel

private theorem box19941_30_gram76_run : box19941_30_gram75_left.bind (run row19941Orientation.signs 55 0x321032b882b621b5869482b382a3b2535362b65264b1b6715361b25184b0213061203210a2b561b460b47183807321535362b6526052653264b163b182b150b140b1b671b25121306120321061b460b4a8b387b381b370b3b0732153a3b153b170b1b671b731b031213061203210) = box19941_30_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x321032b882b621b5869482b382a3b2535362b65264b1b6715361b25184b0213061203210a2b561b460b47183807321535362b6526052653264b163b182b150b140b1b671b25121306120321061b460b4a8b387b381b370b3b0732153a3b153b170b1b671b731b031213061203210 box19941_30_gram76_run0_eq (box19941_30_gram76_run32_eq)

def box19941_30_gram76 : Tree 12 := .close 55 0x321032b882b621b5869482b382a3b2535362b65264b1b6715361b25184b0213061203210a2b561b460b47183807321535362b6526052653264b163b182b150b140b1b671b25121306120321061b460b4a8b387b381b370b3b0732153a3b153b170b1b671b731b031213061203210
private theorem box19941_30_gram76_checked : box19941_30_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram76_run (by decide +kernel)

private def box19941_30_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram75_right.bind (run row19941Orientation.signs 18 0xb640b63060b460526532b671635164b061b0b6526052653263b150b140b1b251b0316120))).map Grid.toRows)
private def box19941_30_gram77_run0 : Option (Grid 12) := box19941_30_gram77_run0Rows.map Grid.ofRows
private theorem box19941_30_gram77_run0_eq : (box19941_30_gram75_right.bind (run row19941Orientation.signs 18 0xb640b63060b460526532b671635164b061b0b6526052653263b150b140b1b251b0316120)) = box19941_30_gram77_run0 := by decide +kernel

private theorem box19941_30_gram77_run : box19941_30_gram75_right.bind (run row19941Orientation.signs 18 0xb640b63060b460526532b671635164b061b0b6526052653263b150b140b1b251b0316120) = box19941_30_gram77_run0 :=
  box19941_30_gram77_run0_eq

def box19941_30_gram77 : Tree 12 := .close 18 0xb640b63060b460526532b671635164b061b0b6526052653263b150b140b1b251b0316120
private theorem box19941_30_gram77_checked : box19941_30_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram77_run (by decide +kernel)

def box19941_30_gram75 : Tree 12 := .split 26 0x60b42153b671213061203210215321303210215364b0213032102153b6526052a5b150b140b13210a1b4b073215353b1b731b031 3 11 (-136536296550635) box19941_30_gram76 box19941_30_gram77
private theorem box19941_30_gram75_checked : box19941_30_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram75_run box19941_30_gram75_left_eq box19941_30_gram75_right_eq box19941_30_gram76_checked box19941_30_gram77_checked

private def box19941_30_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram74_right.bind (run row19941Orientation.signs 26 0x605265326032325150315321213032102153536232102153536221303210215353626532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_30_gram78_run0 : Option (Grid 12) := box19941_30_gram78_run0Rows.map Grid.ofRows
private theorem box19941_30_gram78_run0_eq : (box19941_30_gram74_right.bind (run row19941Orientation.signs 26 0x605265326032325150315321213032102153536232102153536221303210215353626532213063203210215321303210215353b1)) = box19941_30_gram78_run0 := by decide +kernel

private theorem box19941_30_gram78_run : box19941_30_gram74_right.bind (run row19941Orientation.signs 26 0x605265326032325150315321213032102153536232102153536221303210215353626532213063203210215321303210215353b1) = box19941_30_gram78_run0 :=
  box19941_30_gram78_run0_eq

def box19941_30_gram78 : Tree 12 := .close 26 0x605265326032325150315321213032102153536232102153536221303210215353626532213063203210215321303210215353b1
private theorem box19941_30_gram78_checked : box19941_30_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram74_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram78_run (by decide +kernel)

def box19941_30_gram74 : Tree 12 := .split 0 0x0 1 11 (57944773163347) box19941_30_gram75 box19941_30_gram78
private theorem box19941_30_gram74_checked : box19941_30_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram74_run box19941_30_gram74_left_eq box19941_30_gram74_right_eq box19941_30_gram75_checked box19941_30_gram78_checked

def box19941_30_gram68 : Tree 12 := .split 5 0x708165b2b671b251b731 4 11 (41103732437500) box19941_30_gram69 box19941_30_gram74
private theorem box19941_30_gram68_checked : box19941_30_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram67_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram68_run box19941_30_gram68_left_eq box19941_30_gram68_right_eq box19941_30_gram69_checked box19941_30_gram74_checked

private def box19941_30_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram67_right.bind (run row19941Orientation.signs 19 0x53625321213032102153536221303210215353626532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_30_gram79_run0 : Option (Grid 12) := box19941_30_gram79_run0Rows.map Grid.ofRows
private theorem box19941_30_gram79_run0_eq : (box19941_30_gram67_right.bind (run row19941Orientation.signs 19 0x53625321213032102153536221303210215353626532213063203210215321303210215353b1)) = box19941_30_gram79_run0 := by decide +kernel

private theorem box19941_30_gram79_run : box19941_30_gram67_right.bind (run row19941Orientation.signs 19 0x53625321213032102153536221303210215353626532213063203210215321303210215353b1) = box19941_30_gram79_run0 :=
  box19941_30_gram79_run0_eq

def box19941_30_gram79 : Tree 12 := .close 19 0x53625321213032102153536221303210215353626532213063203210215321303210215353b1
private theorem box19941_30_gram79_checked : box19941_30_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram79_run (by decide +kernel)

def box19941_30_gram67 : Tree 12 := .split 3 0x718387b381b3 1 11 (63558453405296) box19941_30_gram68 box19941_30_gram79
theorem box19941_30_gram67_checked : box19941_30_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram67_run box19941_30_gram67_left_eq box19941_30_gram67_right_eq box19941_30_gram68_checked box19941_30_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
