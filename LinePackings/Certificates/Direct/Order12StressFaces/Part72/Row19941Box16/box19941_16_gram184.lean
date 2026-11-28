module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_16_gram184_run : box19941_16_gram183_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram183_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram183_left

private def box19941_16_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram183_left 0 0 1 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram184_left : Option (Grid 12) := box19941_16_gram184_leftRows.map Grid.ofRows
private theorem box19941_16_gram184_left_eq : splitChild? row19941Orientation.signs box19941_16_gram183_left 0 0 1 11 (91492429629098) false = box19941_16_gram184_left := by decide +kernel

private def box19941_16_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram183_left 0 0 1 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram184_right : Option (Grid 12) := box19941_16_gram184_rightRows.map Grid.ofRows
private theorem box19941_16_gram184_right_eq : splitChild? row19941Orientation.signs box19941_16_gram183_left 0 0 1 11 (91492429629098) true = box19941_16_gram184_right := by decide +kernel

private def box19941_16_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram184_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_16_gram185_run0 : Option (Grid 12) := box19941_16_gram185_run0Rows.map Grid.ofRows
private theorem box19941_16_gram185_run0_eq : (box19941_16_gram184_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_16_gram185_run0 := by decide +kernel

private theorem box19941_16_gram185_run : box19941_16_gram184_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_16_gram185_run0 :=
  box19941_16_gram185_run0_eq

private def box19941_16_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram185_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram185_left : Option (Grid 12) := box19941_16_gram185_leftRows.map Grid.ofRows
private theorem box19941_16_gram185_left_eq : splitChild? row19941Orientation.signs box19941_16_gram185_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram185_left := by decide +kernel

private def box19941_16_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram185_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram185_right : Option (Grid 12) := box19941_16_gram185_rightRows.map Grid.ofRows
private theorem box19941_16_gram185_right_eq : splitChild? row19941Orientation.signs box19941_16_gram185_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram185_right := by decide +kernel

private theorem box19941_16_gram186_run : box19941_16_gram185_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram185_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram185_left

private def box19941_16_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram185_left 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram186_left : Option (Grid 12) := box19941_16_gram186_leftRows.map Grid.ofRows
private theorem box19941_16_gram186_left_eq : splitChild? row19941Orientation.signs box19941_16_gram185_left 0 0 4 11 (45318166141760) false = box19941_16_gram186_left := by decide +kernel

private def box19941_16_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram185_left 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram186_right : Option (Grid 12) := box19941_16_gram186_rightRows.map Grid.ofRows
private theorem box19941_16_gram186_right_eq : splitChild? row19941Orientation.signs box19941_16_gram185_left 0 0 4 11 (45318166141760) true = box19941_16_gram186_right := by decide +kernel

private def box19941_16_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram186_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_16_gram187_run0 : Option (Grid 12) := box19941_16_gram187_run0Rows.map Grid.ofRows
private theorem box19941_16_gram187_run0_eq : (box19941_16_gram186_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_16_gram187_run0 := by decide +kernel

private theorem box19941_16_gram187_run : box19941_16_gram186_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_16_gram187_run0 :=
  box19941_16_gram187_run0_eq

private def box19941_16_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram187_run0 0 0 1 11 (79948863757263) false).map Grid.toRows)
private def box19941_16_gram187_left : Option (Grid 12) := box19941_16_gram187_leftRows.map Grid.ofRows
private theorem box19941_16_gram187_left_eq : splitChild? row19941Orientation.signs box19941_16_gram187_run0 0 0 1 11 (79948863757263) false = box19941_16_gram187_left := by decide +kernel

private def box19941_16_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram187_run0 0 0 1 11 (79948863757263) true).map Grid.toRows)
private def box19941_16_gram187_right : Option (Grid 12) := box19941_16_gram187_rightRows.map Grid.ofRows
private theorem box19941_16_gram187_right_eq : splitChild? row19941Orientation.signs box19941_16_gram187_run0 0 0 1 11 (79948863757263) true = box19941_16_gram187_right := by decide +kernel

private def box19941_16_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram187_left.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051))).map Grid.toRows)
private def box19941_16_gram188_run0 : Option (Grid 12) := box19941_16_gram188_run0Rows.map Grid.ofRows
private theorem box19941_16_gram188_run0_eq : (box19941_16_gram187_left.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051)) = box19941_16_gram188_run0 := by decide +kernel

private theorem box19941_16_gram188_run : box19941_16_gram187_left.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051) = box19941_16_gram188_run0 :=
  box19941_16_gram188_run0_eq

def box19941_16_gram188 : Tree 12 := .close 4 0x10b3b04343b1b051
private theorem box19941_16_gram188_checked : box19941_16_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram187_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram188_run (by decide +kernel)

private def box19941_16_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram187_right.bind (run row19941Orientation.signs 32 0xa6536052653250b16320b0736052653270b150b1b07370b1b730632070b4b073743070b4a2536052a341b04150417431403165714351a2b5a5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_16_gram189_run0 : Option (Grid 12) := box19941_16_gram189_run0Rows.map Grid.ofRows
private theorem box19941_16_gram189_run0_eq : (box19941_16_gram187_right.bind (run row19941Orientation.signs 32 0xa6536052653250b16320b0736052653270b150b1b07370b1b730632070b4b073743070b4a2536052a341b04150417431403165714351a2b5a5b4a1b454b1b051b731)) = box19941_16_gram189_run0 := by decide +kernel

private def box19941_16_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram189_run0.bind (run row19941Orientation.signs 1 0xa653))).map Grid.toRows)
private def box19941_16_gram189_run32 : Option (Grid 12) := box19941_16_gram189_run32Rows.map Grid.ofRows
private theorem box19941_16_gram189_run32_eq : (box19941_16_gram189_run0.bind (run row19941Orientation.signs 1 0xa653)) = box19941_16_gram189_run32 := by decide +kernel

private theorem box19941_16_gram189_run : box19941_16_gram187_right.bind (run row19941Orientation.signs 33 0xa6536052653250b16320b0736052653270b150b1b07370b1b730632070b4b073743070b4a2536052a341b04150417431403165714351a2b5a5b4a1b454b1b051b731) = box19941_16_gram189_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa6536052653250b16320b0736052653270b150b1b07370b1b730632070b4b073743070b4a2536052a341b04150417431403165714351a2b5a5b4a1b454b1b051b731 box19941_16_gram189_run0_eq (box19941_16_gram189_run32_eq)

private def box19941_16_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram189_run32 0 0 3 11 (-103035995500933) false).map Grid.toRows)
private def box19941_16_gram189_left : Option (Grid 12) := box19941_16_gram189_leftRows.map Grid.ofRows
private theorem box19941_16_gram189_left_eq : splitChild? row19941Orientation.signs box19941_16_gram189_run32 0 0 3 11 (-103035995500933) false = box19941_16_gram189_left := by decide +kernel

private def box19941_16_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram189_run32 0 0 3 11 (-103035995500933) true).map Grid.toRows)
private def box19941_16_gram189_right : Option (Grid 12) := box19941_16_gram189_rightRows.map Grid.ofRows
private theorem box19941_16_gram189_right_eq : splitChild? row19941Orientation.signs box19941_16_gram189_run32 0 0 3 11 (-103035995500933) true = box19941_16_gram189_right := by decide +kernel

private def box19941_16_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram189_left.bind (run row19941Orientation.signs 32 0xb421429621b5b2659265956465a3b2a3a263b653a6536532957164b063b0b63063759184b6546052653250b1b680b6a7637560b4869480a3b073a653a253605250b1a0519541403184b064b0b73075ba43bab6a7a1b59184a8b3a5b381b370b3b073a632b67184b0b7306320))).map Grid.toRows)
private def box19941_16_gram190_run0 : Option (Grid 12) := box19941_16_gram190_run0Rows.map Grid.ofRows
private theorem box19941_16_gram190_run0_eq : (box19941_16_gram189_left.bind (run row19941Orientation.signs 32 0xb421429621b5b2659265956465a3b2a3a263b653a6536532957164b063b0b63063759184b6546052653250b1b680b6a7637560b4869480a3b073a653a253605250b1a0519541403184b064b0b73075ba43bab6a7a1b59184a8b3a5b381b370b3b073a632b67184b0b7306320)) = box19941_16_gram190_run0 := by decide +kernel

private def box19941_16_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram190_run0.bind (run row19941Orientation.signs 22 0xb421429621b5b2659265956465a3b2a3a263b653a6536532957164b063b0b63063759184b6546052653250b1))).map Grid.toRows)
private def box19941_16_gram190_run32 : Option (Grid 12) := box19941_16_gram190_run32Rows.map Grid.ofRows
private theorem box19941_16_gram190_run32_eq : (box19941_16_gram190_run0.bind (run row19941Orientation.signs 22 0xb421429621b5b2659265956465a3b2a3a263b653a6536532957164b063b0b63063759184b6546052653250b1)) = box19941_16_gram190_run32 := by decide +kernel

private theorem box19941_16_gram190_run : box19941_16_gram189_left.bind (run row19941Orientation.signs 54 0xb421429621b5b2659265956465a3b2a3a263b653a6536532957164b063b0b63063759184b6546052653250b1b680b6a7637560b4869480a3b073a653a253605250b1a0519541403184b064b0b73075ba43bab6a7a1b59184a8b3a5b381b370b3b073a632b67184b0b7306320) = box19941_16_gram190_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0xb421429621b5b2659265956465a3b2a3a263b653a6536532957164b063b0b63063759184b6546052653250b1b680b6a7637560b4869480a3b073a653a253605250b1a0519541403184b064b0b73075ba43bab6a7a1b59184a8b3a5b381b370b3b073a632b67184b0b7306320 box19941_16_gram190_run0_eq (box19941_16_gram190_run32_eq)

def box19941_16_gram190 : Tree 12 := .close 54 0xb421429621b5b2659265956465a3b2a3a263b653a6536532957164b063b0b63063759184b6546052653250b1b680b6a7637560b4869480a3b073a653a253605250b1a0519541403184b064b0b73075ba43bab6a7a1b59184a8b3a5b381b370b3b073a632b67184b0b7306320
private theorem box19941_16_gram190_checked : box19941_16_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram189_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram190_run (by decide +kernel)

private def box19941_16_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram189_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram191_run0 : Option (Grid 12) := box19941_16_gram191_run0Rows.map Grid.ofRows
private theorem box19941_16_gram191_run0_eq : (box19941_16_gram189_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram191_run0 := by decide +kernel

private theorem box19941_16_gram191_run : box19941_16_gram189_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram191_run0 :=
  box19941_16_gram191_run0_eq

def box19941_16_gram191 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram191_checked : box19941_16_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram189_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram191_run (by decide +kernel)

def box19941_16_gram189 : Tree 12 := .split 33 0xa6536052653250b16320b0736052653270b150b1b07370b1b730632070b4b073743070b4a2536052a341b04150417431403165714351a2b5a5b4a1b454b1b051b731 3 11 (-103035995500933) box19941_16_gram190 box19941_16_gram191
private theorem box19941_16_gram189_checked : box19941_16_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram187_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram189_run box19941_16_gram189_left_eq box19941_16_gram189_right_eq box19941_16_gram190_checked box19941_16_gram191_checked

def box19941_16_gram187 : Tree 12 := .split 1 0x43ba 1 11 (79948863757263) box19941_16_gram188 box19941_16_gram189
private theorem box19941_16_gram187_checked : box19941_16_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram186_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram187_run box19941_16_gram187_left_eq box19941_16_gram187_right_eq box19941_16_gram188_checked box19941_16_gram189_checked

private def box19941_16_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram186_right.bind (run row19941Orientation.signs 2 0x435154b1))).map Grid.toRows)
private def box19941_16_gram192_run0 : Option (Grid 12) := box19941_16_gram192_run0Rows.map Grid.ofRows
private theorem box19941_16_gram192_run0_eq : (box19941_16_gram186_right.bind (run row19941Orientation.signs 2 0x435154b1)) = box19941_16_gram192_run0 := by decide +kernel

private theorem box19941_16_gram192_run : box19941_16_gram186_right.bind (run row19941Orientation.signs 2 0x435154b1) = box19941_16_gram192_run0 :=
  box19941_16_gram192_run0_eq

private def box19941_16_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram192_run0 0 0 1 11 (79948863757263) false).map Grid.toRows)
private def box19941_16_gram192_left : Option (Grid 12) := box19941_16_gram192_leftRows.map Grid.ofRows
private theorem box19941_16_gram192_left_eq : splitChild? row19941Orientation.signs box19941_16_gram192_run0 0 0 1 11 (79948863757263) false = box19941_16_gram192_left := by decide +kernel

private def box19941_16_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram192_run0 0 0 1 11 (79948863757263) true).map Grid.toRows)
private def box19941_16_gram192_right : Option (Grid 12) := box19941_16_gram192_rightRows.map Grid.ofRows
private theorem box19941_16_gram192_right_eq : splitChild? row19941Orientation.signs box19941_16_gram192_run0 0 0 1 11 (79948863757263) true = box19941_16_gram192_right := by decide +kernel

private def box19941_16_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram192_left.bind (run row19941Orientation.signs 18 0x10b3b031b073705175bab754a5b3b341a341743075ba43baa5b14351a1b454b1b051b731))).map Grid.toRows)
private def box19941_16_gram193_run0 : Option (Grid 12) := box19941_16_gram193_run0Rows.map Grid.ofRows
private theorem box19941_16_gram193_run0_eq : (box19941_16_gram192_left.bind (run row19941Orientation.signs 18 0x10b3b031b073705175bab754a5b3b341a341743075ba43baa5b14351a1b454b1b051b731)) = box19941_16_gram193_run0 := by decide +kernel

private theorem box19941_16_gram193_run : box19941_16_gram192_left.bind (run row19941Orientation.signs 18 0x10b3b031b073705175bab754a5b3b341a341743075ba43baa5b14351a1b454b1b051b731) = box19941_16_gram193_run0 :=
  box19941_16_gram193_run0_eq

def box19941_16_gram193 : Tree 12 := .close 18 0x10b3b031b073705175bab754a5b3b341a341743075ba43baa5b14351a1b454b1b051b731
private theorem box19941_16_gram193_checked : box19941_16_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram192_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram193_run (by decide +kernel)

private def box19941_16_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram192_right.bind (run row19941Orientation.signs 32 0x653270b1b730632070b46052653250b140b1632074ba71bab073605250b17051b73075ba71bab754b0736571705175ba74bab75474bab754a5b374534351a34175baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_16_gram194_run0 : Option (Grid 12) := box19941_16_gram194_run0Rows.map Grid.ofRows
private theorem box19941_16_gram194_run0_eq : (box19941_16_gram192_right.bind (run row19941Orientation.signs 32 0x653270b1b730632070b46052653250b140b1632074ba71bab073605250b17051b73075ba71bab754b0736571705175ba74bab75474bab754a5b374534351a34175baa5b4a1b454b1b051b731)) = box19941_16_gram194_run0 := by decide +kernel

private def box19941_16_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram194_run0.bind (run row19941Orientation.signs 6 0x653270b1b730632070b46052))).map Grid.toRows)
private def box19941_16_gram194_run32 : Option (Grid 12) := box19941_16_gram194_run32Rows.map Grid.ofRows
private theorem box19941_16_gram194_run32_eq : (box19941_16_gram194_run0.bind (run row19941Orientation.signs 6 0x653270b1b730632070b46052)) = box19941_16_gram194_run32 := by decide +kernel

private theorem box19941_16_gram194_run : box19941_16_gram192_right.bind (run row19941Orientation.signs 38 0x653270b1b730632070b46052653250b140b1632074ba71bab073605250b17051b73075ba71bab754b0736571705175ba74bab75474bab754a5b374534351a34175baa5b4a1b454b1b051b731) = box19941_16_gram194_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x653270b1b730632070b46052653250b140b1632074ba71bab073605250b17051b73075ba71bab754b0736571705175ba74bab75474bab754a5b374534351a34175baa5b4a1b454b1b051b731 box19941_16_gram194_run0_eq (box19941_16_gram194_run32_eq)

private def box19941_16_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram194_run32 0 0 4 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram194_left : Option (Grid 12) := box19941_16_gram194_leftRows.map Grid.ofRows
private theorem box19941_16_gram194_left_eq : splitChild? row19941Orientation.signs box19941_16_gram194_run32 0 0 4 11 (56861732013594) false = box19941_16_gram194_left := by decide +kernel

private def box19941_16_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram194_run32 0 0 4 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram194_right : Option (Grid 12) := box19941_16_gram194_rightRows.map Grid.ofRows
private theorem box19941_16_gram194_right_eq : splitChild? row19941Orientation.signs box19941_16_gram194_run32 0 0 4 11 (56861732013594) true = box19941_16_gram194_right := by decide +kernel

private def box19941_16_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram194_left.bind (run row19941Orientation.signs 32 0x605265b1b6a1603163b0b630613061ba60b4b654b054b6a350626532a6b164b063b061b0b63061b460b4b654653264b0b680b6a763758694a6536052653250b184b064b0b730b6a7637570b3b073a6536052653250b1b671b341a3414031612043ba6375b073435175baa5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram195_run0 : Option (Grid 12) := box19941_16_gram195_run0Rows.map Grid.ofRows
private theorem box19941_16_gram195_run0_eq : (box19941_16_gram194_left.bind (run row19941Orientation.signs 32 0x605265b1b6a1603163b0b630613061ba60b4b654b054b6a350626532a6b164b063b061b0b63061b460b4b654653264b0b680b6a763758694a6536052653250b184b064b0b730b6a7637570b3b073a6536052653250b1b671b341a3414031612043ba6375b073435175baa5b4a1b454b1)) = box19941_16_gram195_run0 := by decide +kernel

private def box19941_16_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram195_run0.bind (run row19941Orientation.signs 24 0x605265b1b6a1603163b0b630613061ba60b4b654b054b6a350626532a6b164b063b061b0b63061b460b4b654653264b0))).map Grid.toRows)
private def box19941_16_gram195_run32 : Option (Grid 12) := box19941_16_gram195_run32Rows.map Grid.ofRows
private theorem box19941_16_gram195_run32_eq : (box19941_16_gram195_run0.bind (run row19941Orientation.signs 24 0x605265b1b6a1603163b0b630613061ba60b4b654b054b6a350626532a6b164b063b061b0b63061b460b4b654653264b0)) = box19941_16_gram195_run32 := by decide +kernel

private theorem box19941_16_gram195_run : box19941_16_gram194_left.bind (run row19941Orientation.signs 56 0x605265b1b6a1603163b0b630613061ba60b4b654b054b6a350626532a6b164b063b061b0b63061b460b4b654653264b0b680b6a763758694a6536052653250b184b064b0b730b6a7637570b3b073a6536052653250b1b671b341a3414031612043ba6375b073435175baa5b4a1b454b1) = box19941_16_gram195_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x605265b1b6a1603163b0b630613061ba60b4b654b054b6a350626532a6b164b063b061b0b63061b460b4b654653264b0b680b6a763758694a6536052653250b184b064b0b730b6a7637570b3b073a6536052653250b1b671b341a3414031612043ba6375b073435175baa5b4a1b454b1 box19941_16_gram195_run0_eq (box19941_16_gram195_run32_eq)

def box19941_16_gram195 : Tree 12 := .close 56 0x605265b1b6a1603163b0b630613061ba60b4b654b054b6a350626532a6b164b063b061b0b63061b460b4b654653264b0b680b6a763758694a6536052653250b184b064b0b730b6a7637570b3b073a6536052653250b1b671b341a3414031612043ba6375b073435175baa5b4a1b454b1
private theorem box19941_16_gram195_checked : box19941_16_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram194_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram195_run (by decide +kernel)

private def box19941_16_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram194_right.bind (run row19941Orientation.signs 32 0xb1a661a5a16561b4a563b6536152653264b063b0b630b6a7a675637560b4b754a6536052653250b140b1b671b741a341612074bab6a76375b754b073a65375b14351b341703175ba74ba43ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram196_run0 : Option (Grid 12) := box19941_16_gram196_run0Rows.map Grid.ofRows
private theorem box19941_16_gram196_run0_eq : (box19941_16_gram194_right.bind (run row19941Orientation.signs 32 0xb1a661a5a16561b4a563b6536152653264b063b0b630b6a7a675637560b4b754a6536052653250b140b1b671b741a341612074bab6a76375b754b073a65375b14351b341703175ba74ba43ba71baa5b4a1b454b1)) = box19941_16_gram196_run0 := by decide +kernel

private def box19941_16_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram196_run0.bind (run row19941Orientation.signs 10 0xb1a661a5a16561b4a563b6536152653264b063b0))).map Grid.toRows)
private def box19941_16_gram196_run32 : Option (Grid 12) := box19941_16_gram196_run32Rows.map Grid.ofRows
private theorem box19941_16_gram196_run32_eq : (box19941_16_gram196_run0.bind (run row19941Orientation.signs 10 0xb1a661a5a16561b4a563b6536152653264b063b0)) = box19941_16_gram196_run32 := by decide +kernel

private theorem box19941_16_gram196_run : box19941_16_gram194_right.bind (run row19941Orientation.signs 42 0xb1a661a5a16561b4a563b6536152653264b063b0b630b6a7a675637560b4b754a6536052653250b140b1b671b741a341612074bab6a76375b754b073a65375b14351b341703175ba74ba43ba71baa5b4a1b454b1) = box19941_16_gram196_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xb1a661a5a16561b4a563b6536152653264b063b0b630b6a7a675637560b4b754a6536052653250b140b1b671b741a341612074bab6a76375b754b073a65375b14351b341703175ba74ba43ba71baa5b4a1b454b1 box19941_16_gram196_run0_eq (box19941_16_gram196_run32_eq)

def box19941_16_gram196 : Tree 12 := .close 42 0xb1a661a5a16561b4a563b6536152653264b063b0b630b6a7a675637560b4b754a6536052653250b140b1b671b741a341612074bab6a76375b754b073a65375b14351b341703175ba74ba43ba71baa5b4a1b454b1
private theorem box19941_16_gram196_checked : box19941_16_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram196_run (by decide +kernel)

def box19941_16_gram194 : Tree 12 := .split 38 0x653270b1b730632070b46052653250b140b1632074ba71bab073605250b17051b73075ba71bab754b0736571705175ba74bab75474bab754a5b374534351a34175baa5b4a1b454b1b051b731 4 11 (56861732013594) box19941_16_gram195 box19941_16_gram196
private theorem box19941_16_gram194_checked : box19941_16_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram192_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram194_run box19941_16_gram194_left_eq box19941_16_gram194_right_eq box19941_16_gram195_checked box19941_16_gram196_checked

def box19941_16_gram192 : Tree 12 := .split 2 0x435154b1 1 11 (79948863757263) box19941_16_gram193 box19941_16_gram194
private theorem box19941_16_gram192_checked : box19941_16_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram186_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram192_run box19941_16_gram192_left_eq box19941_16_gram192_right_eq box19941_16_gram193_checked box19941_16_gram194_checked

def box19941_16_gram186 : Tree 12 := .split 0 0x0 4 11 (45318166141760) box19941_16_gram187 box19941_16_gram192
private theorem box19941_16_gram186_checked : box19941_16_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram185_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram186_run box19941_16_gram186_left_eq box19941_16_gram186_right_eq box19941_16_gram187_checked box19941_16_gram192_checked

private def box19941_16_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram185_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_16_gram197_run0 : Option (Grid 12) := box19941_16_gram197_run0Rows.map Grid.ofRows
private theorem box19941_16_gram197_run0_eq : (box19941_16_gram185_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_16_gram197_run0 := by decide +kernel

private theorem box19941_16_gram197_run : box19941_16_gram185_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_16_gram197_run0 :=
  box19941_16_gram197_run0_eq

def box19941_16_gram197 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_16_gram197_checked : box19941_16_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram197_run (by decide +kernel)

def box19941_16_gram185 : Tree 12 := .split 1 0xb251 3 11 (-91492429629099) box19941_16_gram186 box19941_16_gram197
private theorem box19941_16_gram185_checked : box19941_16_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram185_run box19941_16_gram185_left_eq box19941_16_gram185_right_eq box19941_16_gram186_checked box19941_16_gram197_checked

private def box19941_16_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram184_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_16_gram198_run0 : Option (Grid 12) := box19941_16_gram198_run0Rows.map Grid.ofRows
private theorem box19941_16_gram198_run0_eq : (box19941_16_gram184_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_16_gram198_run0 := by decide +kernel

private theorem box19941_16_gram198_run : box19941_16_gram184_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_16_gram198_run0 :=
  box19941_16_gram198_run0_eq

private def box19941_16_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram198_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram198_left : Option (Grid 12) := box19941_16_gram198_leftRows.map Grid.ofRows
private theorem box19941_16_gram198_left_eq : splitChild? row19941Orientation.signs box19941_16_gram198_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram198_left := by decide +kernel

private def box19941_16_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram198_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram198_right : Option (Grid 12) := box19941_16_gram198_rightRows.map Grid.ofRows
private theorem box19941_16_gram198_right_eq : splitChild? row19941Orientation.signs box19941_16_gram198_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram198_right := by decide +kernel

private def box19941_16_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram198_left.bind (run row19941Orientation.signs 2 0xb253b731))).map Grid.toRows)
private def box19941_16_gram199_run0 : Option (Grid 12) := box19941_16_gram199_run0Rows.map Grid.ofRows
private theorem box19941_16_gram199_run0_eq : (box19941_16_gram198_left.bind (run row19941Orientation.signs 2 0xb253b731)) = box19941_16_gram199_run0 := by decide +kernel

private theorem box19941_16_gram199_run : box19941_16_gram198_left.bind (run row19941Orientation.signs 2 0xb253b731) = box19941_16_gram199_run0 :=
  box19941_16_gram199_run0_eq

private def box19941_16_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram199_run0 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram199_left : Option (Grid 12) := box19941_16_gram199_leftRows.map Grid.ofRows
private theorem box19941_16_gram199_left_eq : splitChild? row19941Orientation.signs box19941_16_gram199_run0 0 0 4 11 (45318166141760) false = box19941_16_gram199_left := by decide +kernel

private def box19941_16_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram199_run0 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram199_right : Option (Grid 12) := box19941_16_gram199_rightRows.map Grid.ofRows
private theorem box19941_16_gram199_right_eq : splitChild? row19941Orientation.signs box19941_16_gram199_run0 0 0 4 11 (45318166141760) true = box19941_16_gram199_right := by decide +kernel

private def box19941_16_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram199_left.bind (run row19941Orientation.signs 32 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a6535062653263b060b4b654653264b0b620637560b46532b680b6a7637560b4869480a36052a6326532a03184b064b0a130b6a7637550b4a0b380a3a63265324031a630632075ba43baa054a8b3a5b3b7a3a253a0436052a5326532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram200_run0 : Option (Grid 12) := box19941_16_gram200_run0Rows.map Grid.ofRows
private theorem box19941_16_gram200_run0_eq : (box19941_16_gram199_left.bind (run row19941Orientation.signs 32 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a6535062653263b060b4b654653264b0b620637560b46532b680b6a7637560b4869480a36052a6326532a03184b064b0a130b6a7637550b4a0b380a3a63265324031a630632075ba43baa054a8b3a5b3b7a3a253a0436052a5326532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1)) = box19941_16_gram200_run0 := by decide +kernel

private def box19941_16_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram200_run0.bind (run row19941Orientation.signs 32 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a6535062653263b060b4b654653264b0b620637560b46532b680b6a7637560b4869480a36052a6326532a03184b064b0a130b6a7637550b4a0b380a3a63265324031))).map Grid.toRows)
private def box19941_16_gram200_run32 : Option (Grid 12) := box19941_16_gram200_run32Rows.map Grid.ofRows
private theorem box19941_16_gram200_run32_eq : (box19941_16_gram200_run0.bind (run row19941Orientation.signs 32 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a6535062653263b060b4b654653264b0b620637560b46532b680b6a7637560b4869480a36052a6326532a03184b064b0a130b6a7637550b4a0b380a3a63265324031)) = box19941_16_gram200_run32 := by decide +kernel

private def box19941_16_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram200_run32.bind (run row19941Orientation.signs 22 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a653))).map Grid.toRows)
private def box19941_16_gram200_run64 : Option (Grid 12) := box19941_16_gram200_run64Rows.map Grid.ofRows
private theorem box19941_16_gram200_run64_eq : (box19941_16_gram200_run32.bind (run row19941Orientation.signs 22 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a653)) = box19941_16_gram200_run64 := by decide +kernel

private theorem box19941_16_gram200_run : box19941_16_gram199_left.bind (run row19941Orientation.signs 86 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a6535062653263b060b4b654653264b0b620637560b46532b680b6a7637560b4869480a36052a6326532a03184b064b0a130b6a7637550b4a0b380a3a63265324031a630632075ba43baa054a8b3a5b3b7a3a253a0436052a5326532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1) = box19941_16_gram200_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a6535062653263b060b4b654653264b0b620637560b46532b680b6a7637560b4869480a36052a6326532a03184b064b0a130b6a7637550b4a0b380a3a63265324031a630632075ba43baa054a8b3a5b3b7a3a253a0436052a5326532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1 box19941_16_gram200_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a6535062653263b060b4b654653264b0b620637560b46532b680b6a7637560b4869480a36052a6326532a03184b064b0a130b6a7637550b4a0b380a3a63265324031 box19941_16_gram200_run32_eq (box19941_16_gram200_run64_eq))

def box19941_16_gram200 : Tree 12 := .close 86 0x809480a3a0639062605265325021a8b084b063b021b092b621b560b4b054b6a3b2a380a3a263a063b653a6535062653263b060b4b654653264b0b620637560b46532b680b6a7637560b4869480a36052a6326532a03184b064b0a130b6a7637550b4a0b380a3a63265324031a630632075ba43baa054a8b3a5b3b7a3a253a0436052a5326532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1
private theorem box19941_16_gram200_checked : box19941_16_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram200_run (by decide +kernel)

private def box19941_16_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram199_right.bind (run row19941Orientation.signs 7 0xb07370b4403175ba74ba43baa5b4))).map Grid.toRows)
private def box19941_16_gram201_run0 : Option (Grid 12) := box19941_16_gram201_run0Rows.map Grid.ofRows
private theorem box19941_16_gram201_run0_eq : (box19941_16_gram199_right.bind (run row19941Orientation.signs 7 0xb07370b4403175ba74ba43baa5b4)) = box19941_16_gram201_run0 := by decide +kernel

private theorem box19941_16_gram201_run : box19941_16_gram199_right.bind (run row19941Orientation.signs 7 0xb07370b4403175ba74ba43baa5b4) = box19941_16_gram201_run0 :=
  box19941_16_gram201_run0_eq

private def box19941_16_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram201_run0 0 0 1 11 (103035995500932) false).map Grid.toRows)
private def box19941_16_gram201_left : Option (Grid 12) := box19941_16_gram201_leftRows.map Grid.ofRows
private theorem box19941_16_gram201_left_eq : splitChild? row19941Orientation.signs box19941_16_gram201_run0 0 0 1 11 (103035995500932) false = box19941_16_gram201_left := by decide +kernel

private def box19941_16_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram201_run0 0 0 1 11 (103035995500932) true).map Grid.toRows)
private def box19941_16_gram201_right : Option (Grid 12) := box19941_16_gram201_rightRows.map Grid.ofRows
private theorem box19941_16_gram201_right_eq : splitChild? row19941Orientation.signs box19941_16_gram201_run0 0 0 1 11 (103035995500932) true = box19941_16_gram201_right := by decide +kernel

private def box19941_16_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram201_left.bind (run row19941Orientation.signs 28 0x653263206052653250b1b7306320b07370b4b073b73074ba70b4b73074ba70b4b07365714351b730612074ba70b4605254b150b1b051b731))).map Grid.toRows)
private def box19941_16_gram202_run0 : Option (Grid 12) := box19941_16_gram202_run0Rows.map Grid.ofRows
private theorem box19941_16_gram202_run0_eq : (box19941_16_gram201_left.bind (run row19941Orientation.signs 28 0x653263206052653250b1b7306320b07370b4b073b73074ba70b4b73074ba70b4b07365714351b730612074ba70b4605254b150b1b051b731)) = box19941_16_gram202_run0 := by decide +kernel

private theorem box19941_16_gram202_run : box19941_16_gram201_left.bind (run row19941Orientation.signs 28 0x653263206052653250b1b7306320b07370b4b073b73074ba70b4b73074ba70b4b07365714351b730612074ba70b4605254b150b1b051b731) = box19941_16_gram202_run0 :=
  box19941_16_gram202_run0_eq

private def box19941_16_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram202_run0 0 0 4 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram202_left : Option (Grid 12) := box19941_16_gram202_leftRows.map Grid.ofRows
private theorem box19941_16_gram202_left_eq : splitChild? row19941Orientation.signs box19941_16_gram202_run0 0 0 4 11 (56861732013594) false = box19941_16_gram202_left := by decide +kernel

private def box19941_16_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram202_run0 0 0 4 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram202_right : Option (Grid 12) := box19941_16_gram202_rightRows.map Grid.ofRows
private theorem box19941_16_gram202_right_eq : splitChild? row19941Orientation.signs box19941_16_gram202_run0 0 0 4 11 (56861732013594) true = box19941_16_gram202_right := by decide +kernel

private def box19941_16_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram202_left.bind (run row19941Orientation.signs 32 0x63ba63a5a365b654a653653264b063b060b4b6546532b680637560b486946532a34184b064b0b6a76375b754a6534351a341403175ba74ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram203_run0 : Option (Grid 12) := box19941_16_gram203_run0Rows.map Grid.ofRows
private theorem box19941_16_gram203_run0_eq : (box19941_16_gram202_left.bind (run row19941Orientation.signs 32 0x63ba63a5a365b654a653653264b063b060b4b6546532b680637560b486946532a34184b064b0b6a76375b754a6534351a341403175ba74ba43baa5b4a1b454b1)) = box19941_16_gram203_run0 := by decide +kernel

private theorem box19941_16_gram203_run : box19941_16_gram202_left.bind (run row19941Orientation.signs 32 0x63ba63a5a365b654a653653264b063b060b4b6546532b680637560b486946532a34184b064b0b6a76375b754a6534351a341403175ba74ba43baa5b4a1b454b1) = box19941_16_gram203_run0 :=
  box19941_16_gram203_run0_eq

def box19941_16_gram203 : Tree 12 := .close 32 0x63ba63a5a365b654a653653264b063b060b4b6546532b680637560b486946532a34184b064b0b6a76375b754a6534351a341403175ba74ba43baa5b4a1b454b1
private theorem box19941_16_gram203_checked : box19941_16_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram202_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram203_run (by decide +kernel)

private def box19941_16_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram202_right.bind (run row19941Orientation.signs 32 0xa1b5a16561a4a563a6536152653264b063b0b630b6a7a675637575b4b75460b3653274bab6a7637575b460b4b754a6536532b671a341612074bab6a76375b754a65375b1435175ba74ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram204_run0 : Option (Grid 12) := box19941_16_gram204_run0Rows.map Grid.ofRows
private theorem box19941_16_gram204_run0_eq : (box19941_16_gram202_right.bind (run row19941Orientation.signs 32 0xa1b5a16561a4a563a6536152653264b063b0b630b6a7a675637575b4b75460b3653274bab6a7637575b460b4b754a6536532b671a341612074bab6a76375b754a65375b1435175ba74ba71baa5b4a1b454b1)) = box19941_16_gram204_run0 := by decide +kernel

private def box19941_16_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram204_run0.bind (run row19941Orientation.signs 9 0xa1b5a16561a4a563a6536152653264b063b0))).map Grid.toRows)
private def box19941_16_gram204_run32 : Option (Grid 12) := box19941_16_gram204_run32Rows.map Grid.ofRows
private theorem box19941_16_gram204_run32_eq : (box19941_16_gram204_run0.bind (run row19941Orientation.signs 9 0xa1b5a16561a4a563a6536152653264b063b0)) = box19941_16_gram204_run32 := by decide +kernel

private theorem box19941_16_gram204_run : box19941_16_gram202_right.bind (run row19941Orientation.signs 41 0xa1b5a16561a4a563a6536152653264b063b0b630b6a7a675637575b4b75460b3653274bab6a7637575b460b4b754a6536532b671a341612074bab6a76375b754a65375b1435175ba74ba71baa5b4a1b454b1) = box19941_16_gram204_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xa1b5a16561a4a563a6536152653264b063b0b630b6a7a675637575b4b75460b3653274bab6a7637575b460b4b754a6536532b671a341612074bab6a76375b754a65375b1435175ba74ba71baa5b4a1b454b1 box19941_16_gram204_run0_eq (box19941_16_gram204_run32_eq)

def box19941_16_gram204 : Tree 12 := .close 41 0xa1b5a16561a4a563a6536152653264b063b0b630b6a7a675637575b4b75460b3653274bab6a7637575b460b4b754a6536532b671a341612074bab6a76375b754a65375b1435175ba74ba71baa5b4a1b454b1
private theorem box19941_16_gram204_checked : box19941_16_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram202_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram204_run (by decide +kernel)

def box19941_16_gram202 : Tree 12 := .split 28 0x653263206052653250b1b7306320b07370b4b073b73074ba70b4b73074ba70b4b07365714351b730612074ba70b4605254b150b1b051b731 4 11 (56861732013594) box19941_16_gram203 box19941_16_gram204
private theorem box19941_16_gram202_checked : box19941_16_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram201_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram202_run box19941_16_gram202_left_eq box19941_16_gram202_right_eq box19941_16_gram203_checked box19941_16_gram204_checked

private def box19941_16_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram201_right.bind (run row19941Orientation.signs 17 0xa653653263206052653250b16320b07370b4605265714351504174ba54b1b051b731))).map Grid.toRows)
private def box19941_16_gram205_run0 : Option (Grid 12) := box19941_16_gram205_run0Rows.map Grid.ofRows
private theorem box19941_16_gram205_run0_eq : (box19941_16_gram201_right.bind (run row19941Orientation.signs 17 0xa653653263206052653250b16320b07370b4605265714351504174ba54b1b051b731)) = box19941_16_gram205_run0 := by decide +kernel

private theorem box19941_16_gram205_run : box19941_16_gram201_right.bind (run row19941Orientation.signs 17 0xa653653263206052653250b16320b07370b4605265714351504174ba54b1b051b731) = box19941_16_gram205_run0 :=
  box19941_16_gram205_run0_eq

private def box19941_16_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram205_run0 0 0 4 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram205_left : Option (Grid 12) := box19941_16_gram205_leftRows.map Grid.ofRows
private theorem box19941_16_gram205_left_eq : splitChild? row19941Orientation.signs box19941_16_gram205_run0 0 0 4 11 (56861732013594) false = box19941_16_gram205_left := by decide +kernel

private def box19941_16_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram205_run0 0 0 4 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram205_right : Option (Grid 12) := box19941_16_gram205_rightRows.map Grid.ofRows
private theorem box19941_16_gram205_right_eq : splitChild? row19941Orientation.signs box19941_16_gram205_run0 0 0 4 11 (56861732013594) true = box19941_16_gram205_right := by decide +kernel

private def box19941_16_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram205_left.bind (run row19941Orientation.signs 31 0xa36263b0b630b6a760b4a630b620632060b4b754a0b37453b253a2536052b6714351a051b341a341b0415041403164b0612075ba43bab6a7a5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram206_run0 : Option (Grid 12) := box19941_16_gram206_run0Rows.map Grid.ofRows
private theorem box19941_16_gram206_run0_eq : (box19941_16_gram205_left.bind (run row19941Orientation.signs 31 0xa36263b0b630b6a760b4a630b620632060b4b754a0b37453b253a2536052b6714351a051b341a341b0415041403164b0612075ba43bab6a7a5b4a1b454b1)) = box19941_16_gram206_run0 := by decide +kernel

private theorem box19941_16_gram206_run : box19941_16_gram205_left.bind (run row19941Orientation.signs 31 0xa36263b0b630b6a760b4a630b620632060b4b754a0b37453b253a2536052b6714351a051b341a341b0415041403164b0612075ba43bab6a7a5b4a1b454b1) = box19941_16_gram206_run0 :=
  box19941_16_gram206_run0_eq

def box19941_16_gram206 : Tree 12 := .close 31 0xa36263b0b630b6a760b4a630b620632060b4b754a0b37453b253a2536052b6714351a051b341a341b0415041403164b0612075ba43bab6a7a5b4a1b454b1
private theorem box19941_16_gram206_checked : box19941_16_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram206_run (by decide +kernel)

private def box19941_16_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram205_right.bind (run row19941Orientation.signs 32 0xa36263b0b630b6a7a675637575b460b4b754b0736052a6326532b3415041403174ba43bab6a7637575b4b754a653a2536532b341a34174ba43ba6375a5b475b4a1b454b1b341))).map Grid.toRows)
private def box19941_16_gram207_run0 : Option (Grid 12) := box19941_16_gram207_run0Rows.map Grid.ofRows
private theorem box19941_16_gram207_run0_eq : (box19941_16_gram205_right.bind (run row19941Orientation.signs 32 0xa36263b0b630b6a7a675637575b460b4b754b0736052a6326532b3415041403174ba43bab6a7637575b4b754a653a2536532b341a34174ba43ba6375a5b475b4a1b454b1b341)) = box19941_16_gram207_run0 := by decide +kernel

private def box19941_16_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram207_run0.bind (run row19941Orientation.signs 3 0xa36263b0b630))).map Grid.toRows)
private def box19941_16_gram207_run32 : Option (Grid 12) := box19941_16_gram207_run32Rows.map Grid.ofRows
private theorem box19941_16_gram207_run32_eq : (box19941_16_gram207_run0.bind (run row19941Orientation.signs 3 0xa36263b0b630)) = box19941_16_gram207_run32 := by decide +kernel

private theorem box19941_16_gram207_run : box19941_16_gram205_right.bind (run row19941Orientation.signs 35 0xa36263b0b630b6a7a675637575b460b4b754b0736052a6326532b3415041403174ba43bab6a7637575b4b754a653a2536532b341a34174ba43ba6375a5b475b4a1b454b1b341) = box19941_16_gram207_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa36263b0b630b6a7a675637575b460b4b754b0736052a6326532b3415041403174ba43bab6a7637575b4b754a653a2536532b341a34174ba43ba6375a5b475b4a1b454b1b341 box19941_16_gram207_run0_eq (box19941_16_gram207_run32_eq)

def box19941_16_gram207 : Tree 12 := .close 35 0xa36263b0b630b6a7a675637575b460b4b754b0736052a6326532b3415041403174ba43bab6a7637575b4b754a653a2536532b341a34174ba43ba6375a5b475b4a1b454b1b341
private theorem box19941_16_gram207_checked : box19941_16_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram207_run (by decide +kernel)

def box19941_16_gram205 : Tree 12 := .split 17 0xa653653263206052653250b16320b07370b4605265714351504174ba54b1b051b731 4 11 (56861732013594) box19941_16_gram206 box19941_16_gram207
private theorem box19941_16_gram205_checked : box19941_16_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram201_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram205_run box19941_16_gram205_left_eq box19941_16_gram205_right_eq box19941_16_gram206_checked box19941_16_gram207_checked

def box19941_16_gram201 : Tree 12 := .split 7 0xb07370b4403175ba74ba43baa5b4 1 11 (103035995500932) box19941_16_gram202 box19941_16_gram205
private theorem box19941_16_gram201_checked : box19941_16_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram199_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram201_run box19941_16_gram201_left_eq box19941_16_gram201_right_eq box19941_16_gram202_checked box19941_16_gram205_checked

def box19941_16_gram199 : Tree 12 := .split 2 0xb253b731 4 11 (45318166141760) box19941_16_gram200 box19941_16_gram201
private theorem box19941_16_gram199_checked : box19941_16_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram199_run box19941_16_gram199_left_eq box19941_16_gram199_right_eq box19941_16_gram200_checked box19941_16_gram201_checked

private def box19941_16_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram198_right.bind (run row19941Orientation.signs 27 0xb2a3a263b25363a2a3625362a63263203210a27621b5a2b372b3a653b25353626052a53265327231502121306320321021b5a2b3b253))).map Grid.toRows)
private def box19941_16_gram208_run0 : Option (Grid 12) := box19941_16_gram208_run0Rows.map Grid.ofRows
private theorem box19941_16_gram208_run0_eq : (box19941_16_gram198_right.bind (run row19941Orientation.signs 27 0xb2a3a263b25363a2a3625362a63263203210a27621b5a2b372b3a653b25353626052a53265327231502121306320321021b5a2b3b253)) = box19941_16_gram208_run0 := by decide +kernel

private theorem box19941_16_gram208_run : box19941_16_gram198_right.bind (run row19941Orientation.signs 27 0xb2a3a263b25363a2a3625362a63263203210a27621b5a2b372b3a653b25353626052a53265327231502121306320321021b5a2b3b253) = box19941_16_gram208_run0 :=
  box19941_16_gram208_run0_eq

def box19941_16_gram208 : Tree 12 := .close 27 0xb2a3a263b25363a2a3625362a63263203210a27621b5a2b372b3a653b25353626052a53265327231502121306320321021b5a2b3b253
private theorem box19941_16_gram208_checked : box19941_16_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram198_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram208_run (by decide +kernel)

def box19941_16_gram198 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-91492429629099) box19941_16_gram199 box19941_16_gram208
private theorem box19941_16_gram198_checked : box19941_16_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram184_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram198_run box19941_16_gram198_left_eq box19941_16_gram198_right_eq box19941_16_gram199_checked box19941_16_gram208_checked

def box19941_16_gram184 : Tree 12 := .split 0 0x0 1 11 (91492429629098) box19941_16_gram185 box19941_16_gram198
theorem box19941_16_gram184_checked : box19941_16_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram184_run box19941_16_gram184_left_eq box19941_16_gram184_right_eq box19941_16_gram185_checked box19941_16_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
