module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_19_gram316_run : box19941_19_gram278_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram278_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram278_right

private def box19941_19_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram278_right 0 0 3 11 (-80524835573146) false).map Grid.toRows)
private def box19941_19_gram316_left : Option (Grid 12) := box19941_19_gram316_leftRows.map Grid.ofRows
private theorem box19941_19_gram316_left_eq : splitChild? row19941Orientation.signs box19941_19_gram278_right 0 0 3 11 (-80524835573146) false = box19941_19_gram316_left := by decide +kernel

private def box19941_19_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram278_right 0 0 3 11 (-80524835573146) true).map Grid.toRows)
private def box19941_19_gram316_right : Option (Grid 12) := box19941_19_gram316_rightRows.map Grid.ofRows
private theorem box19941_19_gram316_right_eq : splitChild? row19941Orientation.signs box19941_19_gram278_right 0 0 3 11 (-80524835573146) true = box19941_19_gram316_right := by decide +kernel

private def box19941_19_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram316_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731))).map Grid.toRows)
private def box19941_19_gram317_run0 : Option (Grid 12) := box19941_19_gram317_run0Rows.map Grid.ofRows
private theorem box19941_19_gram317_run0_eq : (box19941_19_gram316_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731)) = box19941_19_gram317_run0 := by decide +kernel

private theorem box19941_19_gram317_run : box19941_19_gram316_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731) = box19941_19_gram317_run0 :=
  box19941_19_gram317_run0_eq

private def box19941_19_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram317_run0 0 0 4 11 (161577011761072) false).map Grid.toRows)
private def box19941_19_gram317_left : Option (Grid 12) := box19941_19_gram317_leftRows.map Grid.ofRows
private theorem box19941_19_gram317_left_eq : splitChild? row19941Orientation.signs box19941_19_gram317_run0 0 0 4 11 (161577011761072) false = box19941_19_gram317_left := by decide +kernel

private def box19941_19_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram317_run0 0 0 4 11 (161577011761072) true).map Grid.toRows)
private def box19941_19_gram317_right : Option (Grid 12) := box19941_19_gram317_rightRows.map Grid.ofRows
private theorem box19941_19_gram317_right_eq : splitChild? row19941Orientation.signs box19941_19_gram317_run0 0 0 4 11 (161577011761072) true = box19941_19_gram317_right := by decide +kernel

private theorem box19941_19_gram318_run : box19941_19_gram317_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram317_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram317_left

private def box19941_19_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram317_left 0 0 1 11 (148900112384409) false).map Grid.toRows)
private def box19941_19_gram318_left : Option (Grid 12) := box19941_19_gram318_leftRows.map Grid.ofRows
private theorem box19941_19_gram318_left_eq : splitChild? row19941Orientation.signs box19941_19_gram317_left 0 0 1 11 (148900112384409) false = box19941_19_gram318_left := by decide +kernel

private def box19941_19_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram317_left 0 0 1 11 (148900112384409) true).map Grid.toRows)
private def box19941_19_gram318_right : Option (Grid 12) := box19941_19_gram318_rightRows.map Grid.ofRows
private theorem box19941_19_gram318_right_eq : splitChild? row19941Orientation.signs box19941_19_gram317_left 0 0 1 11 (148900112384409) true = box19941_19_gram318_right := by decide +kernel

private def box19941_19_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram318_left.bind (run row19941Orientation.signs 32 0x87948471874174ba64a791a48794b974a974a674a1748471b741874174ba87948471b741874174ba8794b74174ba8471b74174bab74184b074bab74174bab251b051b731b031))).map Grid.toRows)
private def box19941_19_gram319_run0 : Option (Grid 12) := box19941_19_gram319_run0Rows.map Grid.ofRows
private theorem box19941_19_gram319_run0_eq : (box19941_19_gram318_left.bind (run row19941Orientation.signs 32 0x87948471874174ba64a791a48794b974a974a674a1748471b741874174ba87948471b741874174ba8794b74174ba8471b74174bab74184b074bab74174bab251b051b731b031)) = box19941_19_gram319_run0 := by decide +kernel

private def box19941_19_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram319_run0.bind (run row19941Orientation.signs 3 0x879484718741))).map Grid.toRows)
private def box19941_19_gram319_run32 : Option (Grid 12) := box19941_19_gram319_run32Rows.map Grid.ofRows
private theorem box19941_19_gram319_run32_eq : (box19941_19_gram319_run0.bind (run row19941Orientation.signs 3 0x879484718741)) = box19941_19_gram319_run32 := by decide +kernel

private theorem box19941_19_gram319_run : box19941_19_gram318_left.bind (run row19941Orientation.signs 35 0x87948471874174ba64a791a48794b974a974a674a1748471b741874174ba87948471b741874174ba8794b74174ba8471b74174bab74184b074bab74174bab251b051b731b031) = box19941_19_gram319_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x87948471874174ba64a791a48794b974a974a674a1748471b741874174ba87948471b741874174ba8794b74174ba8471b74174bab74184b074bab74174bab251b051b731b031 box19941_19_gram319_run0_eq (box19941_19_gram319_run32_eq)

private def box19941_19_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram319_run32 0 0 3 11 (-108835287539967) false).map Grid.toRows)
private def box19941_19_gram319_left : Option (Grid 12) := box19941_19_gram319_leftRows.map Grid.ofRows
private theorem box19941_19_gram319_left_eq : splitChild? row19941Orientation.signs box19941_19_gram319_run32 0 0 3 11 (-108835287539967) false = box19941_19_gram319_left := by decide +kernel

private def box19941_19_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram319_run32 0 0 3 11 (-108835287539967) true).map Grid.toRows)
private def box19941_19_gram319_right : Option (Grid 12) := box19941_19_gram319_rightRows.map Grid.ofRows
private theorem box19941_19_gram319_right_eq : splitChild? row19941Orientation.signs box19941_19_gram319_run32 0 0 3 11 (-108835287539967) true = box19941_19_gram319_right := by decide +kernel

private def box19941_19_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram319_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram320_run0 : Option (Grid 12) := box19941_19_gram320_run0Rows.map Grid.ofRows
private theorem box19941_19_gram320_run0_eq : (box19941_19_gram319_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram320_run0 := by decide +kernel

private theorem box19941_19_gram320_run : box19941_19_gram319_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram320_run0 :=
  box19941_19_gram320_run0_eq

def box19941_19_gram320 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram320_checked : box19941_19_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram319_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram320_run (by decide +kernel)

private def box19941_19_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram319_right.bind (run row19941Orientation.signs 32 0x617363b271926372b632b2917291976192617261213061203210b6a77296219661846084a67491748073615265328691849163919761403184b0648060b9b6a787946184a67491749074b073807390626152653292b186916391439164817081847187419041973184b086a7879461949174a8b39783b073807370818471874184b043ba93b8a3b781b3b253b031))).map Grid.toRows)
private def box19941_19_gram321_run0 : Option (Grid 12) := box19941_19_gram321_run0Rows.map Grid.ofRows
private theorem box19941_19_gram321_run0_eq : (box19941_19_gram319_right.bind (run row19941Orientation.signs 32 0x617363b271926372b632b2917291976192617261213061203210b6a77296219661846084a67491748073615265328691849163919761403184b0648060b9b6a787946184a67491749074b073807390626152653292b186916391439164817081847187419041973184b086a7879461949174a8b39783b073807370818471874184b043ba93b8a3b781b3b253b031)) = box19941_19_gram321_run0 := by decide +kernel

private def box19941_19_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram321_run0.bind (run row19941Orientation.signs 32 0x617363b271926372b632b2917291976192617261213061203210b6a77296219661846084a67491748073615265328691849163919761403184b0648060b9b6a787946184a67491749074b0738073))).map Grid.toRows)
private def box19941_19_gram321_run32 : Option (Grid 12) := box19941_19_gram321_run32Rows.map Grid.ofRows
private theorem box19941_19_gram321_run32_eq : (box19941_19_gram321_run0.bind (run row19941Orientation.signs 32 0x617363b271926372b632b2917291976192617261213061203210b6a77296219661846084a67491748073615265328691849163919761403184b0648060b9b6a787946184a67491749074b0738073)) = box19941_19_gram321_run32 := by decide +kernel

private def box19941_19_gram321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram321_run32.bind (run row19941Orientation.signs 7 0x617363b271926372b632b2917291))).map Grid.toRows)
private def box19941_19_gram321_run64 : Option (Grid 12) := box19941_19_gram321_run64Rows.map Grid.ofRows
private theorem box19941_19_gram321_run64_eq : (box19941_19_gram321_run32.bind (run row19941Orientation.signs 7 0x617363b271926372b632b2917291)) = box19941_19_gram321_run64 := by decide +kernel

private theorem box19941_19_gram321_run : box19941_19_gram319_right.bind (run row19941Orientation.signs 71 0x617363b271926372b632b2917291976192617261213061203210b6a77296219661846084a67491748073615265328691849163919761403184b0648060b9b6a787946184a67491749074b073807390626152653292b186916391439164817081847187419041973184b086a7879461949174a8b39783b073807370818471874184b043ba93b8a3b781b3b253b031) = box19941_19_gram321_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x617363b271926372b632b2917291976192617261213061203210b6a77296219661846084a67491748073615265328691849163919761403184b0648060b9b6a787946184a67491749074b073807390626152653292b186916391439164817081847187419041973184b086a7879461949174a8b39783b073807370818471874184b043ba93b8a3b781b3b253b031 box19941_19_gram321_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x617363b271926372b632b2917291976192617261213061203210b6a77296219661846084a67491748073615265328691849163919761403184b0648060b9b6a787946184a67491749074b0738073 box19941_19_gram321_run32_eq (box19941_19_gram321_run64_eq))

def box19941_19_gram321 : Tree 12 := .close 71 0x617363b271926372b632b2917291976192617261213061203210b6a77296219661846084a67491748073615265328691849163919761403184b0648060b9b6a787946184a67491749074b073807390626152653292b186916391439164817081847187419041973184b086a7879461949174a8b39783b073807370818471874184b043ba93b8a3b781b3b253b031
private theorem box19941_19_gram321_checked : box19941_19_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram319_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram321_run (by decide +kernel)

def box19941_19_gram319 : Tree 12 := .split 35 0x87948471874174ba64a791a48794b974a974a674a1748471b741874174ba87948471b741874174ba8794b74174ba8471b74174bab74184b074bab74174bab251b051b731b031 3 11 (-108835287539967) box19941_19_gram320 box19941_19_gram321
private theorem box19941_19_gram319_checked : box19941_19_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram318_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram319_run box19941_19_gram319_left_eq box19941_19_gram319_right_eq box19941_19_gram320_checked box19941_19_gram321_checked

private def box19941_19_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram318_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram322_run0 : Option (Grid 12) := box19941_19_gram322_run0Rows.map Grid.ofRows
private theorem box19941_19_gram322_run0_eq : (box19941_19_gram318_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram322_run0 := by decide +kernel

private theorem box19941_19_gram322_run : box19941_19_gram318_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram322_run0 :=
  box19941_19_gram322_run0_eq

def box19941_19_gram322 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram322_checked : box19941_19_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram318_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram322_run (by decide +kernel)

def box19941_19_gram318 : Tree 12 := .split 0 0x0 1 11 (148900112384409) box19941_19_gram319 box19941_19_gram322
private theorem box19941_19_gram318_checked : box19941_19_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram317_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram318_run box19941_19_gram318_left_eq box19941_19_gram318_right_eq box19941_19_gram319_checked box19941_19_gram322_checked

private def box19941_19_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram317_right.bind (run row19941Orientation.signs 12 0x7194978491848471874174ba84b974b9b7a48794b97484b0))).map Grid.toRows)
private def box19941_19_gram323_run0 : Option (Grid 12) := box19941_19_gram323_run0Rows.map Grid.ofRows
private theorem box19941_19_gram323_run0_eq : (box19941_19_gram317_right.bind (run row19941Orientation.signs 12 0x7194978491848471874174ba84b974b9b7a48794b97484b0)) = box19941_19_gram323_run0 := by decide +kernel

private theorem box19941_19_gram323_run : box19941_19_gram317_right.bind (run row19941Orientation.signs 12 0x7194978491848471874174ba84b974b9b7a48794b97484b0) = box19941_19_gram323_run0 :=
  box19941_19_gram323_run0_eq

def box19941_19_gram323 : Tree 12 := .close 12 0x7194978491848471874174ba84b974b9b7a48794b97484b0
private theorem box19941_19_gram323_checked : box19941_19_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram317_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram323_run (by decide +kernel)

def box19941_19_gram317 : Tree 12 := .split 6 0xb051b73174ba81b3b153b731 4 11 (161577011761072) box19941_19_gram318 box19941_19_gram323
private theorem box19941_19_gram317_checked : box19941_19_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram316_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram317_run box19941_19_gram317_left_eq box19941_19_gram317_right_eq box19941_19_gram318_checked box19941_19_gram323_checked

private def box19941_19_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram316_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_19_gram324_run0 : Option (Grid 12) := box19941_19_gram324_run0Rows.map Grid.ofRows
private theorem box19941_19_gram324_run0_eq : (box19941_19_gram316_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_19_gram324_run0 := by decide +kernel

private theorem box19941_19_gram324_run : box19941_19_gram316_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_19_gram324_run0 :=
  box19941_19_gram324_run0_eq

private def box19941_19_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram324_run0 0 0 1 11 (161577011761072) false).map Grid.toRows)
private def box19941_19_gram324_left : Option (Grid 12) := box19941_19_gram324_leftRows.map Grid.ofRows
private theorem box19941_19_gram324_left_eq : splitChild? row19941Orientation.signs box19941_19_gram324_run0 0 0 1 11 (161577011761072) false = box19941_19_gram324_left := by decide +kernel

private def box19941_19_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram324_run0 0 0 1 11 (161577011761072) true).map Grid.toRows)
private def box19941_19_gram324_right : Option (Grid 12) := box19941_19_gram324_rightRows.map Grid.ofRows
private theorem box19941_19_gram324_right_eq : splitChild? row19941Orientation.signs box19941_19_gram324_run0 0 0 1 11 (161577011761072) true = box19941_19_gram324_right := by decide +kernel

private def box19941_19_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram324_left.bind (run row19941Orientation.signs 3 0x708181b0b051))).map Grid.toRows)
private def box19941_19_gram325_run0 : Option (Grid 12) := box19941_19_gram325_run0Rows.map Grid.ofRows
private theorem box19941_19_gram325_run0_eq : (box19941_19_gram324_left.bind (run row19941Orientation.signs 3 0x708181b0b051)) = box19941_19_gram325_run0 := by decide +kernel

private theorem box19941_19_gram325_run : box19941_19_gram324_left.bind (run row19941Orientation.signs 3 0x708181b0b051) = box19941_19_gram325_run0 :=
  box19941_19_gram325_run0_eq

private def box19941_19_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram325_run0 0 0 4 11 (161577011761072) false).map Grid.toRows)
private def box19941_19_gram325_left : Option (Grid 12) := box19941_19_gram325_leftRows.map Grid.ofRows
private theorem box19941_19_gram325_left_eq : splitChild? row19941Orientation.signs box19941_19_gram325_run0 0 0 4 11 (161577011761072) false = box19941_19_gram325_left := by decide +kernel

private def box19941_19_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram325_run0 0 0 4 11 (161577011761072) true).map Grid.toRows)
private def box19941_19_gram325_right : Option (Grid 12) := box19941_19_gram325_rightRows.map Grid.ofRows
private theorem box19941_19_gram325_right_eq : splitChild? row19941Orientation.signs box19941_19_gram325_run0 0 0 4 11 (161577011761072) true = box19941_19_gram325_right := by decide +kernel

private theorem box19941_19_gram326_run : box19941_19_gram325_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram325_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram325_left

private def box19941_19_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram325_left 0 0 3 11 (-52193077996957) false).map Grid.toRows)
private def box19941_19_gram326_left : Option (Grid 12) := box19941_19_gram326_leftRows.map Grid.ofRows
private theorem box19941_19_gram326_left_eq : splitChild? row19941Orientation.signs box19941_19_gram325_left 0 0 3 11 (-52193077996957) false = box19941_19_gram326_left := by decide +kernel

private def box19941_19_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram325_left 0 0 3 11 (-52193077996957) true).map Grid.toRows)
private def box19941_19_gram326_right : Option (Grid 12) := box19941_19_gram326_rightRows.map Grid.ofRows
private theorem box19941_19_gram326_right_eq : splitChild? row19941Orientation.signs box19941_19_gram325_left 0 0 3 11 (-52193077996957) true = box19941_19_gram326_right := by decide +kernel

private def box19941_19_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram326_left.bind (run row19941Orientation.signs 2 0x43bab253))).map Grid.toRows)
private def box19941_19_gram327_run0 : Option (Grid 12) := box19941_19_gram327_run0Rows.map Grid.ofRows
private theorem box19941_19_gram327_run0_eq : (box19941_19_gram326_left.bind (run row19941Orientation.signs 2 0x43bab253)) = box19941_19_gram327_run0 := by decide +kernel

private theorem box19941_19_gram327_run : box19941_19_gram326_left.bind (run row19941Orientation.signs 2 0x43bab253) = box19941_19_gram327_run0 :=
  box19941_19_gram327_run0_eq

private def box19941_19_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram327_run0 0 0 1 11 (138624396537688) false).map Grid.toRows)
private def box19941_19_gram327_left : Option (Grid 12) := box19941_19_gram327_leftRows.map Grid.ofRows
private theorem box19941_19_gram327_left_eq : splitChild? row19941Orientation.signs box19941_19_gram327_run0 0 0 1 11 (138624396537688) false = box19941_19_gram327_left := by decide +kernel

private def box19941_19_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram327_run0 0 0 1 11 (138624396537688) true).map Grid.toRows)
private def box19941_19_gram327_right : Option (Grid 12) := box19941_19_gram327_rightRows.map Grid.ofRows
private theorem box19941_19_gram327_right_eq : splitChild? row19941Orientation.signs box19941_19_gram327_run0 0 0 1 11 (138624396537688) true = box19941_19_gram327_right := by decide +kernel

private def box19941_19_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram327_left.bind (run row19941Orientation.signs 25 0xb362b6326391b29121306120321021b9b6a7b974a67491749783b74174ba93b8b97487b3b74174bab74174bab74174bab731))).map Grid.toRows)
private def box19941_19_gram328_run0 : Option (Grid 12) := box19941_19_gram328_run0Rows.map Grid.ofRows
private theorem box19941_19_gram328_run0_eq : (box19941_19_gram327_left.bind (run row19941Orientation.signs 25 0xb362b6326391b29121306120321021b9b6a7b974a67491749783b74174ba93b8b97487b3b74174bab74174bab74174bab731)) = box19941_19_gram328_run0 := by decide +kernel

private theorem box19941_19_gram328_run : box19941_19_gram327_left.bind (run row19941Orientation.signs 25 0xb362b6326391b29121306120321021b9b6a7b974a67491749783b74174ba93b8b97487b3b74174bab74174bab74174bab731) = box19941_19_gram328_run0 :=
  box19941_19_gram328_run0_eq

def box19941_19_gram328 : Tree 12 := .close 25 0xb362b6326391b29121306120321021b9b6a7b974a67491749783b74174ba93b8b97487b3b74174bab74174bab74174bab731
private theorem box19941_19_gram328_checked : box19941_19_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram327_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram328_run (by decide +kernel)

private def box19941_19_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram327_right.bind (run row19941Orientation.signs 32 0x6094907490b260b26481b0818471403184b092b0869081909740431060b96198b6a7649740977094b974917490748073a65390b290626152653292b186916391b9817081b7419041973174ba93b8a3b78794b974917497838471b7418741403184b074ba93b891b595a4b974a974a5b3a5b1b081867184714351b74174baa3b7a1b487b381b354b1b051b731))).map Grid.toRows)
private def box19941_19_gram329_run0 : Option (Grid 12) := box19941_19_gram329_run0Rows.map Grid.ofRows
private theorem box19941_19_gram329_run0_eq : (box19941_19_gram327_right.bind (run row19941Orientation.signs 32 0x6094907490b260b26481b0818471403184b092b0869081909740431060b96198b6a7649740977094b974917490748073a65390b290626152653292b186916391b9817081b7419041973174ba93b8a3b78794b974917497838471b7418741403184b074ba93b891b595a4b974a974a5b3a5b1b081867184714351b74174baa3b7a1b487b381b354b1b051b731)) = box19941_19_gram329_run0 := by decide +kernel

private def box19941_19_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram329_run0.bind (run row19941Orientation.signs 32 0x6094907490b260b26481b0818471403184b092b0869081909740431060b96198b6a7649740977094b974917490748073a65390b290626152653292b186916391b9817081b7419041973174ba))).map Grid.toRows)
private def box19941_19_gram329_run32 : Option (Grid 12) := box19941_19_gram329_run32Rows.map Grid.ofRows
private theorem box19941_19_gram329_run32_eq : (box19941_19_gram329_run0.bind (run row19941Orientation.signs 32 0x6094907490b260b26481b0818471403184b092b0869081909740431060b96198b6a7649740977094b974917490748073a65390b290626152653292b186916391b9817081b7419041973174ba)) = box19941_19_gram329_run32 := by decide +kernel

private def box19941_19_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram329_run32.bind (run row19941Orientation.signs 6 0x6094907490b260b26481b081))).map Grid.toRows)
private def box19941_19_gram329_run64 : Option (Grid 12) := box19941_19_gram329_run64Rows.map Grid.ofRows
private theorem box19941_19_gram329_run64_eq : (box19941_19_gram329_run32.bind (run row19941Orientation.signs 6 0x6094907490b260b26481b081)) = box19941_19_gram329_run64 := by decide +kernel

private theorem box19941_19_gram329_run : box19941_19_gram327_right.bind (run row19941Orientation.signs 70 0x6094907490b260b26481b0818471403184b092b0869081909740431060b96198b6a7649740977094b974917490748073a65390b290626152653292b186916391b9817081b7419041973174ba93b8a3b78794b974917497838471b7418741403184b074ba93b891b595a4b974a974a5b3a5b1b081867184714351b74174baa3b7a1b487b381b354b1b051b731) = box19941_19_gram329_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x6094907490b260b26481b0818471403184b092b0869081909740431060b96198b6a7649740977094b974917490748073a65390b290626152653292b186916391b9817081b7419041973174ba93b8a3b78794b974917497838471b7418741403184b074ba93b891b595a4b974a974a5b3a5b1b081867184714351b74174baa3b7a1b487b381b354b1b051b731 box19941_19_gram329_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x6094907490b260b26481b0818471403184b092b0869081909740431060b96198b6a7649740977094b974917490748073a65390b290626152653292b186916391b9817081b7419041973174ba box19941_19_gram329_run32_eq (box19941_19_gram329_run64_eq))

def box19941_19_gram329 : Tree 12 := .close 70 0x6094907490b260b26481b0818471403184b092b0869081909740431060b96198b6a7649740977094b974917490748073a65390b290626152653292b186916391b9817081b7419041973174ba93b8a3b78794b974917497838471b7418741403184b074ba93b891b595a4b974a974a5b3a5b1b081867184714351b74174baa3b7a1b487b381b354b1b051b731
private theorem box19941_19_gram329_checked : box19941_19_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram327_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram329_run (by decide +kernel)

def box19941_19_gram327 : Tree 12 := .split 2 0x43bab253 1 11 (138624396537688) box19941_19_gram328 box19941_19_gram329
private theorem box19941_19_gram327_checked : box19941_19_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram326_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram327_run box19941_19_gram327_left_eq box19941_19_gram327_right_eq box19941_19_gram328_checked box19941_19_gram329_checked

private def box19941_19_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram326_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_19_gram330_run0 : Option (Grid 12) := box19941_19_gram330_run0Rows.map Grid.ofRows
private theorem box19941_19_gram330_run0_eq : (box19941_19_gram326_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_19_gram330_run0 := by decide +kernel

private theorem box19941_19_gram330_run : box19941_19_gram326_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_19_gram330_run0 :=
  box19941_19_gram330_run0_eq

def box19941_19_gram330 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_19_gram330_checked : box19941_19_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram326_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram330_run (by decide +kernel)

def box19941_19_gram326 : Tree 12 := .split 0 0x0 3 11 (-52193077996957) box19941_19_gram327 box19941_19_gram330
private theorem box19941_19_gram326_checked : box19941_19_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram325_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram326_run box19941_19_gram326_left_eq box19941_19_gram326_right_eq box19941_19_gram327_checked box19941_19_gram330_checked

private def box19941_19_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram325_right.bind (run row19941Orientation.signs 2 0xb98484b0))).map Grid.toRows)
private def box19941_19_gram331_run0 : Option (Grid 12) := box19941_19_gram331_run0Rows.map Grid.ofRows
private theorem box19941_19_gram331_run0_eq : (box19941_19_gram325_right.bind (run row19941Orientation.signs 2 0xb98484b0)) = box19941_19_gram331_run0 := by decide +kernel

private theorem box19941_19_gram331_run : box19941_19_gram325_right.bind (run row19941Orientation.signs 2 0xb98484b0) = box19941_19_gram331_run0 :=
  box19941_19_gram331_run0_eq

private def box19941_19_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram331_run0 0 0 3 11 (-52193077996957) false).map Grid.toRows)
private def box19941_19_gram331_left : Option (Grid 12) := box19941_19_gram331_leftRows.map Grid.ofRows
private theorem box19941_19_gram331_left_eq : splitChild? row19941Orientation.signs box19941_19_gram331_run0 0 0 3 11 (-52193077996957) false = box19941_19_gram331_left := by decide +kernel

private def box19941_19_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram331_run0 0 0 3 11 (-52193077996957) true).map Grid.toRows)
private def box19941_19_gram331_right : Option (Grid 12) := box19941_19_gram331_rightRows.map Grid.ofRows
private theorem box19941_19_gram331_right_eq : splitChild? row19941Orientation.signs box19941_19_gram331_run0 0 0 3 11 (-52193077996957) true = box19941_19_gram331_right := by decide +kernel

private def box19941_19_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram331_left.bind (run row19941Orientation.signs 3 0x74ba81b3b731))).map Grid.toRows)
private def box19941_19_gram332_run0 : Option (Grid 12) := box19941_19_gram332_run0Rows.map Grid.ofRows
private theorem box19941_19_gram332_run0_eq : (box19941_19_gram331_left.bind (run row19941Orientation.signs 3 0x74ba81b3b731)) = box19941_19_gram332_run0 := by decide +kernel

private theorem box19941_19_gram332_run : box19941_19_gram331_left.bind (run row19941Orientation.signs 3 0x74ba81b3b731) = box19941_19_gram332_run0 :=
  box19941_19_gram332_run0_eq

private def box19941_19_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram332_run0 0 0 4 11 (184529626984456) false).map Grid.toRows)
private def box19941_19_gram332_left : Option (Grid 12) := box19941_19_gram332_leftRows.map Grid.ofRows
private theorem box19941_19_gram332_left_eq : splitChild? row19941Orientation.signs box19941_19_gram332_run0 0 0 4 11 (184529626984456) false = box19941_19_gram332_left := by decide +kernel

private def box19941_19_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram332_run0 0 0 4 11 (184529626984456) true).map Grid.toRows)
private def box19941_19_gram332_right : Option (Grid 12) := box19941_19_gram332_rightRows.map Grid.ofRows
private theorem box19941_19_gram332_right_eq : splitChild? row19941Orientation.signs box19941_19_gram332_run0 0 0 4 11 (184529626984456) true = box19941_19_gram332_right := by decide +kernel

private def box19941_19_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram332_left.bind (run row19941Orientation.signs 12 0x71949784918481748471874174bab7a4b74174bab7a4b741))).map Grid.toRows)
private def box19941_19_gram333_run0 : Option (Grid 12) := box19941_19_gram333_run0Rows.map Grid.ofRows
private theorem box19941_19_gram333_run0_eq : (box19941_19_gram332_left.bind (run row19941Orientation.signs 12 0x71949784918481748471874174bab7a4b74174bab7a4b741)) = box19941_19_gram333_run0 := by decide +kernel

private theorem box19941_19_gram333_run : box19941_19_gram332_left.bind (run row19941Orientation.signs 12 0x71949784918481748471874174bab7a4b74174bab7a4b741) = box19941_19_gram333_run0 :=
  box19941_19_gram333_run0_eq

def box19941_19_gram333 : Tree 12 := .close 12 0x71949784918481748471874174bab7a4b74174bab7a4b741
private theorem box19941_19_gram333_checked : box19941_19_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram332_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram333_run (by decide +kernel)

private def box19941_19_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram332_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_19_gram334_run0 : Option (Grid 12) := box19941_19_gram334_run0Rows.map Grid.ofRows
private theorem box19941_19_gram334_run0_eq : (box19941_19_gram332_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_19_gram334_run0 := by decide +kernel

private theorem box19941_19_gram334_run : box19941_19_gram332_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_19_gram334_run0 :=
  box19941_19_gram334_run0_eq

def box19941_19_gram334 : Tree 12 := .close 1 0xb084
private theorem box19941_19_gram334_checked : box19941_19_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram332_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram334_run (by decide +kernel)

def box19941_19_gram332 : Tree 12 := .split 3 0x74ba81b3b731 4 11 (184529626984456) box19941_19_gram333 box19941_19_gram334
private theorem box19941_19_gram332_checked : box19941_19_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram331_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram332_run box19941_19_gram332_left_eq box19941_19_gram332_right_eq box19941_19_gram333_checked box19941_19_gram334_checked

private def box19941_19_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram331_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253))).map Grid.toRows)
private def box19941_19_gram335_run0 : Option (Grid 12) := box19941_19_gram335_run0Rows.map Grid.ofRows
private theorem box19941_19_gram335_run0_eq : (box19941_19_gram331_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253)) = box19941_19_gram335_run0 := by decide +kernel

private theorem box19941_19_gram335_run : box19941_19_gram331_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253) = box19941_19_gram335_run0 :=
  box19941_19_gram335_run0_eq

def box19941_19_gram335 : Tree 12 := .close 7 0xb362b652653263b993b8b683b253
private theorem box19941_19_gram335_checked : box19941_19_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram331_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram335_run (by decide +kernel)

def box19941_19_gram331 : Tree 12 := .split 2 0xb98484b0 3 11 (-52193077996957) box19941_19_gram332 box19941_19_gram335
private theorem box19941_19_gram331_checked : box19941_19_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram325_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram331_run box19941_19_gram331_left_eq box19941_19_gram331_right_eq box19941_19_gram332_checked box19941_19_gram335_checked

def box19941_19_gram325 : Tree 12 := .split 3 0x708181b0b051 4 11 (161577011761072) box19941_19_gram326 box19941_19_gram331
private theorem box19941_19_gram325_checked : box19941_19_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram324_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram325_run box19941_19_gram325_left_eq box19941_19_gram325_right_eq box19941_19_gram326_checked box19941_19_gram331_checked

private def box19941_19_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram324_right.bind (run row19941Orientation.signs 9 0x615265326381615265326381618381b3b351))).map Grid.toRows)
private def box19941_19_gram336_run0 : Option (Grid 12) := box19941_19_gram336_run0Rows.map Grid.ofRows
private theorem box19941_19_gram336_run0_eq : (box19941_19_gram324_right.bind (run row19941Orientation.signs 9 0x615265326381615265326381618381b3b351)) = box19941_19_gram336_run0 := by decide +kernel

private theorem box19941_19_gram336_run : box19941_19_gram324_right.bind (run row19941Orientation.signs 9 0x615265326381615265326381618381b3b351) = box19941_19_gram336_run0 :=
  box19941_19_gram336_run0_eq

private def box19941_19_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram336_run0 0 0 4 11 (161577011761072) false).map Grid.toRows)
private def box19941_19_gram336_left : Option (Grid 12) := box19941_19_gram336_leftRows.map Grid.ofRows
private theorem box19941_19_gram336_left_eq : splitChild? row19941Orientation.signs box19941_19_gram336_run0 0 0 4 11 (161577011761072) false = box19941_19_gram336_left := by decide +kernel

private def box19941_19_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram336_run0 0 0 4 11 (161577011761072) true).map Grid.toRows)
private def box19941_19_gram336_right : Option (Grid 12) := box19941_19_gram336_rightRows.map Grid.ofRows
private theorem box19941_19_gram336_right_eq : splitChild? row19941Orientation.signs box19941_19_gram336_run0 0 0 4 11 (161577011761072) true = box19941_19_gram336_right := by decide +kernel

private def box19941_19_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram336_left.bind (run row19941Orientation.signs 27 0xb863b65363b2b362b63265326381b6836183b65261526532638181b3b253615265326381b34161526532638143516152653254b16381))).map Grid.toRows)
private def box19941_19_gram337_run0 : Option (Grid 12) := box19941_19_gram337_run0Rows.map Grid.ofRows
private theorem box19941_19_gram337_run0_eq : (box19941_19_gram336_left.bind (run row19941Orientation.signs 27 0xb863b65363b2b362b63265326381b6836183b65261526532638181b3b253615265326381b34161526532638143516152653254b16381)) = box19941_19_gram337_run0 := by decide +kernel

private theorem box19941_19_gram337_run : box19941_19_gram336_left.bind (run row19941Orientation.signs 27 0xb863b65363b2b362b63265326381b6836183b65261526532638181b3b253615265326381b34161526532638143516152653254b16381) = box19941_19_gram337_run0 :=
  box19941_19_gram337_run0_eq

def box19941_19_gram337 : Tree 12 := .close 27 0xb863b65363b2b362b63265326381b6836183b65261526532638181b3b253615265326381b34161526532638143516152653254b16381
private theorem box19941_19_gram337_checked : box19941_19_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram336_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram337_run (by decide +kernel)

private def box19941_19_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram336_right.bind (run row19941Orientation.signs 1 0x41b8))).map Grid.toRows)
private def box19941_19_gram338_run0 : Option (Grid 12) := box19941_19_gram338_run0Rows.map Grid.ofRows
private theorem box19941_19_gram338_run0_eq : (box19941_19_gram336_right.bind (run row19941Orientation.signs 1 0x41b8)) = box19941_19_gram338_run0 := by decide +kernel

private theorem box19941_19_gram338_run : box19941_19_gram336_right.bind (run row19941Orientation.signs 1 0x41b8) = box19941_19_gram338_run0 :=
  box19941_19_gram338_run0_eq

def box19941_19_gram338 : Tree 12 := .close 1 0x41b8
private theorem box19941_19_gram338_checked : box19941_19_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram336_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram338_run (by decide +kernel)

def box19941_19_gram336 : Tree 12 := .split 9 0x615265326381615265326381618381b3b351 4 11 (161577011761072) box19941_19_gram337 box19941_19_gram338
private theorem box19941_19_gram336_checked : box19941_19_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram324_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram336_run box19941_19_gram336_left_eq box19941_19_gram336_right_eq box19941_19_gram337_checked box19941_19_gram338_checked

def box19941_19_gram324 : Tree 12 := .split 1 0xb083 1 11 (161577011761072) box19941_19_gram325 box19941_19_gram336
private theorem box19941_19_gram324_checked : box19941_19_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram316_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram324_run box19941_19_gram324_left_eq box19941_19_gram324_right_eq box19941_19_gram325_checked box19941_19_gram336_checked

def box19941_19_gram316 : Tree 12 := .split 0 0x0 3 11 (-80524835573146) box19941_19_gram317 box19941_19_gram324
theorem box19941_19_gram316_checked : box19941_19_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram278_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram316_run box19941_19_gram316_left_eq box19941_19_gram316_right_eq box19941_19_gram317_checked box19941_19_gram324_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
