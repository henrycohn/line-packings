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
private def box19941_30_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram322_left.bind (run row19941Orientation.signs 3 0xa25143baa1b4))).map Grid.toRows)
private def box19941_30_gram323_run0 : Option (Grid 12) := box19941_30_gram323_run0Rows.map Grid.ofRows
private theorem box19941_30_gram323_run0_eq : (box19941_30_gram322_left.bind (run row19941Orientation.signs 3 0xa25143baa1b4)) = box19941_30_gram323_run0 := by decide +kernel

private theorem box19941_30_gram323_run : box19941_30_gram322_left.bind (run row19941Orientation.signs 3 0xa25143baa1b4) = box19941_30_gram323_run0 :=
  box19941_30_gram323_run0_eq

private def box19941_30_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram323_run0 0 0 1 11 (80399494131143) false).map Grid.toRows)
private def box19941_30_gram323_left : Option (Grid 12) := box19941_30_gram323_leftRows.map Grid.ofRows
private theorem box19941_30_gram323_left_eq : splitChild? row19941Orientation.signs box19941_30_gram323_run0 0 0 1 11 (80399494131143) false = box19941_30_gram323_left := by decide +kernel

private def box19941_30_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram323_run0 0 0 1 11 (80399494131143) true).map Grid.toRows)
private def box19941_30_gram323_right : Option (Grid 12) := box19941_30_gram323_rightRows.map Grid.ofRows
private theorem box19941_30_gram323_right_eq : splitChild? row19941Orientation.signs box19941_30_gram323_run0 0 0 1 11 (80399494131143) true = box19941_30_gram323_right := by decide +kernel

private def box19941_30_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram323_left.bind (run row19941Orientation.signs 7 0x70b3605270b171baa1b4b051b731))).map Grid.toRows)
private def box19941_30_gram324_run0 : Option (Grid 12) := box19941_30_gram324_run0Rows.map Grid.ofRows
private theorem box19941_30_gram324_run0_eq : (box19941_30_gram323_left.bind (run row19941Orientation.signs 7 0x70b3605270b171baa1b4b051b731)) = box19941_30_gram324_run0 := by decide +kernel

private theorem box19941_30_gram324_run : box19941_30_gram323_left.bind (run row19941Orientation.signs 7 0x70b3605270b171baa1b4b051b731) = box19941_30_gram324_run0 :=
  box19941_30_gram324_run0_eq

private def box19941_30_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram324_run0 0 0 3 11 (-114081575582838) false).map Grid.toRows)
private def box19941_30_gram324_left : Option (Grid 12) := box19941_30_gram324_leftRows.map Grid.ofRows
private theorem box19941_30_gram324_left_eq : splitChild? row19941Orientation.signs box19941_30_gram324_run0 0 0 3 11 (-114081575582838) false = box19941_30_gram324_left := by decide +kernel

private def box19941_30_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram324_run0 0 0 3 11 (-114081575582838) true).map Grid.toRows)
private def box19941_30_gram324_right : Option (Grid 12) := box19941_30_gram324_rightRows.map Grid.ofRows
private theorem box19941_30_gram324_right_eq : splitChild? row19941Orientation.signs box19941_30_gram324_run0 0 0 3 11 (-114081575582838) true = box19941_30_gram324_right := by decide +kernel

private def box19941_30_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram324_left.bind (run row19941Orientation.signs 11 0x817380736052653250b140b187b381b3b073b7316320))).map Grid.toRows)
private def box19941_30_gram325_run0 : Option (Grid 12) := box19941_30_gram325_run0Rows.map Grid.ofRows
private theorem box19941_30_gram325_run0_eq : (box19941_30_gram324_left.bind (run row19941Orientation.signs 11 0x817380736052653250b140b187b381b3b073b7316320)) = box19941_30_gram325_run0 := by decide +kernel

private theorem box19941_30_gram325_run : box19941_30_gram324_left.bind (run row19941Orientation.signs 11 0x817380736052653250b140b187b381b3b073b7316320) = box19941_30_gram325_run0 :=
  box19941_30_gram325_run0_eq

private def box19941_30_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram325_run0 0 0 4 11 (57944773163347) false).map Grid.toRows)
private def box19941_30_gram325_left : Option (Grid 12) := box19941_30_gram325_leftRows.map Grid.ofRows
private theorem box19941_30_gram325_left_eq : splitChild? row19941Orientation.signs box19941_30_gram325_run0 0 0 4 11 (57944773163347) false = box19941_30_gram325_left := by decide +kernel

private def box19941_30_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram325_run0 0 0 4 11 (57944773163347) true).map Grid.toRows)
private def box19941_30_gram325_right : Option (Grid 12) := box19941_30_gram325_rightRows.map Grid.ofRows
private theorem box19941_30_gram325_right_eq : splitChild? row19941Orientation.signs box19941_30_gram325_run0 0 0 4 11 (57944773163347) true = box19941_30_gram325_right := by decide +kernel

private def box19941_30_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram325_left.bind (run row19941Orientation.signs 24 0x42b5b6a7a630632060b484b064b0b6a780a3b940a6309076a8b3a3b19781b671a051904171baa5b4a1b4918454b184b0))).map Grid.toRows)
private def box19941_30_gram326_run0 : Option (Grid 12) := box19941_30_gram326_run0Rows.map Grid.ofRows
private theorem box19941_30_gram326_run0_eq : (box19941_30_gram325_left.bind (run row19941Orientation.signs 24 0x42b5b6a7a630632060b484b064b0b6a780a3b940a6309076a8b3a3b19781b671a051904171baa5b4a1b4918454b184b0)) = box19941_30_gram326_run0 := by decide +kernel

private theorem box19941_30_gram326_run : box19941_30_gram325_left.bind (run row19941Orientation.signs 24 0x42b5b6a7a630632060b484b064b0b6a780a3b940a6309076a8b3a3b19781b671a051904171baa5b4a1b4918454b184b0) = box19941_30_gram326_run0 :=
  box19941_30_gram326_run0_eq

private def box19941_30_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram326_run0 0 0 1 11 (77592654010168) false).map Grid.toRows)
private def box19941_30_gram326_left : Option (Grid 12) := box19941_30_gram326_leftRows.map Grid.ofRows
private theorem box19941_30_gram326_left_eq : splitChild? row19941Orientation.signs box19941_30_gram326_run0 0 0 1 11 (77592654010168) false = box19941_30_gram326_left := by decide +kernel

private def box19941_30_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram326_run0 0 0 1 11 (77592654010168) true).map Grid.toRows)
private def box19941_30_gram326_right : Option (Grid 12) := box19941_30_gram326_rightRows.map Grid.ofRows
private theorem box19941_30_gram326_right_eq : splitChild? row19941Orientation.signs box19941_30_gram326_run0 0 0 1 11 (77592654010168) true = box19941_30_gram326_right := by decide +kernel

private def box19941_30_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram326_left.bind (run row19941Orientation.signs 15 0x65406520642042b5b26560b442536052653254b143b150b140b1b051b031))).map Grid.toRows)
private def box19941_30_gram327_run0 : Option (Grid 12) := box19941_30_gram327_run0Rows.map Grid.ofRows
private theorem box19941_30_gram327_run0_eq : (box19941_30_gram326_left.bind (run row19941Orientation.signs 15 0x65406520642042b5b26560b442536052653254b143b150b140b1b051b031)) = box19941_30_gram327_run0 := by decide +kernel

private theorem box19941_30_gram327_run : box19941_30_gram326_left.bind (run row19941Orientation.signs 15 0x65406520642042b5b26560b442536052653254b143b150b140b1b051b031) = box19941_30_gram327_run0 :=
  box19941_30_gram327_run0_eq

def box19941_30_gram327 : Tree 12 := .close 15 0x65406520642042b5b26560b442536052653254b143b150b140b1b051b031
private theorem box19941_30_gram327_checked : box19941_30_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram326_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram327_run (by decide +kernel)

private def box19941_30_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram326_right.bind (run row19941Orientation.signs 32 0x809480a390626052653263b150b140b184b092a06180a94060b486949084a8b3b0a380a3a2539062a3b192b1b251a051534184b064b0b98043ba9076b265a5b4a1b460b491849084a8b381b3b0a380a36052653254b1a3b150b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_30_gram328_run0 : Option (Grid 12) := box19941_30_gram328_run0Rows.map Grid.ofRows
private theorem box19941_30_gram328_run0_eq : (box19941_30_gram326_right.bind (run row19941Orientation.signs 32 0x809480a390626052653263b150b140b184b092a06180a94060b486949084a8b3b0a380a3a2539062a3b192b1b251a051534184b064b0b98043ba9076b265a5b4a1b460b491849084a8b381b3b0a380a36052653254b1a3b150b140b1b671b051b7316120)) = box19941_30_gram328_run0 := by decide +kernel

private def box19941_30_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram328_run0.bind (run row19941Orientation.signs 18 0x809480a390626052653263b150b140b184b092a06180a94060b486949084a8b3b0a380a3))).map Grid.toRows)
private def box19941_30_gram328_run32 : Option (Grid 12) := box19941_30_gram328_run32Rows.map Grid.ofRows
private theorem box19941_30_gram328_run32_eq : (box19941_30_gram328_run0.bind (run row19941Orientation.signs 18 0x809480a390626052653263b150b140b184b092a06180a94060b486949084a8b3b0a380a3)) = box19941_30_gram328_run32 := by decide +kernel

private theorem box19941_30_gram328_run : box19941_30_gram326_right.bind (run row19941Orientation.signs 50 0x809480a390626052653263b150b140b184b092a06180a94060b486949084a8b3b0a380a3a2539062a3b192b1b251a051534184b064b0b98043ba9076b265a5b4a1b460b491849084a8b381b3b0a380a36052653254b1a3b150b140b1b671b051b7316120) = box19941_30_gram328_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x809480a390626052653263b150b140b184b092a06180a94060b486949084a8b3b0a380a3a2539062a3b192b1b251a051534184b064b0b98043ba9076b265a5b4a1b460b491849084a8b381b3b0a380a36052653254b1a3b150b140b1b671b051b7316120 box19941_30_gram328_run0_eq (box19941_30_gram328_run32_eq)

def box19941_30_gram328 : Tree 12 := .close 50 0x809480a390626052653263b150b140b184b092a06180a94060b486949084a8b3b0a380a3a2539062a3b192b1b251a051534184b064b0b98043ba9076b265a5b4a1b460b491849084a8b381b3b0a380a36052653254b1a3b150b140b1b671b051b7316120
private theorem box19941_30_gram328_checked : box19941_30_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram326_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram328_run (by decide +kernel)

def box19941_30_gram326 : Tree 12 := .split 24 0x42b5b6a7a630632060b484b064b0b6a780a3b940a6309076a8b3a3b19781b671a051904171baa5b4a1b4918454b184b0 1 11 (77592654010168) box19941_30_gram327 box19941_30_gram328
private theorem box19941_30_gram326_checked : box19941_30_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram325_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram326_run box19941_30_gram326_left_eq box19941_30_gram326_right_eq box19941_30_gram327_checked box19941_30_gram328_checked

private def box19941_30_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram325_right.bind (run row19941Orientation.signs 32 0x8694215364b16180b6a761b4869464b1a63061b460b4b6a7a63064b19781b67184b0918481738073a3b1a05153419041703184b0b940612043ba71ba9076a5b4a1b4918454b140b184b06320))).map Grid.toRows)
private def box19941_30_gram329_run0 : Option (Grid 12) := box19941_30_gram329_run0Rows.map Grid.ofRows
private theorem box19941_30_gram329_run0_eq : (box19941_30_gram325_right.bind (run row19941Orientation.signs 32 0x8694215364b16180b6a761b4869464b1a63061b460b4b6a7a63064b19781b67184b0918481738073a3b1a05153419041703184b0b940612043ba71ba9076a5b4a1b4918454b140b184b06320)) = box19941_30_gram329_run0 := by decide +kernel

private def box19941_30_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram329_run0.bind (run row19941Orientation.signs 6 0x8694215364b16180b6a761b4))).map Grid.toRows)
private def box19941_30_gram329_run32 : Option (Grid 12) := box19941_30_gram329_run32Rows.map Grid.ofRows
private theorem box19941_30_gram329_run32_eq : (box19941_30_gram329_run0.bind (run row19941Orientation.signs 6 0x8694215364b16180b6a761b4)) = box19941_30_gram329_run32 := by decide +kernel

private theorem box19941_30_gram329_run : box19941_30_gram325_right.bind (run row19941Orientation.signs 38 0x8694215364b16180b6a761b4869464b1a63061b460b4b6a7a63064b19781b67184b0918481738073a3b1a05153419041703184b0b940612043ba71ba9076a5b4a1b4918454b140b184b06320) = box19941_30_gram329_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x8694215364b16180b6a761b4869464b1a63061b460b4b6a7a63064b19781b67184b0918481738073a3b1a05153419041703184b0b940612043ba71ba9076a5b4a1b4918454b140b184b06320 box19941_30_gram329_run0_eq (box19941_30_gram329_run32_eq)

private def box19941_30_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram329_run32 0 0 1 11 (77592654010168) false).map Grid.toRows)
private def box19941_30_gram329_left : Option (Grid 12) := box19941_30_gram329_leftRows.map Grid.ofRows
private theorem box19941_30_gram329_left_eq : splitChild? row19941Orientation.signs box19941_30_gram329_run32 0 0 1 11 (77592654010168) false = box19941_30_gram329_left := by decide +kernel

private def box19941_30_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram329_run32 0 0 1 11 (77592654010168) true).map Grid.toRows)
private def box19941_30_gram329_right : Option (Grid 12) := box19941_30_gram329_rightRows.map Grid.ofRows
private theorem box19941_30_gram329_right_eq : splitChild? row19941Orientation.signs box19941_30_gram329_run32 0 0 1 11 (77592654010168) true = box19941_30_gram329_right := by decide +kernel

private def box19941_30_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram329_left.bind (run row19941Orientation.signs 9 0x6540652060b46052653254b150b140b1b031))).map Grid.toRows)
private def box19941_30_gram330_run0 : Option (Grid 12) := box19941_30_gram330_run0Rows.map Grid.ofRows
private theorem box19941_30_gram330_run0_eq : (box19941_30_gram329_left.bind (run row19941Orientation.signs 9 0x6540652060b46052653254b150b140b1b031)) = box19941_30_gram330_run0 := by decide +kernel

private theorem box19941_30_gram330_run : box19941_30_gram329_left.bind (run row19941Orientation.signs 9 0x6540652060b46052653254b150b140b1b031) = box19941_30_gram330_run0 :=
  box19941_30_gram330_run0_eq

def box19941_30_gram330 : Tree 12 := .close 9 0x6540652060b46052653254b150b140b1b031
private theorem box19941_30_gram330_checked : box19941_30_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram329_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram330_run (by decide +kernel)

private def box19941_30_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram329_right.bind (run row19941Orientation.signs 32 0x4098809490626052653284b092a06370a94060b490848073a2539062a5b1a3b192b1b671b251a0515341703184b0b98061802130321071ba9076b265a5b4a1b460b486949184908487b381b321536052653264b154b150b140b1b671b051b7316180637021303210))).map Grid.toRows)
private def box19941_30_gram331_run0 : Option (Grid 12) := box19941_30_gram331_run0Rows.map Grid.ofRows
private theorem box19941_30_gram331_run0_eq : (box19941_30_gram329_right.bind (run row19941Orientation.signs 32 0x4098809490626052653284b092a06370a94060b490848073a2539062a5b1a3b192b1b671b251a0515341703184b0b98061802130321071ba9076b265a5b4a1b460b486949184908487b381b321536052653264b154b150b140b1b671b051b7316180637021303210)) = box19941_30_gram331_run0 := by decide +kernel

private def box19941_30_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram331_run0.bind (run row19941Orientation.signs 20 0x4098809490626052653284b092a06370a94060b490848073a2539062a5b1a3b192b1b671b251a051))).map Grid.toRows)
private def box19941_30_gram331_run32 : Option (Grid 12) := box19941_30_gram331_run32Rows.map Grid.ofRows
private theorem box19941_30_gram331_run32_eq : (box19941_30_gram331_run0.bind (run row19941Orientation.signs 20 0x4098809490626052653284b092a06370a94060b490848073a2539062a5b1a3b192b1b671b251a051)) = box19941_30_gram331_run32 := by decide +kernel

private theorem box19941_30_gram331_run : box19941_30_gram329_right.bind (run row19941Orientation.signs 52 0x4098809490626052653284b092a06370a94060b490848073a2539062a5b1a3b192b1b671b251a0515341703184b0b98061802130321071ba9076b265a5b4a1b460b486949184908487b381b321536052653264b154b150b140b1b671b051b7316180637021303210) = box19941_30_gram331_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x4098809490626052653284b092a06370a94060b490848073a2539062a5b1a3b192b1b671b251a0515341703184b0b98061802130321071ba9076b265a5b4a1b460b486949184908487b381b321536052653264b154b150b140b1b671b051b7316180637021303210 box19941_30_gram331_run0_eq (box19941_30_gram331_run32_eq)

def box19941_30_gram331 : Tree 12 := .close 52 0x4098809490626052653284b092a06370a94060b490848073a2539062a5b1a3b192b1b671b251a0515341703184b0b98061802130321071ba9076b265a5b4a1b460b486949184908487b381b321536052653264b154b150b140b1b671b051b7316180637021303210
private theorem box19941_30_gram331_checked : box19941_30_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram329_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram331_run (by decide +kernel)

def box19941_30_gram329 : Tree 12 := .split 38 0x8694215364b16180b6a761b4869464b1a63061b460b4b6a7a63064b19781b67184b0918481738073a3b1a05153419041703184b0b940612043ba71ba9076a5b4a1b4918454b140b184b06320 1 11 (77592654010168) box19941_30_gram330 box19941_30_gram331
private theorem box19941_30_gram329_checked : box19941_30_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram325_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram329_run box19941_30_gram329_left_eq box19941_30_gram329_right_eq box19941_30_gram330_checked box19941_30_gram331_checked

def box19941_30_gram325 : Tree 12 := .split 11 0x817380736052653250b140b187b381b3b073b7316320 4 11 (57944773163347) box19941_30_gram326 box19941_30_gram329
private theorem box19941_30_gram325_checked : box19941_30_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram324_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram325_run box19941_30_gram325_left_eq box19941_30_gram325_right_eq box19941_30_gram326_checked box19941_30_gram329_checked

private def box19941_30_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram324_right.bind (run row19941Orientation.signs 9 0xb1535362653253b13250531050b1b0316320))).map Grid.toRows)
private def box19941_30_gram332_run0 : Option (Grid 12) := box19941_30_gram332_run0Rows.map Grid.ofRows
private theorem box19941_30_gram332_run0_eq : (box19941_30_gram324_right.bind (run row19941Orientation.signs 9 0xb1535362653253b13250531050b1b0316320)) = box19941_30_gram332_run0 := by decide +kernel

private theorem box19941_30_gram332_run : box19941_30_gram324_right.bind (run row19941Orientation.signs 9 0xb1535362653253b13250531050b1b0316320) = box19941_30_gram332_run0 :=
  box19941_30_gram332_run0_eq

def box19941_30_gram332 : Tree 12 := .close 9 0xb1535362653253b13250531050b1b0316320
private theorem box19941_30_gram332_checked : box19941_30_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram324_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram332_run (by decide +kernel)

def box19941_30_gram324 : Tree 12 := .split 7 0x70b3605270b171baa1b4b051b731 3 11 (-114081575582838) box19941_30_gram325 box19941_30_gram332
private theorem box19941_30_gram324_checked : box19941_30_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram323_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram324_run box19941_30_gram324_left_eq box19941_30_gram324_right_eq box19941_30_gram325_checked box19941_30_gram332_checked

private def box19941_30_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram323_right.bind (run row19941Orientation.signs 32 0xb6a761b460b42153b671a05184b0a630213063206120321060b480736052653264b150b1b671a051a34140316320612070b38173b073215370814351534171baa5b4a1b487b381b3b652605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_30_gram333_run0 : Option (Grid 12) := box19941_30_gram333_run0Rows.map Grid.ofRows
private theorem box19941_30_gram333_run0_eq : (box19941_30_gram323_right.bind (run row19941Orientation.signs 32 0xb6a761b460b42153b671a05184b0a630213063206120321060b480736052653264b150b1b671a051a34140316320612070b38173b073215370814351534171baa5b4a1b487b381b3b652605254b150b1b251b051b731)) = box19941_30_gram333_run0 := by decide +kernel

private def box19941_30_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram333_run0.bind (run row19941Orientation.signs 11 0xb6a761b460b42153b671a05184b0a630213063206120))).map Grid.toRows)
private def box19941_30_gram333_run32 : Option (Grid 12) := box19941_30_gram333_run32Rows.map Grid.ofRows
private theorem box19941_30_gram333_run32_eq : (box19941_30_gram333_run0.bind (run row19941Orientation.signs 11 0xb6a761b460b42153b671a05184b0a630213063206120)) = box19941_30_gram333_run32 := by decide +kernel

private theorem box19941_30_gram333_run : box19941_30_gram323_right.bind (run row19941Orientation.signs 43 0xb6a761b460b42153b671a05184b0a630213063206120321060b480736052653264b150b1b671a051a34140316320612070b38173b073215370814351534171baa5b4a1b487b381b3b652605254b150b1b251b051b731) = box19941_30_gram333_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xb6a761b460b42153b671a05184b0a630213063206120321060b480736052653264b150b1b671a051a34140316320612070b38173b073215370814351534171baa5b4a1b487b381b3b652605254b150b1b251b051b731 box19941_30_gram333_run0_eq (box19941_30_gram333_run32_eq)

private def box19941_30_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram333_run32 0 0 3 11 (-114081575582838) false).map Grid.toRows)
private def box19941_30_gram333_left : Option (Grid 12) := box19941_30_gram333_leftRows.map Grid.ofRows
private theorem box19941_30_gram333_left_eq : splitChild? row19941Orientation.signs box19941_30_gram333_run32 0 0 3 11 (-114081575582838) false = box19941_30_gram333_left := by decide +kernel

private def box19941_30_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram333_run32 0 0 3 11 (-114081575582838) true).map Grid.toRows)
private def box19941_30_gram333_right : Option (Grid 12) := box19941_30_gram333_rightRows.map Grid.ofRows
private theorem box19941_30_gram333_right_eq : splitChild? row19941Orientation.signs box19941_30_gram333_run32 0 0 3 11 (-114081575582838) true = box19941_30_gram333_right := by decide +kernel

private def box19941_30_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram333_left.bind (run row19941Orientation.signs 32 0xb0848490906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b9806180b94021303210b6a79076b26560b491848173807321536052653263b150b19781b67153419041403184b0a63021306120321043ba71bab6a786a760b49184a8b387b381b370b3b073215364b1a3b143b1b671b731b031a6302130632061203210))).map Grid.toRows)
private def box19941_30_gram334_run0 : Option (Grid 12) := box19941_30_gram334_run0Rows.map Grid.ofRows
private theorem box19941_30_gram334_run0_eq : (box19941_30_gram333_left.bind (run row19941Orientation.signs 32 0xb0848490906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b9806180b94021303210b6a79076b26560b491848173807321536052653263b150b19781b67153419041403184b0a63021306120321043ba71bab6a786a760b49184a8b387b381b370b3b073215364b1a3b143b1b671b731b031a6302130632061203210)) = box19941_30_gram334_run0 := by decide +kernel

private def box19941_30_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram334_run0.bind (run row19941Orientation.signs 32 0xb0848490906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b9806180b94021303210b6a79076b26560b491848173807321536052653263b150b19781))).map Grid.toRows)
private def box19941_30_gram334_run32 : Option (Grid 12) := box19941_30_gram334_run32Rows.map Grid.ofRows
private theorem box19941_30_gram334_run32_eq : (box19941_30_gram334_run0.bind (run row19941Orientation.signs 32 0xb0848490906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b9806180b94021303210b6a79076b26560b491848173807321536052653263b150b19781)) = box19941_30_gram334_run32 := by decide +kernel

private def box19941_30_gram334_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram334_run32.bind (run row19941Orientation.signs 8 0xb0848490906292b1b251b980b9402130))).map Grid.toRows)
private def box19941_30_gram334_run64 : Option (Grid 12) := box19941_30_gram334_run64Rows.map Grid.ofRows
private theorem box19941_30_gram334_run64_eq : (box19941_30_gram334_run32.bind (run row19941Orientation.signs 8 0xb0848490906292b1b251b980b9402130)) = box19941_30_gram334_run64 := by decide +kernel

private theorem box19941_30_gram334_run : box19941_30_gram333_left.bind (run row19941Orientation.signs 72 0xb0848490906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b9806180b94021303210b6a79076b26560b491848173807321536052653263b150b19781b67153419041403184b0a63021306120321043ba71bab6a786a760b49184a8b387b381b370b3b073215364b1a3b143b1b671b731b031a6302130632061203210) = box19941_30_gram334_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0xb0848490906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b9806180b94021303210b6a79076b26560b491848173807321536052653263b150b19781b67153419041403184b0a63021306120321043ba71bab6a786a760b49184a8b387b381b370b3b073215364b1a3b143b1b671b731b031a6302130632061203210 box19941_30_gram334_run0_eq (run_from_eq row19941Orientation.signs 32 8 0xb0848490906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b9806180b94021303210b6a79076b26560b491848173807321536052653263b150b19781 box19941_30_gram334_run32_eq (box19941_30_gram334_run64_eq))

def box19941_30_gram334 : Tree 12 := .close 72 0xb0848490906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b9806180b94021303210b6a79076b26560b491848173807321536052653263b150b19781b67153419041403184b0a63021306120321043ba71bab6a786a760b49184a8b387b381b370b3b073215364b1a3b143b1b671b731b031a6302130632061203210
private theorem box19941_30_gram334_checked : box19941_30_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram333_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram334_run (by decide +kernel)

private def box19941_30_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram333_right.bind (run row19941Orientation.signs 4 0x807387b381b370b3))).map Grid.toRows)
private def box19941_30_gram335_run0 : Option (Grid 12) := box19941_30_gram335_run0Rows.map Grid.ofRows
private theorem box19941_30_gram335_run0_eq : (box19941_30_gram333_right.bind (run row19941Orientation.signs 4 0x807387b381b370b3)) = box19941_30_gram335_run0 := by decide +kernel

private theorem box19941_30_gram335_run : box19941_30_gram333_right.bind (run row19941Orientation.signs 4 0x807387b381b370b3) = box19941_30_gram335_run0 :=
  box19941_30_gram335_run0_eq

private def box19941_30_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram335_run0 0 0 4 11 (57944773163347) false).map Grid.toRows)
private def box19941_30_gram335_left : Option (Grid 12) := box19941_30_gram335_leftRows.map Grid.ofRows
private theorem box19941_30_gram335_left_eq : splitChild? row19941Orientation.signs box19941_30_gram335_run0 0 0 4 11 (57944773163347) false = box19941_30_gram335_left := by decide +kernel

private def box19941_30_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram335_run0 0 0 4 11 (57944773163347) true).map Grid.toRows)
private def box19941_30_gram335_right : Option (Grid 12) := box19941_30_gram335_rightRows.map Grid.ofRows
private theorem box19941_30_gram335_right_eq : splitChild? row19941Orientation.signs box19941_30_gram335_run0 0 0 4 11 (57944773163347) true = box19941_30_gram335_right := by decide +kernel

private def box19941_30_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram335_left.bind (run row19941Orientation.signs 32 0x906490626052653264b0b6a063a092a0a940b640b630a63063203210b6a79076a0b460b49084a25321536052653250b140b15341b031a630213063203210a3b460b484b32153b04343b19781b671435153419041403164b0612043ba918454b184b0))).map Grid.toRows)
private def box19941_30_gram336_run0 : Option (Grid 12) := box19941_30_gram336_run0Rows.map Grid.ofRows
private theorem box19941_30_gram336_run0_eq : (box19941_30_gram335_left.bind (run row19941Orientation.signs 32 0x906490626052653264b0b6a063a092a0a940b640b630a63063203210b6a79076a0b460b49084a25321536052653250b140b15341b031a630213063203210a3b460b484b32153b04343b19781b671435153419041403164b0612043ba918454b184b0)) = box19941_30_gram336_run0 := by decide +kernel

private def box19941_30_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram336_run0.bind (run row19941Orientation.signs 17 0x906490626052653264b0b6a063a092a0a940b640b630a63063203210b6a79076a0b4))).map Grid.toRows)
private def box19941_30_gram336_run32 : Option (Grid 12) := box19941_30_gram336_run32Rows.map Grid.ofRows
private theorem box19941_30_gram336_run32_eq : (box19941_30_gram336_run0.bind (run row19941Orientation.signs 17 0x906490626052653264b0b6a063a092a0a940b640b630a63063203210b6a79076a0b4)) = box19941_30_gram336_run32 := by decide +kernel

private theorem box19941_30_gram336_run : box19941_30_gram335_left.bind (run row19941Orientation.signs 49 0x906490626052653264b0b6a063a092a0a940b640b630a63063203210b6a79076a0b460b49084a25321536052653250b140b15341b031a630213063203210a3b460b484b32153b04343b19781b671435153419041403164b0612043ba918454b184b0) = box19941_30_gram336_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x906490626052653264b0b6a063a092a0a940b640b630a63063203210b6a79076a0b460b49084a25321536052653250b140b15341b031a630213063203210a3b460b484b32153b04343b19781b671435153419041403164b0612043ba918454b184b0 box19941_30_gram336_run0_eq (box19941_30_gram336_run32_eq)

def box19941_30_gram336 : Tree 12 := .close 49 0x906490626052653264b0b6a063a092a0a940b640b630a63063203210b6a79076a0b460b49084a25321536052653250b140b15341b031a630213063203210a3b460b484b32153b04343b19781b671435153419041403164b0612043ba918454b184b0
private theorem box19941_30_gram336_checked : box19941_30_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram335_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram336_run (by decide +kernel)

private def box19941_30_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram335_right.bind (run row19941Orientation.signs 32 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1a63021303210637561b460b4b0a3215360526532a05121303210b6a763752153653250b1a63021303210637560b4b0a3215360526532a05121303210b6a763752153653250b153419041a6302130321043ba637560b49184b0a3817321536532b671a051a3415341403184b0213063206120321075ba43ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_30_gram337_run0 : Option (Grid 12) := box19941_30_gram337_run0Rows.map Grid.ofRows
private theorem box19941_30_gram337_run0_eq : (box19941_30_gram335_right.bind (run row19941Orientation.signs 32 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1a63021303210637561b460b4b0a3215360526532a05121303210b6a763752153653250b1a63021303210637560b4b0a3215360526532a05121303210b6a763752153653250b153419041a6302130321043ba637560b49184b0a3817321536532b671a051a3415341403184b0213063206120321075ba43ba71baa5b4a1b454b1)) = box19941_30_gram337_run0 := by decide +kernel

private def box19941_30_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram337_run0.bind (run row19941Orientation.signs 32 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1a63021303210637561b460b4b0a3215360526532a05121303210b6a763752153653250b1a63021303210637560b4b0a3215360526532a05121303210b6a76375))).map Grid.toRows)
private def box19941_30_gram337_run32 : Option (Grid 12) := box19941_30_gram337_run32Rows.map Grid.ofRows
private theorem box19941_30_gram337_run32_eq : (box19941_30_gram337_run0.bind (run row19941Orientation.signs 32 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1a63021303210637561b460b4b0a3215360526532a05121303210b6a763752153653250b1a63021303210637560b4b0a3215360526532a05121303210b6a76375)) = box19941_30_gram337_run32 := by decide +kernel

private def box19941_30_gram337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram337_run32.bind (run row19941Orientation.signs 32 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1))).map Grid.toRows)
private def box19941_30_gram337_run64 : Option (Grid 12) := box19941_30_gram337_run64Rows.map Grid.ofRows
private theorem box19941_30_gram337_run64_eq : (box19941_30_gram337_run32.bind (run row19941Orientation.signs 32 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1)) = box19941_30_gram337_run64 := by decide +kernel

private theorem box19941_30_gram337_run : box19941_30_gram335_right.bind (run row19941Orientation.signs 96 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1a63021303210637561b460b4b0a3215360526532a05121303210b6a763752153653250b1a63021303210637560b4b0a3215360526532a05121303210b6a763752153653250b153419041a6302130321043ba637560b49184b0a3817321536532b671a051a3415341403184b0213063206120321075ba43ba71baa5b4a1b454b1) = box19941_30_gram337_run64 :=
  run_from_eq row19941Orientation.signs 32 64 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1a63021303210637561b460b4b0a3215360526532a05121303210b6a763752153653250b1a63021303210637560b4b0a3215360526532a05121303210b6a763752153653250b153419041a6302130321043ba637560b49184b0a3817321536532b671a051a3415341403184b0213063206120321075ba43ba71baa5b4a1b454b1 box19941_30_gram337_run0_eq (run_from_eq row19941Orientation.signs 32 32 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1a63021303210637561b460b4b0a3215360526532a05121303210b6a763752153653250b1a63021303210637560b4b0a3215360526532a05121303210b6a76375 box19941_30_gram337_run32_eq (box19941_30_gram337_run64_eq))

private def box19941_30_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram337_run64 0 0 1 11 (83206334252117) false).map Grid.toRows)
private def box19941_30_gram337_left : Option (Grid 12) := box19941_30_gram337_leftRows.map Grid.ofRows
private theorem box19941_30_gram337_left_eq : splitChild? row19941Orientation.signs box19941_30_gram337_run64 0 0 1 11 (83206334252117) false = box19941_30_gram337_left := by decide +kernel

private def box19941_30_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram337_run64 0 0 1 11 (83206334252117) true).map Grid.toRows)
private def box19941_30_gram337_right : Option (Grid 12) := box19941_30_gram337_rightRows.map Grid.ofRows
private theorem box19941_30_gram337_right_eq : splitChild? row19941Orientation.signs box19941_30_gram337_run64 0 0 1 11 (83206334252117) true = box19941_30_gram337_right := by decide +kernel

private def box19941_30_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram337_left.bind (run row19941Orientation.signs 7 0x65406520605260b150b140b1b031))).map Grid.toRows)
private def box19941_30_gram338_run0 : Option (Grid 12) := box19941_30_gram338_run0Rows.map Grid.ofRows
private theorem box19941_30_gram338_run0_eq : (box19941_30_gram337_left.bind (run row19941Orientation.signs 7 0x65406520605260b150b140b1b031)) = box19941_30_gram338_run0 := by decide +kernel

private theorem box19941_30_gram338_run : box19941_30_gram337_left.bind (run row19941Orientation.signs 7 0x65406520605260b150b140b1b031) = box19941_30_gram338_run0 :=
  box19941_30_gram338_run0_eq

def box19941_30_gram338 : Tree 12 := .close 7 0x65406520605260b150b140b1b031
private theorem box19941_30_gram338_checked : box19941_30_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram337_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram338_run (by decide +kernel)

private def box19941_30_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram337_right.bind (run row19941Orientation.signs 32 0x809480b3b063b053536290625062605250b140b1b6a184b063b092a0a9406130321021b5b26561b460b49084a964b654b6a38073a263b063a0636052a632653284b064b063b0b6309076637560b4b65487b3b0a3a25360526532a5b164b154b1a3b150b140b19781b051b73161203210))).map Grid.toRows)
private def box19941_30_gram339_run0 : Option (Grid 12) := box19941_30_gram339_run0Rows.map Grid.ofRows
private theorem box19941_30_gram339_run0_eq : (box19941_30_gram337_right.bind (run row19941Orientation.signs 32 0x809480b3b063b053536290625062605250b140b1b6a184b063b092a0a9406130321021b5b26561b460b49084a964b654b6a38073a263b063a0636052a632653284b064b063b0b6309076637560b4b65487b3b0a3a25360526532a5b164b154b1a3b150b140b19781b051b73161203210)) = box19941_30_gram339_run0 := by decide +kernel

private def box19941_30_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram339_run0.bind (run row19941Orientation.signs 24 0x809480b3b063b053536290625062605250b140b1b6a184b063b092a0a9406130321021b5b26561b460b49084a964b654))).map Grid.toRows)
private def box19941_30_gram339_run32 : Option (Grid 12) := box19941_30_gram339_run32Rows.map Grid.ofRows
private theorem box19941_30_gram339_run32_eq : (box19941_30_gram339_run0.bind (run row19941Orientation.signs 24 0x809480b3b063b053536290625062605250b140b1b6a184b063b092a0a9406130321021b5b26561b460b49084a964b654)) = box19941_30_gram339_run32 := by decide +kernel

private theorem box19941_30_gram339_run : box19941_30_gram337_right.bind (run row19941Orientation.signs 56 0x809480b3b063b053536290625062605250b140b1b6a184b063b092a0a9406130321021b5b26561b460b49084a964b654b6a38073a263b063a0636052a632653284b064b063b0b6309076637560b4b65487b3b0a3a25360526532a5b164b154b1a3b150b140b19781b051b73161203210) = box19941_30_gram339_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x809480b3b063b053536290625062605250b140b1b6a184b063b092a0a9406130321021b5b26561b460b49084a964b654b6a38073a263b063a0636052a632653284b064b063b0b6309076637560b4b65487b3b0a3a25360526532a5b164b154b1a3b150b140b19781b051b73161203210 box19941_30_gram339_run0_eq (box19941_30_gram339_run32_eq)

def box19941_30_gram339 : Tree 12 := .close 56 0x809480b3b063b053536290625062605250b140b1b6a184b063b092a0a9406130321021b5b26561b460b49084a964b654b6a38073a263b063a0636052a632653284b064b063b0b6309076637560b4b65487b3b0a3a25360526532a5b164b154b1a3b150b140b19781b051b73161203210
private theorem box19941_30_gram339_checked : box19941_30_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram337_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram339_run (by decide +kernel)

def box19941_30_gram337 : Tree 12 := .split 96 0x637561b460b4b0a321536052653264b1a0512130612032106375653250b1637561b460b4b0a32153653264b1a051213061203210b6a7637521536052653250b1a63021303210637561b460b4b0a3215360526532a05121303210b6a763752153653250b1a63021303210637560b4b0a3215360526532a05121303210b6a763752153653250b153419041a6302130321043ba637560b49184b0a3817321536532b671a051a3415341403184b0213063206120321075ba43ba71baa5b4a1b454b1 1 11 (83206334252117) box19941_30_gram338 box19941_30_gram339
private theorem box19941_30_gram337_checked : box19941_30_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram335_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram337_run box19941_30_gram337_left_eq box19941_30_gram337_right_eq box19941_30_gram338_checked box19941_30_gram339_checked

def box19941_30_gram335 : Tree 12 := .split 4 0x807387b381b370b3 4 11 (57944773163347) box19941_30_gram336 box19941_30_gram337
private theorem box19941_30_gram335_checked : box19941_30_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram333_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram335_run box19941_30_gram335_left_eq box19941_30_gram335_right_eq box19941_30_gram336_checked box19941_30_gram337_checked

def box19941_30_gram333 : Tree 12 := .split 43 0xb6a761b460b42153b671a05184b0a630213063206120321060b480736052653264b150b1b671a051a34140316320612070b38173b073215370814351534171baa5b4a1b487b381b3b652605254b150b1b251b051b731 3 11 (-114081575582838) box19941_30_gram334 box19941_30_gram335
private theorem box19941_30_gram333_checked : box19941_30_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram323_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram333_run box19941_30_gram333_left_eq box19941_30_gram333_right_eq box19941_30_gram334_checked box19941_30_gram335_checked

def box19941_30_gram323 : Tree 12 := .split 3 0xa25143baa1b4 1 11 (80399494131143) box19941_30_gram324 box19941_30_gram333
theorem box19941_30_gram323_checked : box19941_30_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram322_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram323_run box19941_30_gram323_left_eq box19941_30_gram323_right_eq box19941_30_gram324_checked box19941_30_gram333_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
