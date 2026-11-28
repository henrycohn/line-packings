module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_13_gram149_run : box18909_13_gram55_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram55_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram55_right

private def box18909_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram55_right 0 0 5 9 (35555791553340) false).map Grid.toRows)
private def box18909_13_gram149_left : Option (Grid 12) := box18909_13_gram149_leftRows.map Grid.ofRows
private theorem box18909_13_gram149_left_eq : splitChild? row18909Orientation.signs box18909_13_gram55_right 0 0 5 9 (35555791553340) false = box18909_13_gram149_left := by decide +kernel

private def box18909_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram55_right 0 0 5 9 (35555791553340) true).map Grid.toRows)
private def box18909_13_gram149_right : Option (Grid 12) := box18909_13_gram149_rightRows.map Grid.ofRows
private theorem box18909_13_gram149_right_eq : splitChild? row18909Orientation.signs box18909_13_gram55_right 0 0 5 9 (35555791553340) true = box18909_13_gram149_right := by decide +kernel

private def box18909_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram149_left.bind (run row18909Orientation.signs 4 0x9051925391539351))).map Grid.toRows)
private def box18909_13_gram150_run0 : Option (Grid 12) := box18909_13_gram150_run0Rows.map Grid.ofRows
private theorem box18909_13_gram150_run0_eq : (box18909_13_gram149_left.bind (run row18909Orientation.signs 4 0x9051925391539351)) = box18909_13_gram150_run0 := by decide +kernel

private theorem box18909_13_gram150_run : box18909_13_gram149_left.bind (run row18909Orientation.signs 4 0x9051925391539351) = box18909_13_gram150_run0 :=
  box18909_13_gram150_run0_eq

private def box18909_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram150_run0 0 0 1 9 (102833526760048) false).map Grid.toRows)
private def box18909_13_gram150_left : Option (Grid 12) := box18909_13_gram150_leftRows.map Grid.ofRows
private theorem box18909_13_gram150_left_eq : splitChild? row18909Orientation.signs box18909_13_gram150_run0 0 0 1 9 (102833526760048) false = box18909_13_gram150_left := by decide +kernel

private def box18909_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram150_run0 0 0 1 9 (102833526760048) true).map Grid.toRows)
private def box18909_13_gram150_right : Option (Grid 12) := box18909_13_gram150_rightRows.map Grid.ofRows
private theorem box18909_13_gram150_right_eq : splitChild? row18909Orientation.signs box18909_13_gram150_run0 0 0 1 9 (102833526760048) true = box18909_13_gram150_right := by decide +kernel

private def box18909_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram150_left.bind (run row18909Orientation.signs 24 0x106361536352615260526532659163916194659364936193639243515031639032109253215360925491539143919031))).map Grid.toRows)
private def box18909_13_gram151_run0 : Option (Grid 12) := box18909_13_gram151_run0Rows.map Grid.ofRows
private theorem box18909_13_gram151_run0_eq : (box18909_13_gram150_left.bind (run row18909Orientation.signs 24 0x106361536352615260526532659163916194659364936193639243515031639032109253215360925491539143919031)) = box18909_13_gram151_run0 := by decide +kernel

private theorem box18909_13_gram151_run : box18909_13_gram150_left.bind (run row18909Orientation.signs 24 0x106361536352615260526532659163916194659364936193639243515031639032109253215360925491539143919031) = box18909_13_gram151_run0 :=
  box18909_13_gram151_run0_eq

def box18909_13_gram151 : Tree 12 := .close 24 0x106361536352615260526532659163916194659364936193639243515031639032109253215360925491539143919031
private theorem box18909_13_gram151_checked : box18909_13_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram150_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram151_run (by decide +kernel)

private def box18909_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram150_right.bind (run row18909Orientation.signs 3 0x957353919351))).map Grid.toRows)
private def box18909_13_gram152_run0 : Option (Grid 12) := box18909_13_gram152_run0Rows.map Grid.ofRows
private theorem box18909_13_gram152_run0_eq : (box18909_13_gram150_right.bind (run row18909Orientation.signs 3 0x957353919351)) = box18909_13_gram152_run0 := by decide +kernel

private theorem box18909_13_gram152_run : box18909_13_gram150_right.bind (run row18909Orientation.signs 3 0x957353919351) = box18909_13_gram152_run0 :=
  box18909_13_gram152_run0_eq

def box18909_13_gram152 : Tree 12 := .close 3 0x957353919351
private theorem box18909_13_gram152_checked : box18909_13_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram150_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram152_run (by decide +kernel)

def box18909_13_gram150 : Tree 12 := .split 4 0x9051925391539351 1 9 (102833526760048) box18909_13_gram151 box18909_13_gram152
private theorem box18909_13_gram150_checked : box18909_13_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram149_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram150_run box18909_13_gram150_left_eq box18909_13_gram150_right_eq box18909_13_gram151_checked box18909_13_gram152_checked

private def box18909_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram149_right.bind (run row18909Orientation.signs 5 0x91747495759154919174))).map Grid.toRows)
private def box18909_13_gram153_run0 : Option (Grid 12) := box18909_13_gram153_run0Rows.map Grid.ofRows
private theorem box18909_13_gram153_run0_eq : (box18909_13_gram149_right.bind (run row18909Orientation.signs 5 0x91747495759154919174)) = box18909_13_gram153_run0 := by decide +kernel

private theorem box18909_13_gram153_run : box18909_13_gram149_right.bind (run row18909Orientation.signs 5 0x91747495759154919174) = box18909_13_gram153_run0 :=
  box18909_13_gram153_run0_eq

private def box18909_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram153_run0 0 0 3 9 (-55498259486233) false).map Grid.toRows)
private def box18909_13_gram153_left : Option (Grid 12) := box18909_13_gram153_leftRows.map Grid.ofRows
private theorem box18909_13_gram153_left_eq : splitChild? row18909Orientation.signs box18909_13_gram153_run0 0 0 3 9 (-55498259486233) false = box18909_13_gram153_left := by decide +kernel

private def box18909_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram153_run0 0 0 3 9 (-55498259486233) true).map Grid.toRows)
private def box18909_13_gram153_right : Option (Grid 12) := box18909_13_gram153_rightRows.map Grid.ofRows
private theorem box18909_13_gram153_right_eq : splitChild? row18909Orientation.signs box18909_13_gram153_run0 0 0 3 9 (-55498259486233) true = box18909_13_gram153_right := by decide +kernel

private def box18909_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram153_left.bind (run row18909Orientation.signs 8 0x50315391935191745391749575915491))).map Grid.toRows)
private def box18909_13_gram154_run0 : Option (Grid 12) := box18909_13_gram154_run0Rows.map Grid.ofRows
private theorem box18909_13_gram154_run0_eq : (box18909_13_gram153_left.bind (run row18909Orientation.signs 8 0x50315391935191745391749575915491)) = box18909_13_gram154_run0 := by decide +kernel

private theorem box18909_13_gram154_run : box18909_13_gram153_left.bind (run row18909Orientation.signs 8 0x50315391935191745391749575915491) = box18909_13_gram154_run0 :=
  box18909_13_gram154_run0_eq

private def box18909_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram154_run0 0 0 1 9 (109068026321856) false).map Grid.toRows)
private def box18909_13_gram154_left : Option (Grid 12) := box18909_13_gram154_leftRows.map Grid.ofRows
private theorem box18909_13_gram154_left_eq : splitChild? row18909Orientation.signs box18909_13_gram154_run0 0 0 1 9 (109068026321856) false = box18909_13_gram154_left := by decide +kernel

private def box18909_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram154_run0 0 0 1 9 (109068026321856) true).map Grid.toRows)
private def box18909_13_gram154_right : Option (Grid 12) := box18909_13_gram154_rightRows.map Grid.ofRows
private theorem box18909_13_gram154_right_eq : splitChild? row18909Orientation.signs box18909_13_gram154_run0 0 0 1 9 (109068026321856) true = box18909_13_gram154_right := by decide +kernel

private def box18909_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram154_left.bind (run row18909Orientation.signs 32 0x10636352615260526532659163916395619464536152653263916390213032106194649321536052503163902130321065932153605290316390213032106593935143516390213032102153605254915391439190519031))).map Grid.toRows)
private def box18909_13_gram155_run0 : Option (Grid 12) := box18909_13_gram155_run0Rows.map Grid.ofRows
private theorem box18909_13_gram155_run0_eq : (box18909_13_gram154_left.bind (run row18909Orientation.signs 32 0x10636352615260526532659163916395619464536152653263916390213032106194649321536052503163902130321065932153605290316390213032106593935143516390213032102153605254915391439190519031)) = box18909_13_gram155_run0 := by decide +kernel

private def box18909_13_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram155_run0.bind (run row18909Orientation.signs 12 0x106363526152605265326591639163956194645361526532))).map Grid.toRows)
private def box18909_13_gram155_run32 : Option (Grid 12) := box18909_13_gram155_run32Rows.map Grid.ofRows
private theorem box18909_13_gram155_run32_eq : (box18909_13_gram155_run0.bind (run row18909Orientation.signs 12 0x106363526152605265326591639163956194645361526532)) = box18909_13_gram155_run32 := by decide +kernel

private theorem box18909_13_gram155_run : box18909_13_gram154_left.bind (run row18909Orientation.signs 44 0x10636352615260526532659163916395619464536152653263916390213032106194649321536052503163902130321065932153605290316390213032106593935143516390213032102153605254915391439190519031) = box18909_13_gram155_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x10636352615260526532659163916395619464536152653263916390213032106194649321536052503163902130321065932153605290316390213032106593935143516390213032102153605254915391439190519031 box18909_13_gram155_run0_eq (box18909_13_gram155_run32_eq)

def box18909_13_gram155 : Tree 12 := .close 44 0x10636352615260526532659163916395619464536152653263916390213032106194649321536052503163902130321065932153605290316390213032106593935143516390213032102153605254915391439190519031
private theorem box18909_13_gram155_checked : box18909_13_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram154_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram155_run (by decide +kernel)

private def box18909_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram154_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_13_gram156_run0 : Option (Grid 12) := box18909_13_gram156_run0Rows.map Grid.ofRows
private theorem box18909_13_gram156_run0_eq : (box18909_13_gram154_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_13_gram156_run0 := by decide +kernel

private theorem box18909_13_gram156_run : box18909_13_gram154_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_13_gram156_run0 :=
  box18909_13_gram156_run0_eq

def box18909_13_gram156 : Tree 12 := .close 1 0x9531
private theorem box18909_13_gram156_checked : box18909_13_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram154_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram156_run (by decide +kernel)

def box18909_13_gram154 : Tree 12 := .split 8 0x50315391935191745391749575915491 1 9 (109068026321856) box18909_13_gram155 box18909_13_gram156
private theorem box18909_13_gram154_checked : box18909_13_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram153_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram154_run box18909_13_gram154_left_eq box18909_13_gram154_right_eq box18909_13_gram155_checked box18909_13_gram156_checked

private def box18909_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram153_right.bind (run row18909Orientation.signs 1 0x4395))).map Grid.toRows)
private def box18909_13_gram157_run0 : Option (Grid 12) := box18909_13_gram157_run0Rows.map Grid.ofRows
private theorem box18909_13_gram157_run0_eq : (box18909_13_gram153_right.bind (run row18909Orientation.signs 1 0x4395)) = box18909_13_gram157_run0 := by decide +kernel

private theorem box18909_13_gram157_run : box18909_13_gram153_right.bind (run row18909Orientation.signs 1 0x4395) = box18909_13_gram157_run0 :=
  box18909_13_gram157_run0_eq

private def box18909_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram157_run0 0 0 1 9 (109068026321856) false).map Grid.toRows)
private def box18909_13_gram157_left : Option (Grid 12) := box18909_13_gram157_leftRows.map Grid.ofRows
private theorem box18909_13_gram157_left_eq : splitChild? row18909Orientation.signs box18909_13_gram157_run0 0 0 1 9 (109068026321856) false = box18909_13_gram157_left := by decide +kernel

private def box18909_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram157_run0 0 0 1 9 (109068026321856) true).map Grid.toRows)
private def box18909_13_gram157_right : Option (Grid 12) := box18909_13_gram157_rightRows.map Grid.ofRows
private theorem box18909_13_gram157_right_eq : splitChild? row18909Orientation.signs box18909_13_gram157_run0 0 0 1 9 (109068026321856) true = box18909_13_gram157_right := by decide +kernel

private def box18909_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram157_left.bind (run row18909Orientation.signs 6 0x925350313210215353914391))).map Grid.toRows)
private def box18909_13_gram158_run0 : Option (Grid 12) := box18909_13_gram158_run0Rows.map Grid.ofRows
private theorem box18909_13_gram158_run0_eq : (box18909_13_gram157_left.bind (run row18909Orientation.signs 6 0x925350313210215353914391)) = box18909_13_gram158_run0 := by decide +kernel

private theorem box18909_13_gram158_run : box18909_13_gram157_left.bind (run row18909Orientation.signs 6 0x925350313210215353914391) = box18909_13_gram158_run0 :=
  box18909_13_gram158_run0_eq

private def box18909_13_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram158_run0 0 0 5 9 (52626001453871) false).map Grid.toRows)
private def box18909_13_gram158_left : Option (Grid 12) := box18909_13_gram158_leftRows.map Grid.ofRows
private theorem box18909_13_gram158_left_eq : splitChild? row18909Orientation.signs box18909_13_gram158_run0 0 0 5 9 (52626001453871) false = box18909_13_gram158_left := by decide +kernel

private def box18909_13_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram158_run0 0 0 5 9 (52626001453871) true).map Grid.toRows)
private def box18909_13_gram158_right : Option (Grid 12) := box18909_13_gram158_rightRows.map Grid.ofRows
private theorem box18909_13_gram158_right_eq : splitChild? row18909Orientation.signs box18909_13_gram158_run0 0 0 5 9 (52626001453871) true = box18909_13_gram158_right := by decide +kernel

private def box18909_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram158_left.bind (run row18909Orientation.signs 22 0x9165659461946453615265326591639161946593649361936392639092536092905150313210549153912130))).map Grid.toRows)
private def box18909_13_gram159_run0 : Option (Grid 12) := box18909_13_gram159_run0Rows.map Grid.ofRows
private theorem box18909_13_gram159_run0_eq : (box18909_13_gram158_left.bind (run row18909Orientation.signs 22 0x9165659461946453615265326591639161946593649361936392639092536092905150313210549153912130)) = box18909_13_gram159_run0 := by decide +kernel

private theorem box18909_13_gram159_run : box18909_13_gram158_left.bind (run row18909Orientation.signs 22 0x9165659461946453615265326591639161946593649361936392639092536092905150313210549153912130) = box18909_13_gram159_run0 :=
  box18909_13_gram159_run0_eq

def box18909_13_gram159 : Tree 12 := .close 22 0x9165659461946453615265326591639161946593649361936392639092536092905150313210549153912130
private theorem box18909_13_gram159_checked : box18909_13_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram158_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram159_run (by decide +kernel)

private def box18909_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram158_right.bind (run row18909Orientation.signs 25 0x3120219661956594619492636453615265326591639161946193645365326391619465936493639263909253609254919051))).map Grid.toRows)
private def box18909_13_gram160_run0 : Option (Grid 12) := box18909_13_gram160_run0Rows.map Grid.ofRows
private theorem box18909_13_gram160_run0_eq : (box18909_13_gram158_right.bind (run row18909Orientation.signs 25 0x3120219661956594619492636453615265326591639161946193645365326391619465936493639263909253609254919051)) = box18909_13_gram160_run0 := by decide +kernel

private theorem box18909_13_gram160_run : box18909_13_gram158_right.bind (run row18909Orientation.signs 25 0x3120219661956594619492636453615265326591639161946193645365326391619465936493639263909253609254919051) = box18909_13_gram160_run0 :=
  box18909_13_gram160_run0_eq

def box18909_13_gram160 : Tree 12 := .close 25 0x3120219661956594619492636453615265326591639161946193645365326391619465936493639263909253609254919051
private theorem box18909_13_gram160_checked : box18909_13_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram158_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram160_run (by decide +kernel)

def box18909_13_gram158 : Tree 12 := .split 6 0x925350313210215353914391 5 9 (52626001453871) box18909_13_gram159 box18909_13_gram160
private theorem box18909_13_gram158_checked : box18909_13_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram157_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram158_run box18909_13_gram158_left_eq box18909_13_gram158_right_eq box18909_13_gram159_checked box18909_13_gram160_checked

private def box18909_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram157_right.bind (run row18909Orientation.signs 26 0x95415420429664939253639253914031639032104395917421536092547143719051503174957194925375915491539193519531))).map Grid.toRows)
private def box18909_13_gram161_run0 : Option (Grid 12) := box18909_13_gram161_run0Rows.map Grid.ofRows
private theorem box18909_13_gram161_run0_eq : (box18909_13_gram157_right.bind (run row18909Orientation.signs 26 0x95415420429664939253639253914031639032104395917421536092547143719051503174957194925375915491539193519531)) = box18909_13_gram161_run0 := by decide +kernel

private theorem box18909_13_gram161_run : box18909_13_gram157_right.bind (run row18909Orientation.signs 26 0x95415420429664939253639253914031639032104395917421536092547143719051503174957194925375915491539193519531) = box18909_13_gram161_run0 :=
  box18909_13_gram161_run0_eq

def box18909_13_gram161 : Tree 12 := .close 26 0x95415420429664939253639253914031639032104395917421536092547143719051503174957194925375915491539193519531
private theorem box18909_13_gram161_checked : box18909_13_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram157_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram161_run (by decide +kernel)

def box18909_13_gram157 : Tree 12 := .split 1 0x4395 1 9 (109068026321856) box18909_13_gram158 box18909_13_gram161
private theorem box18909_13_gram157_checked : box18909_13_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram153_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram157_run box18909_13_gram157_left_eq box18909_13_gram157_right_eq box18909_13_gram158_checked box18909_13_gram161_checked

def box18909_13_gram153 : Tree 12 := .split 5 0x91747495759154919174 3 9 (-55498259486233) box18909_13_gram154 box18909_13_gram157
private theorem box18909_13_gram153_checked : box18909_13_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram149_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram153_run box18909_13_gram153_left_eq box18909_13_gram153_right_eq box18909_13_gram154_checked box18909_13_gram157_checked

def box18909_13_gram149 : Tree 12 := .split 0 0x0 5 9 (35555791553340) box18909_13_gram150 box18909_13_gram153
theorem box18909_13_gram149_checked : box18909_13_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram149_run box18909_13_gram149_left_eq box18909_13_gram149_right_eq box18909_13_gram150_checked box18909_13_gram153_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
