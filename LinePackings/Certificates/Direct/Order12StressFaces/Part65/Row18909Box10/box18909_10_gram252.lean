module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_10_gram252_run : box18909_10_gram251_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram251_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram251_left

private def box18909_10_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram251_left 0 0 1 9 (110830072979133) false).map Grid.toRows)
private def box18909_10_gram252_left : Option (Grid 12) := box18909_10_gram252_leftRows.map Grid.ofRows
private theorem box18909_10_gram252_left_eq : splitChild? row18909Orientation.signs box18909_10_gram251_left 0 0 1 9 (110830072979133) false = box18909_10_gram252_left := by decide +kernel

private def box18909_10_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram251_left 0 0 1 9 (110830072979133) true).map Grid.toRows)
private def box18909_10_gram252_right : Option (Grid 12) := box18909_10_gram252_rightRows.map Grid.ofRows
private theorem box18909_10_gram252_right_eq : splitChild? row18909Orientation.signs box18909_10_gram251_left 0 0 1 9 (110830072979133) true = box18909_10_gram252_right := by decide +kernel

private def box18909_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram252_left.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_10_gram253_run0 : Option (Grid 12) := box18909_10_gram253_run0Rows.map Grid.ofRows
private theorem box18909_10_gram253_run0_eq : (box18909_10_gram252_left.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_10_gram253_run0 := by decide +kernel

private theorem box18909_10_gram253_run : box18909_10_gram252_left.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_10_gram253_run0 :=
  box18909_10_gram253_run0_eq

private def box18909_10_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram253_run0 0 0 3 9 (-47336463770566) false).map Grid.toRows)
private def box18909_10_gram253_left : Option (Grid 12) := box18909_10_gram253_leftRows.map Grid.ofRows
private theorem box18909_10_gram253_left_eq : splitChild? row18909Orientation.signs box18909_10_gram253_run0 0 0 3 9 (-47336463770566) false = box18909_10_gram253_left := by decide +kernel

private def box18909_10_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram253_run0 0 0 3 9 (-47336463770566) true).map Grid.toRows)
private def box18909_10_gram253_right : Option (Grid 12) := box18909_10_gram253_rightRows.map Grid.ofRows
private theorem box18909_10_gram253_right_eq : splitChild? row18909Orientation.signs box18909_10_gram253_run0 0 0 3 9 (-47336463770566) true = box18909_10_gram253_right := by decide +kernel

private def box18909_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram253_left.bind (run row18909Orientation.signs 2 0x43916390))).map Grid.toRows)
private def box18909_10_gram254_run0 : Option (Grid 12) := box18909_10_gram254_run0Rows.map Grid.ofRows
private theorem box18909_10_gram254_run0_eq : (box18909_10_gram253_left.bind (run row18909Orientation.signs 2 0x43916390)) = box18909_10_gram254_run0 := by decide +kernel

private theorem box18909_10_gram254_run : box18909_10_gram253_left.bind (run row18909Orientation.signs 2 0x43916390) = box18909_10_gram254_run0 :=
  box18909_10_gram254_run0_eq

private def box18909_10_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram254_run0 0 0 5 9 (81622267034057) false).map Grid.toRows)
private def box18909_10_gram254_left : Option (Grid 12) := box18909_10_gram254_leftRows.map Grid.ofRows
private theorem box18909_10_gram254_left_eq : splitChild? row18909Orientation.signs box18909_10_gram254_run0 0 0 5 9 (81622267034057) false = box18909_10_gram254_left := by decide +kernel

private def box18909_10_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram254_run0 0 0 5 9 (81622267034057) true).map Grid.toRows)
private def box18909_10_gram254_right : Option (Grid 12) := box18909_10_gram254_rightRows.map Grid.ofRows
private theorem box18909_10_gram254_right_eq : splitChild? row18909Orientation.signs box18909_10_gram254_run0 0 0 5 9 (81622267034057) true = box18909_10_gram254_right := by decide +kernel

private def box18909_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram254_left.bind (run row18909Orientation.signs 32 0x543242515341432121303210429621966194645392536392615265326391213032106194659364936392639092532153609221303210439592532153549153919051))).map Grid.toRows)
private def box18909_10_gram255_run0 : Option (Grid 12) := box18909_10_gram255_run0Rows.map Grid.ofRows
private theorem box18909_10_gram255_run0_eq : (box18909_10_gram254_left.bind (run row18909Orientation.signs 32 0x543242515341432121303210429621966194645392536392615265326391213032106194659364936392639092532153609221303210439592532153549153919051)) = box18909_10_gram255_run0 := by decide +kernel

private def box18909_10_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram255_run0.bind (run row18909Orientation.signs 1 0x5432))).map Grid.toRows)
private def box18909_10_gram255_run32 : Option (Grid 12) := box18909_10_gram255_run32Rows.map Grid.ofRows
private theorem box18909_10_gram255_run32_eq : (box18909_10_gram255_run0.bind (run row18909Orientation.signs 1 0x5432)) = box18909_10_gram255_run32 := by decide +kernel

private theorem box18909_10_gram255_run : box18909_10_gram254_left.bind (run row18909Orientation.signs 33 0x543242515341432121303210429621966194645392536392615265326391213032106194659364936392639092532153609221303210439592532153549153919051) = box18909_10_gram255_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x543242515341432121303210429621966194645392536392615265326391213032106194659364936392639092532153609221303210439592532153549153919051 box18909_10_gram255_run0_eq (box18909_10_gram255_run32_eq)

def box18909_10_gram255 : Tree 12 := .close 33 0x543242515341432121303210429621966194645392536392615265326391213032106194659364936392639092532153609221303210439592532153549153919051
private theorem box18909_10_gram255_checked : box18909_10_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram254_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram255_run (by decide +kernel)

private def box18909_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram254_right.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_10_gram256_run0 : Option (Grid 12) := box18909_10_gram256_run0Rows.map Grid.ofRows
private theorem box18909_10_gram256_run0_eq : (box18909_10_gram254_right.bind (run row18909Orientation.signs 1 0x9253)) = box18909_10_gram256_run0 := by decide +kernel

private theorem box18909_10_gram256_run : box18909_10_gram254_right.bind (run row18909Orientation.signs 1 0x9253) = box18909_10_gram256_run0 :=
  box18909_10_gram256_run0_eq

private def box18909_10_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram256_run0 0 0 1 9 (97407996427999) false).map Grid.toRows)
private def box18909_10_gram256_left : Option (Grid 12) := box18909_10_gram256_leftRows.map Grid.ofRows
private theorem box18909_10_gram256_left_eq : splitChild? row18909Orientation.signs box18909_10_gram256_run0 0 0 1 9 (97407996427999) false = box18909_10_gram256_left := by decide +kernel

private def box18909_10_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram256_run0 0 0 1 9 (97407996427999) true).map Grid.toRows)
private def box18909_10_gram256_right : Option (Grid 12) := box18909_10_gram256_rightRows.map Grid.ofRows
private theorem box18909_10_gram256_right_eq : splitChild? row18909Orientation.signs box18909_10_gram256_run0 0 0 1 9 (97407996427999) true = box18909_10_gram256_right := by decide +kernel

private def box18909_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram256_left.bind (run row18909Orientation.signs 4 0x6194659354919051))).map Grid.toRows)
private def box18909_10_gram257_run0 : Option (Grid 12) := box18909_10_gram257_run0Rows.map Grid.ofRows
private theorem box18909_10_gram257_run0_eq : (box18909_10_gram256_left.bind (run row18909Orientation.signs 4 0x6194659354919051)) = box18909_10_gram257_run0 := by decide +kernel

private theorem box18909_10_gram257_run : box18909_10_gram256_left.bind (run row18909Orientation.signs 4 0x6194659354919051) = box18909_10_gram257_run0 :=
  box18909_10_gram257_run0_eq

private def box18909_10_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram257_run0 0 0 3 9 (-58801836223724) false).map Grid.toRows)
private def box18909_10_gram257_left : Option (Grid 12) := box18909_10_gram257_leftRows.map Grid.ofRows
private theorem box18909_10_gram257_left_eq : splitChild? row18909Orientation.signs box18909_10_gram257_run0 0 0 3 9 (-58801836223724) false = box18909_10_gram257_left := by decide +kernel

private def box18909_10_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram257_run0 0 0 3 9 (-58801836223724) true).map Grid.toRows)
private def box18909_10_gram257_right : Option (Grid 12) := box18909_10_gram257_rightRows.map Grid.ofRows
private theorem box18909_10_gram257_right_eq : splitChild? row18909Orientation.signs box18909_10_gram257_run0 0 0 3 9 (-58801836223724) true = box18909_10_gram257_right := by decide +kernel

private def box18909_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram257_left.bind (run row18909Orientation.signs 18 0x916561946453615265326391639032906194645392536532639153914391903163903290))).map Grid.toRows)
private def box18909_10_gram258_run0 : Option (Grid 12) := box18909_10_gram258_run0Rows.map Grid.ofRows
private theorem box18909_10_gram258_run0_eq : (box18909_10_gram257_left.bind (run row18909Orientation.signs 18 0x916561946453615265326391639032906194645392536532639153914391903163903290)) = box18909_10_gram258_run0 := by decide +kernel

private theorem box18909_10_gram258_run : box18909_10_gram257_left.bind (run row18909Orientation.signs 18 0x916561946453615265326391639032906194645392536532639153914391903163903290) = box18909_10_gram258_run0 :=
  box18909_10_gram258_run0_eq

def box18909_10_gram258 : Tree 12 := .close 18 0x916561946453615265326391639032906194645392536532639153914391903163903290
private theorem box18909_10_gram258_checked : box18909_10_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram257_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram258_run (by decide +kernel)

private def box18909_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram257_right.bind (run row18909Orientation.signs 18 0x219661959165619492636453615265326391639032906194649392535391439190316390))).map Grid.toRows)
private def box18909_10_gram259_run0 : Option (Grid 12) := box18909_10_gram259_run0Rows.map Grid.ofRows
private theorem box18909_10_gram259_run0_eq : (box18909_10_gram257_right.bind (run row18909Orientation.signs 18 0x219661959165619492636453615265326391639032906194649392535391439190316390)) = box18909_10_gram259_run0 := by decide +kernel

private theorem box18909_10_gram259_run : box18909_10_gram257_right.bind (run row18909Orientation.signs 18 0x219661959165619492636453615265326391639032906194649392535391439190316390) = box18909_10_gram259_run0 :=
  box18909_10_gram259_run0_eq

def box18909_10_gram259 : Tree 12 := .close 18 0x219661959165619492636453615265326391639032906194649392535391439190316390
private theorem box18909_10_gram259_checked : box18909_10_gram259.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram257_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram259_run (by decide +kernel)

def box18909_10_gram257 : Tree 12 := .split 4 0x6194659354919051 3 9 (-58801836223724) box18909_10_gram258 box18909_10_gram259
private theorem box18909_10_gram257_checked : box18909_10_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram256_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram257_run box18909_10_gram257_left_eq box18909_10_gram257_right_eq box18909_10_gram258_checked box18909_10_gram259_checked

private def box18909_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram256_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645363926152653263916390329092404296619464539253605265329051423150314031639032906395659360925491539143919051))).map Grid.toRows)
private def box18909_10_gram260_run0 : Option (Grid 12) := box18909_10_gram260_run0Rows.map Grid.ofRows
private theorem box18909_10_gram260_run0_eq : (box18909_10_gram256_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645363926152653263916390329092404296619464539253605265329051423150314031639032906395659360925491539143919051)) = box18909_10_gram260_run0 := by decide +kernel

private theorem box18909_10_gram260_run : box18909_10_gram256_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645363926152653263916390329092404296619464539253605265329051423150314031639032906395659360925491539143919051) = box18909_10_gram260_run0 :=
  box18909_10_gram260_run0_eq

def box18909_10_gram260 : Tree 12 := .close 32 0x21656594619421949263645363926152653263916390329092404296619464539253605265329051423150314031639032906395659360925491539143919051
private theorem box18909_10_gram260_checked : box18909_10_gram260.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram256_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram260_run (by decide +kernel)

def box18909_10_gram256 : Tree 12 := .split 1 0x9253 1 9 (97407996427999) box18909_10_gram257 box18909_10_gram260
private theorem box18909_10_gram256_checked : box18909_10_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram254_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram256_run box18909_10_gram256_left_eq box18909_10_gram256_right_eq box18909_10_gram257_checked box18909_10_gram260_checked

def box18909_10_gram254 : Tree 12 := .split 2 0x43916390 5 9 (81622267034057) box18909_10_gram255 box18909_10_gram256
private theorem box18909_10_gram254_checked : box18909_10_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram253_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram254_run box18909_10_gram254_left_eq box18909_10_gram254_right_eq box18909_10_gram255_checked box18909_10_gram256_checked

private def box18909_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram253_right.bind (run row18909Orientation.signs 3 0x423143919031))).map Grid.toRows)
private def box18909_10_gram261_run0 : Option (Grid 12) := box18909_10_gram261_run0Rows.map Grid.ofRows
private theorem box18909_10_gram261_run0_eq : (box18909_10_gram253_right.bind (run row18909Orientation.signs 3 0x423143919031)) = box18909_10_gram261_run0 := by decide +kernel

private theorem box18909_10_gram261_run : box18909_10_gram253_right.bind (run row18909Orientation.signs 3 0x423143919031) = box18909_10_gram261_run0 :=
  box18909_10_gram261_run0_eq

private def box18909_10_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram261_run0 0 0 5 9 (81622267034057) false).map Grid.toRows)
private def box18909_10_gram261_left : Option (Grid 12) := box18909_10_gram261_leftRows.map Grid.ofRows
private theorem box18909_10_gram261_left_eq : splitChild? row18909Orientation.signs box18909_10_gram261_run0 0 0 5 9 (81622267034057) false = box18909_10_gram261_left := by decide +kernel

private def box18909_10_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram261_run0 0 0 5 9 (81622267034057) true).map Grid.toRows)
private def box18909_10_gram261_right : Option (Grid 12) := box18909_10_gram261_rightRows.map Grid.ofRows
private theorem box18909_10_gram261_right_eq : splitChild? row18909Orientation.signs box18909_10_gram261_run0 0 0 5 9 (81622267034057) true = box18909_10_gram261_right := by decide +kernel

private def box18909_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram261_left.bind (run row18909Orientation.signs 27 0x219661956594619492636453925363926152653263912130321061942194645365326391429661946593649363926390609292535491))).map Grid.toRows)
private def box18909_10_gram262_run0 : Option (Grid 12) := box18909_10_gram262_run0Rows.map Grid.ofRows
private theorem box18909_10_gram262_run0_eq : (box18909_10_gram261_left.bind (run row18909Orientation.signs 27 0x219661956594619492636453925363926152653263912130321061942194645365326391429661946593649363926390609292535491)) = box18909_10_gram262_run0 := by decide +kernel

private theorem box18909_10_gram262_run : box18909_10_gram261_left.bind (run row18909Orientation.signs 27 0x219661956594619492636453925363926152653263912130321061942194645365326391429661946593649363926390609292535491) = box18909_10_gram262_run0 :=
  box18909_10_gram262_run0_eq

def box18909_10_gram262 : Tree 12 := .close 27 0x219661956594619492636453925363926152653263912130321061942194645365326391429661946593649363926390609292535491
private theorem box18909_10_gram262_checked : box18909_10_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram261_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram262_run (by decide +kernel)

private def box18909_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram261_right.bind (run row18909Orientation.signs 3 0x639060929253))).map Grid.toRows)
private def box18909_10_gram263_run0 : Option (Grid 12) := box18909_10_gram263_run0Rows.map Grid.ofRows
private theorem box18909_10_gram263_run0_eq : (box18909_10_gram261_right.bind (run row18909Orientation.signs 3 0x639060929253)) = box18909_10_gram263_run0 := by decide +kernel

private theorem box18909_10_gram263_run : box18909_10_gram261_right.bind (run row18909Orientation.signs 3 0x639060929253) = box18909_10_gram263_run0 :=
  box18909_10_gram263_run0_eq

private def box18909_10_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram263_run0 0 0 1 9 (97407996427999) false).map Grid.toRows)
private def box18909_10_gram263_left : Option (Grid 12) := box18909_10_gram263_leftRows.map Grid.ofRows
private theorem box18909_10_gram263_left_eq : splitChild? row18909Orientation.signs box18909_10_gram263_run0 0 0 1 9 (97407996427999) false = box18909_10_gram263_left := by decide +kernel

private def box18909_10_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram263_run0 0 0 1 9 (97407996427999) true).map Grid.toRows)
private def box18909_10_gram263_right : Option (Grid 12) := box18909_10_gram263_rightRows.map Grid.ofRows
private theorem box18909_10_gram263_right_eq : splitChild? row18909Orientation.signs box18909_10_gram263_run0 0 0 1 9 (97407996427999) true = box18909_10_gram263_right := by decide +kernel

private def box18909_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram263_left.bind (run row18909Orientation.signs 15 0x429664539253639265326391423132106194659364939253215353914391))).map Grid.toRows)
private def box18909_10_gram264_run0 : Option (Grid 12) := box18909_10_gram264_run0Rows.map Grid.ofRows
private theorem box18909_10_gram264_run0_eq : (box18909_10_gram263_left.bind (run row18909Orientation.signs 15 0x429664539253639265326391423132106194659364939253215353914391)) = box18909_10_gram264_run0 := by decide +kernel

private theorem box18909_10_gram264_run : box18909_10_gram263_left.bind (run row18909Orientation.signs 15 0x429664539253639265326391423132106194659364939253215353914391) = box18909_10_gram264_run0 :=
  box18909_10_gram264_run0_eq

def box18909_10_gram264 : Tree 12 := .close 15 0x429664539253639265326391423132106194659364939253215353914391
private theorem box18909_10_gram264_checked : box18909_10_gram264.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram263_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram264_run (by decide +kernel)

private def box18909_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram263_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619461936453925363926532639163903290619465936493549143919051))).map Grid.toRows)
private def box18909_10_gram265_run0 : Option (Grid 12) := box18909_10_gram265_run0Rows.map Grid.ofRows
private theorem box18909_10_gram265_run0_eq : (box18909_10_gram263_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619461936453925363926532639163903290619465936493549143919051)) = box18909_10_gram265_run0 := by decide +kernel

private theorem box18909_10_gram265_run : box18909_10_gram263_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619461936453925363926532639163903290619465936493549143919051) = box18909_10_gram265_run0 :=
  box18909_10_gram265_run0_eq

def box18909_10_gram265 : Tree 12 := .close 20 0x43212130321042962196619461936453925363926532639163903290619465936493549143919051
private theorem box18909_10_gram265_checked : box18909_10_gram265.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram263_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram265_run (by decide +kernel)

def box18909_10_gram263 : Tree 12 := .split 3 0x639060929253 1 9 (97407996427999) box18909_10_gram264 box18909_10_gram265
private theorem box18909_10_gram263_checked : box18909_10_gram263.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram261_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram263_run box18909_10_gram263_left_eq box18909_10_gram263_right_eq box18909_10_gram264_checked box18909_10_gram265_checked

def box18909_10_gram261 : Tree 12 := .split 3 0x423143919031 5 9 (81622267034057) box18909_10_gram262 box18909_10_gram263
private theorem box18909_10_gram261_checked : box18909_10_gram261.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram253_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram261_run box18909_10_gram261_left_eq box18909_10_gram261_right_eq box18909_10_gram262_checked box18909_10_gram263_checked

def box18909_10_gram253 : Tree 12 := .split 3 0x435154919051 3 9 (-47336463770566) box18909_10_gram254 box18909_10_gram261
private theorem box18909_10_gram253_checked : box18909_10_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram252_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram253_run box18909_10_gram253_left_eq box18909_10_gram253_right_eq box18909_10_gram254_checked box18909_10_gram261_checked

private def box18909_10_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram252_right.bind (run row18909Orientation.signs 24 0x549143519051917421536052749150312130321091746593215374915491539191747491639091747491437190517194))).map Grid.toRows)
private def box18909_10_gram266_run0 : Option (Grid 12) := box18909_10_gram266_run0Rows.map Grid.ofRows
private theorem box18909_10_gram266_run0_eq : (box18909_10_gram252_right.bind (run row18909Orientation.signs 24 0x549143519051917421536052749150312130321091746593215374915491539191747491639091747491437190517194)) = box18909_10_gram266_run0 := by decide +kernel

private theorem box18909_10_gram266_run : box18909_10_gram252_right.bind (run row18909Orientation.signs 24 0x549143519051917421536052749150312130321091746593215374915491539191747491639091747491437190517194) = box18909_10_gram266_run0 :=
  box18909_10_gram266_run0_eq

private def box18909_10_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram266_run0 0 0 3 9 (-47282159729301) false).map Grid.toRows)
private def box18909_10_gram266_left : Option (Grid 12) := box18909_10_gram266_leftRows.map Grid.ofRows
private theorem box18909_10_gram266_left_eq : splitChild? row18909Orientation.signs box18909_10_gram266_run0 0 0 3 9 (-47282159729301) false = box18909_10_gram266_left := by decide +kernel

private def box18909_10_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram266_run0 0 0 3 9 (-47282159729301) true).map Grid.toRows)
private def box18909_10_gram266_right : Option (Grid 12) := box18909_10_gram266_rightRows.map Grid.ofRows
private theorem box18909_10_gram266_right_eq : splitChild? row18909Orientation.signs box18909_10_gram266_run0 0 0 3 9 (-47282159729301) true = box18909_10_gram266_right := by decide +kernel

private def box18909_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram266_left.bind (run row18909Orientation.signs 20 0x54204296645392536532639153919351503140316390321061946593215354915391439190519531))).map Grid.toRows)
private def box18909_10_gram267_run0 : Option (Grid 12) := box18909_10_gram267_run0Rows.map Grid.ofRows
private theorem box18909_10_gram267_run0_eq : (box18909_10_gram266_left.bind (run row18909Orientation.signs 20 0x54204296645392536532639153919351503140316390321061946593215354915391439190519531)) = box18909_10_gram267_run0 := by decide +kernel

private theorem box18909_10_gram267_run : box18909_10_gram266_left.bind (run row18909Orientation.signs 20 0x54204296645392536532639153919351503140316390321061946593215354915391439190519531) = box18909_10_gram267_run0 :=
  box18909_10_gram267_run0_eq

def box18909_10_gram267 : Tree 12 := .close 20 0x54204296645392536532639153919351503140316390321061946593215354915391439190519531
private theorem box18909_10_gram267_checked : box18909_10_gram267.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram266_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram267_run (by decide +kernel)

private def box18909_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram266_right.bind (run row18909Orientation.signs 32 0x21966195916561946593926364536152653263913210619464536532639163902130321061946593649321536092639021303210925321536092213032109253215353914391903121303210))).map Grid.toRows)
private def box18909_10_gram268_run0 : Option (Grid 12) := box18909_10_gram268_run0Rows.map Grid.ofRows
private theorem box18909_10_gram268_run0_eq : (box18909_10_gram266_right.bind (run row18909Orientation.signs 32 0x21966195916561946593926364536152653263913210619464536532639163902130321061946593649321536092639021303210925321536092213032109253215353914391903121303210)) = box18909_10_gram268_run0 := by decide +kernel

private def box18909_10_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram268_run0.bind (run row18909Orientation.signs 6 0x219661959165619465939263))).map Grid.toRows)
private def box18909_10_gram268_run32 : Option (Grid 12) := box18909_10_gram268_run32Rows.map Grid.ofRows
private theorem box18909_10_gram268_run32_eq : (box18909_10_gram268_run0.bind (run row18909Orientation.signs 6 0x219661959165619465939263)) = box18909_10_gram268_run32 := by decide +kernel

private theorem box18909_10_gram268_run : box18909_10_gram266_right.bind (run row18909Orientation.signs 38 0x21966195916561946593926364536152653263913210619464536532639163902130321061946593649321536092639021303210925321536092213032109253215353914391903121303210) = box18909_10_gram268_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x21966195916561946593926364536152653263913210619464536532639163902130321061946593649321536092639021303210925321536092213032109253215353914391903121303210 box18909_10_gram268_run0_eq (box18909_10_gram268_run32_eq)

def box18909_10_gram268 : Tree 12 := .close 38 0x21966195916561946593926364536152653263913210619464536532639163902130321061946593649321536092639021303210925321536092213032109253215353914391903121303210
private theorem box18909_10_gram268_checked : box18909_10_gram268.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram266_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram268_run (by decide +kernel)

def box18909_10_gram266 : Tree 12 := .split 24 0x549143519051917421536052749150312130321091746593215374915491539191747491639091747491437190517194 3 9 (-47282159729301) box18909_10_gram267 box18909_10_gram268
private theorem box18909_10_gram266_checked : box18909_10_gram266.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram252_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram266_run box18909_10_gram266_left_eq box18909_10_gram266_right_eq box18909_10_gram267_checked box18909_10_gram268_checked

def box18909_10_gram252 : Tree 12 := .split 0 0x0 1 9 (110830072979133) box18909_10_gram253 box18909_10_gram266
theorem box18909_10_gram252_checked : box18909_10_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram251_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram252_run box18909_10_gram252_left_eq box18909_10_gram252_right_eq box18909_10_gram253_checked box18909_10_gram266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
