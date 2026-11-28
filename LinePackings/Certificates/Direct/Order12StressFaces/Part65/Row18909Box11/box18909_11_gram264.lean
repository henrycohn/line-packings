module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_11_gram264_run : box18909_11_gram263_left.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram263_left :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram263_left

private def box18909_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram263_left 0 0 1 9 (110935384636172) false).map Grid.toRows)
private def box18909_11_gram264_left : Option (Grid 12) := box18909_11_gram264_leftRows.map Grid.ofRows
private theorem box18909_11_gram264_left_eq : splitChild? row18909Orientation.signs box18909_11_gram263_left 0 0 1 9 (110935384636172) false = box18909_11_gram264_left := by decide +kernel

private def box18909_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram263_left 0 0 1 9 (110935384636172) true).map Grid.toRows)
private def box18909_11_gram264_right : Option (Grid 12) := box18909_11_gram264_rightRows.map Grid.ofRows
private theorem box18909_11_gram264_right_eq : splitChild? row18909Orientation.signs box18909_11_gram263_left 0 0 1 9 (110935384636172) true = box18909_11_gram264_right := by decide +kernel

private def box18909_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram264_left.bind (run row18909Orientation.signs 2 0x43515491))).map Grid.toRows)
private def box18909_11_gram265_run0 : Option (Grid 12) := box18909_11_gram265_run0Rows.map Grid.ofRows
private theorem box18909_11_gram265_run0_eq : (box18909_11_gram264_left.bind (run row18909Orientation.signs 2 0x43515491)) = box18909_11_gram265_run0 := by decide +kernel

private theorem box18909_11_gram265_run : box18909_11_gram264_left.bind (run row18909Orientation.signs 2 0x43515491) = box18909_11_gram265_run0 :=
  box18909_11_gram265_run0_eq

private def box18909_11_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram265_run0 0 0 3 9 (-48336613357175) false).map Grid.toRows)
private def box18909_11_gram265_left : Option (Grid 12) := box18909_11_gram265_leftRows.map Grid.ofRows
private theorem box18909_11_gram265_left_eq : splitChild? row18909Orientation.signs box18909_11_gram265_run0 0 0 3 9 (-48336613357175) false = box18909_11_gram265_left := by decide +kernel

private def box18909_11_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram265_run0 0 0 3 9 (-48336613357175) true).map Grid.toRows)
private def box18909_11_gram265_right : Option (Grid 12) := box18909_11_gram265_rightRows.map Grid.ofRows
private theorem box18909_11_gram265_right_eq : splitChild? row18909Orientation.signs box18909_11_gram265_run0 0 0 3 9 (-48336613357175) true = box18909_11_gram265_right := by decide +kernel

private def box18909_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram265_left.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_11_gram266_run0 : Option (Grid 12) := box18909_11_gram266_run0Rows.map Grid.ofRows
private theorem box18909_11_gram266_run0_eq : (box18909_11_gram265_left.bind (run row18909Orientation.signs 1 0x4391)) = box18909_11_gram266_run0 := by decide +kernel

private theorem box18909_11_gram266_run : box18909_11_gram265_left.bind (run row18909Orientation.signs 1 0x4391) = box18909_11_gram266_run0 :=
  box18909_11_gram266_run0_eq

private def box18909_11_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram266_run0 0 0 5 9 (83129491485115) false).map Grid.toRows)
private def box18909_11_gram266_left : Option (Grid 12) := box18909_11_gram266_leftRows.map Grid.ofRows
private theorem box18909_11_gram266_left_eq : splitChild? row18909Orientation.signs box18909_11_gram266_run0 0 0 5 9 (83129491485115) false = box18909_11_gram266_left := by decide +kernel

private def box18909_11_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram266_run0 0 0 5 9 (83129491485115) true).map Grid.toRows)
private def box18909_11_gram266_right : Option (Grid 12) := box18909_11_gram266_rightRows.map Grid.ofRows
private theorem box18909_11_gram266_right_eq : splitChild? row18909Orientation.signs box18909_11_gram266_run0 0 0 5 9 (83129491485115) true = box18909_11_gram266_right := by decide +kernel

private def box18909_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram266_left.bind (run row18909Orientation.signs 32 0x10525042403143212130321042962196619464539253615265326391423132106194659364932153639263902130321092532153609221303210925321534351213032102153549153919051))).map Grid.toRows)
private def box18909_11_gram267_run0 : Option (Grid 12) := box18909_11_gram267_run0Rows.map Grid.ofRows
private theorem box18909_11_gram267_run0_eq : (box18909_11_gram266_left.bind (run row18909Orientation.signs 32 0x10525042403143212130321042962196619464539253615265326391423132106194659364932153639263902130321092532153609221303210925321534351213032102153549153919051)) = box18909_11_gram267_run0 := by decide +kernel

private def box18909_11_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram267_run0.bind (run row18909Orientation.signs 6 0x105250424031432121303210))).map Grid.toRows)
private def box18909_11_gram267_run32 : Option (Grid 12) := box18909_11_gram267_run32Rows.map Grid.ofRows
private theorem box18909_11_gram267_run32_eq : (box18909_11_gram267_run0.bind (run row18909Orientation.signs 6 0x105250424031432121303210)) = box18909_11_gram267_run32 := by decide +kernel

private theorem box18909_11_gram267_run : box18909_11_gram266_left.bind (run row18909Orientation.signs 38 0x10525042403143212130321042962196619464539253615265326391423132106194659364932153639263902130321092532153609221303210925321534351213032102153549153919051) = box18909_11_gram267_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x10525042403143212130321042962196619464539253615265326391423132106194659364932153639263902130321092532153609221303210925321534351213032102153549153919051 box18909_11_gram267_run0_eq (box18909_11_gram267_run32_eq)

def box18909_11_gram267 : Tree 12 := .close 38 0x10525042403143212130321042962196619464539253615265326391423132106194659364932153639263902130321092532153609221303210925321534351213032102153549153919051
private theorem box18909_11_gram267_checked : box18909_11_gram267.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram266_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram267_run (by decide +kernel)

private def box18909_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram266_right.bind (run row18909Orientation.signs 2 0x63909051))).map Grid.toRows)
private def box18909_11_gram268_run0 : Option (Grid 12) := box18909_11_gram268_run0Rows.map Grid.ofRows
private theorem box18909_11_gram268_run0_eq : (box18909_11_gram266_right.bind (run row18909Orientation.signs 2 0x63909051)) = box18909_11_gram268_run0 := by decide +kernel

private theorem box18909_11_gram268_run : box18909_11_gram266_right.bind (run row18909Orientation.signs 2 0x63909051) = box18909_11_gram268_run0 :=
  box18909_11_gram268_run0_eq

private def box18909_11_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram268_run0 0 0 1 9 (97733190932042) false).map Grid.toRows)
private def box18909_11_gram268_left : Option (Grid 12) := box18909_11_gram268_leftRows.map Grid.ofRows
private theorem box18909_11_gram268_left_eq : splitChild? row18909Orientation.signs box18909_11_gram268_run0 0 0 1 9 (97733190932042) false = box18909_11_gram268_left := by decide +kernel

private def box18909_11_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram268_run0 0 0 1 9 (97733190932042) true).map Grid.toRows)
private def box18909_11_gram268_right : Option (Grid 12) := box18909_11_gram268_rightRows.map Grid.ofRows
private theorem box18909_11_gram268_right_eq : splitChild? row18909Orientation.signs box18909_11_gram268_run0 0 0 1 9 (97733190932042) true = box18909_11_gram268_right := by decide +kernel

private def box18909_11_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram268_left.bind (run row18909Orientation.signs 3 0x905161946593))).map Grid.toRows)
private def box18909_11_gram269_run0 : Option (Grid 12) := box18909_11_gram269_run0Rows.map Grid.ofRows
private theorem box18909_11_gram269_run0_eq : (box18909_11_gram268_left.bind (run row18909Orientation.signs 3 0x905161946593)) = box18909_11_gram269_run0 := by decide +kernel

private theorem box18909_11_gram269_run : box18909_11_gram268_left.bind (run row18909Orientation.signs 3 0x905161946593) = box18909_11_gram269_run0 :=
  box18909_11_gram269_run0_eq

private def box18909_11_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram269_run0 0 0 3 9 (-59756934833213) false).map Grid.toRows)
private def box18909_11_gram269_left : Option (Grid 12) := box18909_11_gram269_leftRows.map Grid.ofRows
private theorem box18909_11_gram269_left_eq : splitChild? row18909Orientation.signs box18909_11_gram269_run0 0 0 3 9 (-59756934833213) false = box18909_11_gram269_left := by decide +kernel

private def box18909_11_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram269_run0 0 0 3 9 (-59756934833213) true).map Grid.toRows)
private def box18909_11_gram269_right : Option (Grid 12) := box18909_11_gram269_rightRows.map Grid.ofRows
private theorem box18909_11_gram269_right_eq : splitChild? row18909Orientation.signs box18909_11_gram269_run0 0 0 3 9 (-59756934833213) true = box18909_11_gram269_right := by decide +kernel

private def box18909_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram269_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653263913290619464539253653263915391439190316390))).map Grid.toRows)
private def box18909_11_gram270_run0 : Option (Grid 12) := box18909_11_gram270_run0Rows.map Grid.ofRows
private theorem box18909_11_gram270_run0_eq : (box18909_11_gram269_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653263913290619464539253653263915391439190316390)) = box18909_11_gram270_run0 := by decide +kernel

private theorem box18909_11_gram270_run : box18909_11_gram269_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653263913290619464539253653263915391439190316390) = box18909_11_gram270_run0 :=
  box18909_11_gram270_run0_eq

def box18909_11_gram270 : Tree 12 := .close 18 0x312021966195619464536152653263913290619464539253653263915391439190316390
private theorem box18909_11_gram270_checked : box18909_11_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram269_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram270_run (by decide +kernel)

private def box18909_11_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram269_right.bind (run row18909Orientation.signs 16 0x3120219661956194645392536152653263913290619464939253539143916390))).map Grid.toRows)
private def box18909_11_gram271_run0 : Option (Grid 12) := box18909_11_gram271_run0Rows.map Grid.ofRows
private theorem box18909_11_gram271_run0_eq : (box18909_11_gram269_right.bind (run row18909Orientation.signs 16 0x3120219661956194645392536152653263913290619464939253539143916390)) = box18909_11_gram271_run0 := by decide +kernel

private theorem box18909_11_gram271_run : box18909_11_gram269_right.bind (run row18909Orientation.signs 16 0x3120219661956194645392536152653263913290619464939253539143916390) = box18909_11_gram271_run0 :=
  box18909_11_gram271_run0_eq

def box18909_11_gram271 : Tree 12 := .close 16 0x3120219661956194645392536152653263913290619464939253539143916390
private theorem box18909_11_gram271_checked : box18909_11_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram269_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram271_run (by decide +kernel)

def box18909_11_gram269 : Tree 12 := .split 3 0x905161946593 3 9 (-59756934833213) box18909_11_gram270 box18909_11_gram271
private theorem box18909_11_gram269_checked : box18909_11_gram269.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram268_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram269_run box18909_11_gram269_left_eq box18909_11_gram269_right_eq box18909_11_gram270_checked box18909_11_gram271_checked

private def box18909_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram268_right.bind (run row18909Orientation.signs 20 0x91656194645361526532639163903290619464539253605265329051503163956593549153914391))).map Grid.toRows)
private def box18909_11_gram272_run0 : Option (Grid 12) := box18909_11_gram272_run0Rows.map Grid.ofRows
private theorem box18909_11_gram272_run0_eq : (box18909_11_gram268_right.bind (run row18909Orientation.signs 20 0x91656194645361526532639163903290619464539253605265329051503163956593549153914391)) = box18909_11_gram272_run0 := by decide +kernel

private theorem box18909_11_gram272_run : box18909_11_gram268_right.bind (run row18909Orientation.signs 20 0x91656194645361526532639163903290619464539253605265329051503163956593549153914391) = box18909_11_gram272_run0 :=
  box18909_11_gram272_run0_eq

def box18909_11_gram272 : Tree 12 := .close 20 0x91656194645361526532639163903290619464539253605265329051503163956593549153914391
private theorem box18909_11_gram272_checked : box18909_11_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram268_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram272_run (by decide +kernel)

def box18909_11_gram268 : Tree 12 := .split 2 0x63909051 1 9 (97733190932042) box18909_11_gram269 box18909_11_gram272
private theorem box18909_11_gram268_checked : box18909_11_gram268.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram266_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram268_run box18909_11_gram268_left_eq box18909_11_gram268_right_eq box18909_11_gram269_checked box18909_11_gram272_checked

def box18909_11_gram266 : Tree 12 := .split 1 0x4391 5 9 (83129491485115) box18909_11_gram267 box18909_11_gram268
private theorem box18909_11_gram266_checked : box18909_11_gram266.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram265_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram266_run box18909_11_gram266_left_eq box18909_11_gram266_right_eq box18909_11_gram267_checked box18909_11_gram268_checked

private def box18909_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram265_right.bind (run row18909Orientation.signs 2 0x42314391))).map Grid.toRows)
private def box18909_11_gram273_run0 : Option (Grid 12) := box18909_11_gram273_run0Rows.map Grid.ofRows
private theorem box18909_11_gram273_run0_eq : (box18909_11_gram265_right.bind (run row18909Orientation.signs 2 0x42314391)) = box18909_11_gram273_run0 := by decide +kernel

private theorem box18909_11_gram273_run : box18909_11_gram265_right.bind (run row18909Orientation.signs 2 0x42314391) = box18909_11_gram273_run0 :=
  box18909_11_gram273_run0_eq

private def box18909_11_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram273_run0 0 0 5 9 (83129491485115) false).map Grid.toRows)
private def box18909_11_gram273_left : Option (Grid 12) := box18909_11_gram273_leftRows.map Grid.ofRows
private theorem box18909_11_gram273_left_eq : splitChild? row18909Orientation.signs box18909_11_gram273_run0 0 0 5 9 (83129491485115) false = box18909_11_gram273_left := by decide +kernel

private def box18909_11_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram273_run0 0 0 5 9 (83129491485115) true).map Grid.toRows)
private def box18909_11_gram273_right : Option (Grid 12) := box18909_11_gram273_rightRows.map Grid.ofRows
private theorem box18909_11_gram273_right_eq : splitChild? row18909Orientation.signs box18909_11_gram273_run0 0 0 5 9 (83129491485115) true = box18909_11_gram273_right := by decide +kernel

private def box18909_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram273_left.bind (run row18909Orientation.signs 32 0x54325341324143212130321042962196619464539253639261526532639121303210619421946453653263914296619465936493639263906092925354919051))).map Grid.toRows)
private def box18909_11_gram274_run0 : Option (Grid 12) := box18909_11_gram274_run0Rows.map Grid.ofRows
private theorem box18909_11_gram274_run0_eq : (box18909_11_gram273_left.bind (run row18909Orientation.signs 32 0x54325341324143212130321042962196619464539253639261526532639121303210619421946453653263914296619465936493639263906092925354919051)) = box18909_11_gram274_run0 := by decide +kernel

private theorem box18909_11_gram274_run : box18909_11_gram273_left.bind (run row18909Orientation.signs 32 0x54325341324143212130321042962196619464539253639261526532639121303210619421946453653263914296619465936493639263906092925354919051) = box18909_11_gram274_run0 :=
  box18909_11_gram274_run0_eq

def box18909_11_gram274 : Tree 12 := .close 32 0x54325341324143212130321042962196619464539253639261526532639121303210619421946453653263914296619465936493639263906092925354919051
private theorem box18909_11_gram274_checked : box18909_11_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram273_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram274_run (by decide +kernel)

private def box18909_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram273_right.bind (run row18909Orientation.signs 2 0x92539051))).map Grid.toRows)
private def box18909_11_gram275_run0 : Option (Grid 12) := box18909_11_gram275_run0Rows.map Grid.ofRows
private theorem box18909_11_gram275_run0_eq : (box18909_11_gram273_right.bind (run row18909Orientation.signs 2 0x92539051)) = box18909_11_gram275_run0 := by decide +kernel

private theorem box18909_11_gram275_run : box18909_11_gram273_right.bind (run row18909Orientation.signs 2 0x92539051) = box18909_11_gram275_run0 :=
  box18909_11_gram275_run0_eq

private def box18909_11_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram275_run0 0 0 1 9 (97733190932042) false).map Grid.toRows)
private def box18909_11_gram275_left : Option (Grid 12) := box18909_11_gram275_leftRows.map Grid.ofRows
private theorem box18909_11_gram275_left_eq : splitChild? row18909Orientation.signs box18909_11_gram275_run0 0 0 1 9 (97733190932042) false = box18909_11_gram275_left := by decide +kernel

private def box18909_11_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram275_run0 0 0 1 9 (97733190932042) true).map Grid.toRows)
private def box18909_11_gram275_right : Option (Grid 12) := box18909_11_gram275_rightRows.map Grid.ofRows
private theorem box18909_11_gram275_right_eq : splitChild? row18909Orientation.signs box18909_11_gram275_run0 0 0 1 9 (97733190932042) true = box18909_11_gram275_right := by decide +kernel

private def box18909_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram275_left.bind (run row18909Orientation.signs 14 0x42966493925363924231639021303210925321536092539143919051))).map Grid.toRows)
private def box18909_11_gram276_run0 : Option (Grid 12) := box18909_11_gram276_run0Rows.map Grid.ofRows
private theorem box18909_11_gram276_run0_eq : (box18909_11_gram275_left.bind (run row18909Orientation.signs 14 0x42966493925363924231639021303210925321536092539143919051)) = box18909_11_gram276_run0 := by decide +kernel

private theorem box18909_11_gram276_run : box18909_11_gram275_left.bind (run row18909Orientation.signs 14 0x42966493925363924231639021303210925321536092539143919051) = box18909_11_gram276_run0 :=
  box18909_11_gram276_run0_eq

def box18909_11_gram276 : Tree 12 := .close 14 0x42966493925363924231639021303210925321536092539143919051
private theorem box18909_11_gram276_checked : box18909_11_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram275_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram276_run (by decide +kernel)

private def box18909_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram275_right.bind (run row18909Orientation.signs 25 0x9165619464536152653263913290924042966194649392536392905150414031639032909253609254915391439190519031))).map Grid.toRows)
private def box18909_11_gram277_run0 : Option (Grid 12) := box18909_11_gram277_run0Rows.map Grid.ofRows
private theorem box18909_11_gram277_run0_eq : (box18909_11_gram275_right.bind (run row18909Orientation.signs 25 0x9165619464536152653263913290924042966194649392536392905150414031639032909253609254915391439190519031)) = box18909_11_gram277_run0 := by decide +kernel

private theorem box18909_11_gram277_run : box18909_11_gram275_right.bind (run row18909Orientation.signs 25 0x9165619464536152653263913290924042966194649392536392905150414031639032909253609254915391439190519031) = box18909_11_gram277_run0 :=
  box18909_11_gram277_run0_eq

def box18909_11_gram277 : Tree 12 := .close 25 0x9165619464536152653263913290924042966194649392536392905150414031639032909253609254915391439190519031
private theorem box18909_11_gram277_checked : box18909_11_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram275_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram277_run (by decide +kernel)

def box18909_11_gram275 : Tree 12 := .split 2 0x92539051 1 9 (97733190932042) box18909_11_gram276 box18909_11_gram277
private theorem box18909_11_gram275_checked : box18909_11_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram273_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram275_run box18909_11_gram275_left_eq box18909_11_gram275_right_eq box18909_11_gram276_checked box18909_11_gram277_checked

def box18909_11_gram273 : Tree 12 := .split 2 0x42314391 5 9 (83129491485115) box18909_11_gram274 box18909_11_gram275
private theorem box18909_11_gram273_checked : box18909_11_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram265_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram273_run box18909_11_gram273_left_eq box18909_11_gram273_right_eq box18909_11_gram274_checked box18909_11_gram275_checked

def box18909_11_gram265 : Tree 12 := .split 2 0x43515491 3 9 (-48336613357175) box18909_11_gram266 box18909_11_gram273
private theorem box18909_11_gram265_checked : box18909_11_gram265.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram264_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram265_run box18909_11_gram265_left_eq box18909_11_gram265_right_eq box18909_11_gram266_checked box18909_11_gram273_checked

private def box18909_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram264_right.bind (run row18909Orientation.signs 32 0x21536052503140312130321065932153549153919351435190512130321091742153749154915391935163902130321091742153749121303210917421537491539191747491437190519831719491747491))).map Grid.toRows)
private def box18909_11_gram278_run0 : Option (Grid 12) := box18909_11_gram278_run0Rows.map Grid.ofRows
private theorem box18909_11_gram278_run0_eq : (box18909_11_gram264_right.bind (run row18909Orientation.signs 32 0x21536052503140312130321065932153549153919351435190512130321091742153749154915391935163902130321091742153749121303210917421537491539191747491437190519831719491747491)) = box18909_11_gram278_run0 := by decide +kernel

private def box18909_11_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram278_run0.bind (run row18909Orientation.signs 9 0x215360525031403121303210659321535491))).map Grid.toRows)
private def box18909_11_gram278_run32 : Option (Grid 12) := box18909_11_gram278_run32Rows.map Grid.ofRows
private theorem box18909_11_gram278_run32_eq : (box18909_11_gram278_run0.bind (run row18909Orientation.signs 9 0x215360525031403121303210659321535491)) = box18909_11_gram278_run32 := by decide +kernel

private theorem box18909_11_gram278_run : box18909_11_gram264_right.bind (run row18909Orientation.signs 41 0x21536052503140312130321065932153549153919351435190512130321091742153749154915391935163902130321091742153749121303210917421537491539191747491437190519831719491747491) = box18909_11_gram278_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x21536052503140312130321065932153549153919351435190512130321091742153749154915391935163902130321091742153749121303210917421537491539191747491437190519831719491747491 box18909_11_gram278_run0_eq (box18909_11_gram278_run32_eq)

private def box18909_11_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram278_run32 0 0 3 9 (-48031316602099) false).map Grid.toRows)
private def box18909_11_gram278_left : Option (Grid 12) := box18909_11_gram278_leftRows.map Grid.ofRows
private theorem box18909_11_gram278_left_eq : splitChild? row18909Orientation.signs box18909_11_gram278_run32 0 0 3 9 (-48031316602099) false = box18909_11_gram278_left := by decide +kernel

private def box18909_11_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram278_run32 0 0 3 9 (-48031316602099) true).map Grid.toRows)
private def box18909_11_gram278_right : Option (Grid 12) := box18909_11_gram278_rightRows.map Grid.ofRows
private theorem box18909_11_gram278_right_eq : splitChild? row18909Orientation.signs box18909_11_gram278_run32 0 0 3 9 (-48031316602099) true = box18909_11_gram278_right := by decide +kernel

private def box18909_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram278_left.bind (run row18909Orientation.signs 19 0x5420429664539253425365326391503140316390321061946593215354915391439190519531))).map Grid.toRows)
private def box18909_11_gram279_run0 : Option (Grid 12) := box18909_11_gram279_run0Rows.map Grid.ofRows
private theorem box18909_11_gram279_run0_eq : (box18909_11_gram278_left.bind (run row18909Orientation.signs 19 0x5420429664539253425365326391503140316390321061946593215354915391439190519531)) = box18909_11_gram279_run0 := by decide +kernel

private theorem box18909_11_gram279_run : box18909_11_gram278_left.bind (run row18909Orientation.signs 19 0x5420429664539253425365326391503140316390321061946593215354915391439190519531) = box18909_11_gram279_run0 :=
  box18909_11_gram279_run0_eq

def box18909_11_gram279 : Tree 12 := .close 19 0x5420429664539253425365326391503140316390321061946593215354915391439190519531
private theorem box18909_11_gram279_checked : box18909_11_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram278_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram279_run (by decide +kernel)

private def box18909_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram278_right.bind (run row18909Orientation.signs 32 0x91656194659395636453615265326391639032106194645321536092653263916390213032106194659392532153609221303210649892532153869098402130321080932153609240319840213032109253215353914391903121303210))).map Grid.toRows)
private def box18909_11_gram280_run0 : Option (Grid 12) := box18909_11_gram280_run0Rows.map Grid.ofRows
private theorem box18909_11_gram280_run0_eq : (box18909_11_gram278_right.bind (run row18909Orientation.signs 32 0x91656194659395636453615265326391639032106194645321536092653263916390213032106194659392532153609221303210649892532153869098402130321080932153609240319840213032109253215353914391903121303210)) = box18909_11_gram280_run0 := by decide +kernel

private def box18909_11_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram280_run0.bind (run row18909Orientation.signs 15 0x916561946593956364536152653263916390321061946453215360926532))).map Grid.toRows)
private def box18909_11_gram280_run32 : Option (Grid 12) := box18909_11_gram280_run32Rows.map Grid.ofRows
private theorem box18909_11_gram280_run32_eq : (box18909_11_gram280_run0.bind (run row18909Orientation.signs 15 0x916561946593956364536152653263916390321061946453215360926532)) = box18909_11_gram280_run32 := by decide +kernel

private theorem box18909_11_gram280_run : box18909_11_gram278_right.bind (run row18909Orientation.signs 47 0x91656194659395636453615265326391639032106194645321536092653263916390213032106194659392532153609221303210649892532153869098402130321080932153609240319840213032109253215353914391903121303210) = box18909_11_gram280_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x91656194659395636453615265326391639032106194645321536092653263916390213032106194659392532153609221303210649892532153869098402130321080932153609240319840213032109253215353914391903121303210 box18909_11_gram280_run0_eq (box18909_11_gram280_run32_eq)

def box18909_11_gram280 : Tree 12 := .close 47 0x91656194659395636453615265326391639032106194645321536092653263916390213032106194659392532153609221303210649892532153869098402130321080932153609240319840213032109253215353914391903121303210
private theorem box18909_11_gram280_checked : box18909_11_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram278_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram280_run (by decide +kernel)

def box18909_11_gram278 : Tree 12 := .split 41 0x21536052503140312130321065932153549153919351435190512130321091742153749154915391935163902130321091742153749121303210917421537491539191747491437190519831719491747491 3 9 (-48031316602099) box18909_11_gram279 box18909_11_gram280
private theorem box18909_11_gram278_checked : box18909_11_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram264_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram278_run box18909_11_gram278_left_eq box18909_11_gram278_right_eq box18909_11_gram279_checked box18909_11_gram280_checked

def box18909_11_gram264 : Tree 12 := .split 0 0x0 1 9 (110935384636172) box18909_11_gram265 box18909_11_gram278
theorem box18909_11_gram264_checked : box18909_11_gram264.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram263_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram264_run box18909_11_gram264_left_eq box18909_11_gram264_right_eq box18909_11_gram265_checked box18909_11_gram278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
