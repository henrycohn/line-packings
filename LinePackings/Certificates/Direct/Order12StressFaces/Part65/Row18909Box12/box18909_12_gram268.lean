module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_12_gram268_run : box18909_12_gram267_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram267_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram267_left

private def box18909_12_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram267_left 0 0 1 9 (111019039492110) false).map Grid.toRows)
private def box18909_12_gram268_left : Option (Grid 12) := box18909_12_gram268_leftRows.map Grid.ofRows
private theorem box18909_12_gram268_left_eq : splitChild? row18909Orientation.signs box18909_12_gram267_left 0 0 1 9 (111019039492110) false = box18909_12_gram268_left := by decide +kernel

private def box18909_12_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram267_left 0 0 1 9 (111019039492110) true).map Grid.toRows)
private def box18909_12_gram268_right : Option (Grid 12) := box18909_12_gram268_rightRows.map Grid.ofRows
private theorem box18909_12_gram268_right_eq : splitChild? row18909Orientation.signs box18909_12_gram267_left 0 0 1 9 (111019039492110) true = box18909_12_gram268_right := by decide +kernel

private def box18909_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram268_left.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_12_gram269_run0 : Option (Grid 12) := box18909_12_gram269_run0Rows.map Grid.ofRows
private theorem box18909_12_gram269_run0_eq : (box18909_12_gram268_left.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_12_gram269_run0 := by decide +kernel

private theorem box18909_12_gram269_run : box18909_12_gram268_left.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_12_gram269_run0 :=
  box18909_12_gram269_run0_eq

private def box18909_12_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram269_run0 0 0 3 9 (-49338460039981) false).map Grid.toRows)
private def box18909_12_gram269_left : Option (Grid 12) := box18909_12_gram269_leftRows.map Grid.ofRows
private theorem box18909_12_gram269_left_eq : splitChild? row18909Orientation.signs box18909_12_gram269_run0 0 0 3 9 (-49338460039981) false = box18909_12_gram269_left := by decide +kernel

private def box18909_12_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram269_run0 0 0 3 9 (-49338460039981) true).map Grid.toRows)
private def box18909_12_gram269_right : Option (Grid 12) := box18909_12_gram269_rightRows.map Grid.ofRows
private theorem box18909_12_gram269_right_eq : splitChild? row18909Orientation.signs box18909_12_gram269_run0 0 0 3 9 (-49338460039981) true = box18909_12_gram269_right := by decide +kernel

private def box18909_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram269_left.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_12_gram270_run0 : Option (Grid 12) := box18909_12_gram270_run0Rows.map Grid.ofRows
private theorem box18909_12_gram270_run0_eq : (box18909_12_gram269_left.bind (run row18909Orientation.signs 1 0x6390)) = box18909_12_gram270_run0 := by decide +kernel

private theorem box18909_12_gram270_run : box18909_12_gram269_left.bind (run row18909Orientation.signs 1 0x6390) = box18909_12_gram270_run0 :=
  box18909_12_gram270_run0_eq

private def box18909_12_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram270_run0 0 0 5 9 (84256902250227) false).map Grid.toRows)
private def box18909_12_gram270_left : Option (Grid 12) := box18909_12_gram270_leftRows.map Grid.ofRows
private theorem box18909_12_gram270_left_eq : splitChild? row18909Orientation.signs box18909_12_gram270_run0 0 0 5 9 (84256902250227) false = box18909_12_gram270_left := by decide +kernel

private def box18909_12_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram270_run0 0 0 5 9 (84256902250227) true).map Grid.toRows)
private def box18909_12_gram270_right : Option (Grid 12) := box18909_12_gram270_rightRows.map Grid.ofRows
private theorem box18909_12_gram270_right_eq : splitChild? row18909Orientation.signs box18909_12_gram270_run0 0 0 5 9 (84256902250227) true = box18909_12_gram270_right := by decide +kernel

private def box18909_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram270_left.bind (run row18909Orientation.signs 7 0x6593639060926395925353919051))).map Grid.toRows)
private def box18909_12_gram271_run0 : Option (Grid 12) := box18909_12_gram271_run0Rows.map Grid.ofRows
private theorem box18909_12_gram271_run0_eq : (box18909_12_gram270_left.bind (run row18909Orientation.signs 7 0x6593639060926395925353919051)) = box18909_12_gram271_run0 := by decide +kernel

private theorem box18909_12_gram271_run : box18909_12_gram270_left.bind (run row18909Orientation.signs 7 0x6593639060926395925353919051) = box18909_12_gram271_run0 :=
  box18909_12_gram271_run0_eq

private def box18909_12_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram271_run0 0 0 1 9 (98045337343994) false).map Grid.toRows)
private def box18909_12_gram271_left : Option (Grid 12) := box18909_12_gram271_leftRows.map Grid.ofRows
private theorem box18909_12_gram271_left_eq : splitChild? row18909Orientation.signs box18909_12_gram271_run0 0 0 1 9 (98045337343994) false = box18909_12_gram271_left := by decide +kernel

private def box18909_12_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram271_run0 0 0 1 9 (98045337343994) true).map Grid.toRows)
private def box18909_12_gram271_right : Option (Grid 12) := box18909_12_gram271_rightRows.map Grid.ofRows
private theorem box18909_12_gram271_right_eq : splitChild? row18909Orientation.signs box18909_12_gram271_run0 0 0 1 9 (98045337343994) true = box18909_12_gram271_right := by decide +kernel

private def box18909_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram271_left.bind (run row18909Orientation.signs 15 0x312021966195659461946453925361526532639161946493549153914391))).map Grid.toRows)
private def box18909_12_gram272_run0 : Option (Grid 12) := box18909_12_gram272_run0Rows.map Grid.ofRows
private theorem box18909_12_gram272_run0_eq : (box18909_12_gram271_left.bind (run row18909Orientation.signs 15 0x312021966195659461946453925361526532639161946493549153914391)) = box18909_12_gram272_run0 := by decide +kernel

private theorem box18909_12_gram272_run : box18909_12_gram271_left.bind (run row18909Orientation.signs 15 0x312021966195659461946453925361526532639161946493549153914391) = box18909_12_gram272_run0 :=
  box18909_12_gram272_run0_eq

def box18909_12_gram272 : Tree 12 := .close 15 0x312021966195659461946453925361526532639161946493549153914391
private theorem box18909_12_gram272_checked : box18909_12_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram271_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram272_run (by decide +kernel)

private def box18909_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram271_right.bind (run row18909Orientation.signs 12 0x916565946194645361526532639161946453549153914391))).map Grid.toRows)
private def box18909_12_gram273_run0 : Option (Grid 12) := box18909_12_gram273_run0Rows.map Grid.ofRows
private theorem box18909_12_gram273_run0_eq : (box18909_12_gram271_right.bind (run row18909Orientation.signs 12 0x916565946194645361526532639161946453549153914391)) = box18909_12_gram273_run0 := by decide +kernel

private theorem box18909_12_gram273_run : box18909_12_gram271_right.bind (run row18909Orientation.signs 12 0x916565946194645361526532639161946453549153914391) = box18909_12_gram273_run0 :=
  box18909_12_gram273_run0_eq

def box18909_12_gram273 : Tree 12 := .close 12 0x916565946194645361526532639161946453549153914391
private theorem box18909_12_gram273_checked : box18909_12_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram271_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram273_run (by decide +kernel)

def box18909_12_gram271 : Tree 12 := .split 7 0x6593639060926395925353919051 1 9 (98045337343994) box18909_12_gram272 box18909_12_gram273
private theorem box18909_12_gram271_checked : box18909_12_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram270_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram271_run box18909_12_gram271_left_eq box18909_12_gram271_right_eq box18909_12_gram272_checked box18909_12_gram273_checked

private def box18909_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram270_right.bind (run row18909Orientation.signs 2 0x63956593))).map Grid.toRows)
private def box18909_12_gram274_run0 : Option (Grid 12) := box18909_12_gram274_run0Rows.map Grid.ofRows
private theorem box18909_12_gram274_run0_eq : (box18909_12_gram270_right.bind (run row18909Orientation.signs 2 0x63956593)) = box18909_12_gram274_run0 := by decide +kernel

private theorem box18909_12_gram274_run : box18909_12_gram270_right.bind (run row18909Orientation.signs 2 0x63956593) = box18909_12_gram274_run0 :=
  box18909_12_gram274_run0_eq

private def box18909_12_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram274_run0 0 0 1 9 (98045337343994) false).map Grid.toRows)
private def box18909_12_gram274_left : Option (Grid 12) := box18909_12_gram274_leftRows.map Grid.ofRows
private theorem box18909_12_gram274_left_eq : splitChild? row18909Orientation.signs box18909_12_gram274_run0 0 0 1 9 (98045337343994) false = box18909_12_gram274_left := by decide +kernel

private def box18909_12_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram274_run0 0 0 1 9 (98045337343994) true).map Grid.toRows)
private def box18909_12_gram274_right : Option (Grid 12) := box18909_12_gram274_rightRows.map Grid.ofRows
private theorem box18909_12_gram274_right_eq : splitChild? row18909Orientation.signs box18909_12_gram274_run0 0 0 1 9 (98045337343994) true = box18909_12_gram274_right := by decide +kernel

private def box18909_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram274_left.bind (run row18909Orientation.signs 32 0x542121303210429621966195619464539253653263912130321021966194645361526532639161946453653263916194645365326390329021306395925360529051534142315021329021303210925321535491539143919051))).map Grid.toRows)
private def box18909_12_gram275_run0 : Option (Grid 12) := box18909_12_gram275_run0Rows.map Grid.ofRows
private theorem box18909_12_gram275_run0_eq : (box18909_12_gram274_left.bind (run row18909Orientation.signs 32 0x542121303210429621966195619464539253653263912130321021966194645361526532639161946453653263916194645365326390329021306395925360529051534142315021329021303210925321535491539143919051)) = box18909_12_gram275_run0 := by decide +kernel

private def box18909_12_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram275_run0.bind (run row18909Orientation.signs 13 0x5421213032104296219661956194645392536532639121303210))).map Grid.toRows)
private def box18909_12_gram275_run32 : Option (Grid 12) := box18909_12_gram275_run32Rows.map Grid.ofRows
private theorem box18909_12_gram275_run32_eq : (box18909_12_gram275_run0.bind (run row18909Orientation.signs 13 0x5421213032104296219661956194645392536532639121303210)) = box18909_12_gram275_run32 := by decide +kernel

private theorem box18909_12_gram275_run : box18909_12_gram274_left.bind (run row18909Orientation.signs 45 0x542121303210429621966195619464539253653263912130321021966194645361526532639161946453653263916194645365326390329021306395925360529051534142315021329021303210925321535491539143919051) = box18909_12_gram275_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x542121303210429621966195619464539253653263912130321021966194645361526532639161946453653263916194645365326390329021306395925360529051534142315021329021303210925321535491539143919051 box18909_12_gram275_run0_eq (box18909_12_gram275_run32_eq)

def box18909_12_gram275 : Tree 12 := .close 45 0x542121303210429621966195619464539253653263912130321021966194645361526532639161946453653263916194645365326390329021306395925360529051534142315021329021303210925321535491539143919051
private theorem box18909_12_gram275_checked : box18909_12_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram274_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram275_run (by decide +kernel)

private def box18909_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram274_right.bind (run row18909Orientation.signs 32 0x216565946194219492636453925342536392615265326391639032909240213042966194645392534253605265326391435190515031403163903290619464539253653254915391439190519031))).map Grid.toRows)
private def box18909_12_gram276_run0 : Option (Grid 12) := box18909_12_gram276_run0Rows.map Grid.ofRows
private theorem box18909_12_gram276_run0_eq : (box18909_12_gram274_right.bind (run row18909Orientation.signs 32 0x216565946194219492636453925342536392615265326391639032909240213042966194645392534253605265326391435190515031403163903290619464539253653254915391439190519031)) = box18909_12_gram276_run0 := by decide +kernel

private def box18909_12_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram276_run0.bind (run row18909Orientation.signs 7 0x2165659461942194926364539253))).map Grid.toRows)
private def box18909_12_gram276_run32 : Option (Grid 12) := box18909_12_gram276_run32Rows.map Grid.ofRows
private theorem box18909_12_gram276_run32_eq : (box18909_12_gram276_run0.bind (run row18909Orientation.signs 7 0x2165659461942194926364539253)) = box18909_12_gram276_run32 := by decide +kernel

private theorem box18909_12_gram276_run : box18909_12_gram274_right.bind (run row18909Orientation.signs 39 0x216565946194219492636453925342536392615265326391639032909240213042966194645392534253605265326391435190515031403163903290619464539253653254915391439190519031) = box18909_12_gram276_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x216565946194219492636453925342536392615265326391639032909240213042966194645392534253605265326391435190515031403163903290619464539253653254915391439190519031 box18909_12_gram276_run0_eq (box18909_12_gram276_run32_eq)

def box18909_12_gram276 : Tree 12 := .close 39 0x216565946194219492636453925342536392615265326391639032909240213042966194645392534253605265326391435190515031403163903290619464539253653254915391439190519031
private theorem box18909_12_gram276_checked : box18909_12_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram274_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram276_run (by decide +kernel)

def box18909_12_gram274 : Tree 12 := .split 2 0x63956593 1 9 (98045337343994) box18909_12_gram275 box18909_12_gram276
private theorem box18909_12_gram274_checked : box18909_12_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram270_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram274_run box18909_12_gram274_left_eq box18909_12_gram274_right_eq box18909_12_gram275_checked box18909_12_gram276_checked

def box18909_12_gram270 : Tree 12 := .split 1 0x6390 5 9 (84256902250227) box18909_12_gram271 box18909_12_gram274
private theorem box18909_12_gram270_checked : box18909_12_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram269_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram270_run box18909_12_gram270_left_eq box18909_12_gram270_right_eq box18909_12_gram271_checked box18909_12_gram274_checked

private def box18909_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram269_right.bind (run row18909Orientation.signs 2 0x42314391))).map Grid.toRows)
private def box18909_12_gram277_run0 : Option (Grid 12) := box18909_12_gram277_run0Rows.map Grid.ofRows
private theorem box18909_12_gram277_run0_eq : (box18909_12_gram269_right.bind (run row18909Orientation.signs 2 0x42314391)) = box18909_12_gram277_run0 := by decide +kernel

private theorem box18909_12_gram277_run : box18909_12_gram269_right.bind (run row18909Orientation.signs 2 0x42314391) = box18909_12_gram277_run0 :=
  box18909_12_gram277_run0_eq

private def box18909_12_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram277_run0 0 0 5 9 (84256902250227) false).map Grid.toRows)
private def box18909_12_gram277_left : Option (Grid 12) := box18909_12_gram277_leftRows.map Grid.ofRows
private theorem box18909_12_gram277_left_eq : splitChild? row18909Orientation.signs box18909_12_gram277_run0 0 0 5 9 (84256902250227) false = box18909_12_gram277_left := by decide +kernel

private def box18909_12_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram277_run0 0 0 5 9 (84256902250227) true).map Grid.toRows)
private def box18909_12_gram277_right : Option (Grid 12) := box18909_12_gram277_rightRows.map Grid.ofRows
private theorem box18909_12_gram277_right_eq : splitChild? row18909Orientation.signs box18909_12_gram277_run0 0 0 5 9 (84256902250227) true = box18909_12_gram277_right := by decide +kernel

private def box18909_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram277_left.bind (run row18909Orientation.signs 32 0x924142314321213032104296219661946453925363926152653263912130321061942194645392536392653263914231213032104296619421946453653263914296619464536532639161946593649363926390609292535491))).map Grid.toRows)
private def box18909_12_gram278_run0 : Option (Grid 12) := box18909_12_gram278_run0Rows.map Grid.ofRows
private theorem box18909_12_gram278_run0_eq : (box18909_12_gram277_left.bind (run row18909Orientation.signs 32 0x924142314321213032104296219661946453925363926152653263912130321061942194645392536392653263914231213032104296619421946453653263914296619464536532639161946593649363926390609292535491)) = box18909_12_gram278_run0 := by decide +kernel

private def box18909_12_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram278_run0.bind (run row18909Orientation.signs 13 0x9241423143212130321042962196619464539253639261526532))).map Grid.toRows)
private def box18909_12_gram278_run32 : Option (Grid 12) := box18909_12_gram278_run32Rows.map Grid.ofRows
private theorem box18909_12_gram278_run32_eq : (box18909_12_gram278_run0.bind (run row18909Orientation.signs 13 0x9241423143212130321042962196619464539253639261526532)) = box18909_12_gram278_run32 := by decide +kernel

private theorem box18909_12_gram278_run : box18909_12_gram277_left.bind (run row18909Orientation.signs 45 0x924142314321213032104296219661946453925363926152653263912130321061942194645392536392653263914231213032104296619421946453653263914296619464536532639161946593649363926390609292535491) = box18909_12_gram278_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x924142314321213032104296219661946453925363926152653263912130321061942194645392536392653263914231213032104296619421946453653263914296619464536532639161946593649363926390609292535491 box18909_12_gram278_run0_eq (box18909_12_gram278_run32_eq)

def box18909_12_gram278 : Tree 12 := .close 45 0x924142314321213032104296219661946453925363926152653263912130321061942194645392536392653263914231213032104296619421946453653263914296619464536532639161946593649363926390609292535491
private theorem box18909_12_gram278_checked : box18909_12_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram277_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram278_run (by decide +kernel)

private def box18909_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram277_right.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_12_gram279_run0 : Option (Grid 12) := box18909_12_gram279_run0Rows.map Grid.ofRows
private theorem box18909_12_gram279_run0_eq : (box18909_12_gram277_right.bind (run row18909Orientation.signs 1 0x9253)) = box18909_12_gram279_run0 := by decide +kernel

private theorem box18909_12_gram279_run : box18909_12_gram277_right.bind (run row18909Orientation.signs 1 0x9253) = box18909_12_gram279_run0 :=
  box18909_12_gram279_run0_eq

private def box18909_12_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram279_run0 0 0 1 9 (98045337343994) false).map Grid.toRows)
private def box18909_12_gram279_left : Option (Grid 12) := box18909_12_gram279_leftRows.map Grid.ofRows
private theorem box18909_12_gram279_left_eq : splitChild? row18909Orientation.signs box18909_12_gram279_run0 0 0 1 9 (98045337343994) false = box18909_12_gram279_left := by decide +kernel

private def box18909_12_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram279_run0 0 0 1 9 (98045337343994) true).map Grid.toRows)
private def box18909_12_gram279_right : Option (Grid 12) := box18909_12_gram279_rightRows.map Grid.ofRows
private theorem box18909_12_gram279_right_eq : splitChild? row18909Orientation.signs box18909_12_gram279_run0 0 0 1 9 (98045337343994) true = box18909_12_gram279_right := by decide +kernel

private def box18909_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram279_left.bind (run row18909Orientation.signs 17 0x43212130321042962196619464936193639263902130321092532153539143919031))).map Grid.toRows)
private def box18909_12_gram280_run0 : Option (Grid 12) := box18909_12_gram280_run0Rows.map Grid.ofRows
private theorem box18909_12_gram280_run0_eq : (box18909_12_gram279_left.bind (run row18909Orientation.signs 17 0x43212130321042962196619464936193639263902130321092532153539143919031)) = box18909_12_gram280_run0 := by decide +kernel

private theorem box18909_12_gram280_run : box18909_12_gram279_left.bind (run row18909Orientation.signs 17 0x43212130321042962196619464936193639263902130321092532153539143919031) = box18909_12_gram280_run0 :=
  box18909_12_gram280_run0_eq

def box18909_12_gram280 : Tree 12 := .close 17 0x43212130321042962196619464936193639263902130321092532153539143919031
private theorem box18909_12_gram280_checked : box18909_12_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram279_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram280_run (by decide +kernel)

private def box18909_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram279_right.bind (run row18909Orientation.signs 29 0x43212130321042962196619464539253639261526532639163903290619465936493925360929051504140316390609254915391439190519031))).map Grid.toRows)
private def box18909_12_gram281_run0 : Option (Grid 12) := box18909_12_gram281_run0Rows.map Grid.ofRows
private theorem box18909_12_gram281_run0_eq : (box18909_12_gram279_right.bind (run row18909Orientation.signs 29 0x43212130321042962196619464539253639261526532639163903290619465936493925360929051504140316390609254915391439190519031)) = box18909_12_gram281_run0 := by decide +kernel

private theorem box18909_12_gram281_run : box18909_12_gram279_right.bind (run row18909Orientation.signs 29 0x43212130321042962196619464539253639261526532639163903290619465936493925360929051504140316390609254915391439190519031) = box18909_12_gram281_run0 :=
  box18909_12_gram281_run0_eq

def box18909_12_gram281 : Tree 12 := .close 29 0x43212130321042962196619464539253639261526532639163903290619465936493925360929051504140316390609254915391439190519031
private theorem box18909_12_gram281_checked : box18909_12_gram281.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram279_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram281_run (by decide +kernel)

def box18909_12_gram279 : Tree 12 := .split 1 0x9253 1 9 (98045337343994) box18909_12_gram280 box18909_12_gram281
private theorem box18909_12_gram279_checked : box18909_12_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram277_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram279_run box18909_12_gram279_left_eq box18909_12_gram279_right_eq box18909_12_gram280_checked box18909_12_gram281_checked

def box18909_12_gram277 : Tree 12 := .split 2 0x42314391 5 9 (84256902250227) box18909_12_gram278 box18909_12_gram279
private theorem box18909_12_gram277_checked : box18909_12_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram269_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram277_run box18909_12_gram277_left_eq box18909_12_gram277_right_eq box18909_12_gram278_checked box18909_12_gram279_checked

def box18909_12_gram269 : Tree 12 := .split 3 0x435154919051 3 9 (-49338460039981) box18909_12_gram270 box18909_12_gram277
private theorem box18909_12_gram269_checked : box18909_12_gram269.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram268_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram269_run box18909_12_gram269_left_eq box18909_12_gram269_right_eq box18909_12_gram270_checked box18909_12_gram277_checked

private def box18909_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram268_right.bind (run row18909Orientation.signs 30 0x215361949174659374915491539143519051639021303210917460527491935190515031917421537491539191747491437165947194917474915491))).map Grid.toRows)
private def box18909_12_gram282_run0 : Option (Grid 12) := box18909_12_gram282_run0Rows.map Grid.ofRows
private theorem box18909_12_gram282_run0_eq : (box18909_12_gram268_right.bind (run row18909Orientation.signs 30 0x215361949174659374915491539143519051639021303210917460527491935190515031917421537491539191747491437165947194917474915491)) = box18909_12_gram282_run0 := by decide +kernel

private theorem box18909_12_gram282_run : box18909_12_gram268_right.bind (run row18909Orientation.signs 30 0x215361949174659374915491539143519051639021303210917460527491935190515031917421537491539191747491437165947194917474915491) = box18909_12_gram282_run0 :=
  box18909_12_gram282_run0_eq

private def box18909_12_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram282_run0 0 0 3 9 (-48621605574358) false).map Grid.toRows)
private def box18909_12_gram282_left : Option (Grid 12) := box18909_12_gram282_leftRows.map Grid.ofRows
private theorem box18909_12_gram282_left_eq : splitChild? row18909Orientation.signs box18909_12_gram282_run0 0 0 3 9 (-48621605574358) false = box18909_12_gram282_left := by decide +kernel

private def box18909_12_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram282_run0 0 0 3 9 (-48621605574358) true).map Grid.toRows)
private def box18909_12_gram282_right : Option (Grid 12) := box18909_12_gram282_rightRows.map Grid.ofRows
private theorem box18909_12_gram282_right_eq : splitChild? row18909Orientation.signs box18909_12_gram282_run0 0 0 3 9 (-48621605574358) true = box18909_12_gram282_right := by decide +kernel

private def box18909_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram282_left.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365326391539143913210))).map Grid.toRows)
private def box18909_12_gram283_run0 : Option (Grid 12) := box18909_12_gram283_run0Rows.map Grid.ofRows
private theorem box18909_12_gram283_run0_eq : (box18909_12_gram282_left.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365326391539143913210)) = box18909_12_gram283_run0 := by decide +kernel

private theorem box18909_12_gram283_run : box18909_12_gram282_left.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365326391539143913210) = box18909_12_gram283_run0 :=
  box18909_12_gram283_run0_eq

def box18909_12_gram283 : Tree 12 := .close 12 0x504250314031429664539253425365326391539143913210
private theorem box18909_12_gram283_checked : box18909_12_gram283.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram282_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram283_run (by decide +kernel)

private def box18909_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram282_right.bind (run row18909Orientation.signs 29 0x61959165619465936453615265326391321061946453215365326391213032106194659364932153639021303210215360525031539143919031))).map Grid.toRows)
private def box18909_12_gram284_run0 : Option (Grid 12) := box18909_12_gram284_run0Rows.map Grid.ofRows
private theorem box18909_12_gram284_run0_eq : (box18909_12_gram282_right.bind (run row18909Orientation.signs 29 0x61959165619465936453615265326391321061946453215365326391213032106194659364932153639021303210215360525031539143919031)) = box18909_12_gram284_run0 := by decide +kernel

private theorem box18909_12_gram284_run : box18909_12_gram282_right.bind (run row18909Orientation.signs 29 0x61959165619465936453615265326391321061946453215365326391213032106194659364932153639021303210215360525031539143919031) = box18909_12_gram284_run0 :=
  box18909_12_gram284_run0_eq

def box18909_12_gram284 : Tree 12 := .close 29 0x61959165619465936453615265326391321061946453215365326391213032106194659364932153639021303210215360525031539143919031
private theorem box18909_12_gram284_checked : box18909_12_gram284.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram282_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram284_run (by decide +kernel)

def box18909_12_gram282 : Tree 12 := .split 30 0x215361949174659374915491539143519051639021303210917460527491935190515031917421537491539191747491437165947194917474915491 3 9 (-48621605574358) box18909_12_gram283 box18909_12_gram284
private theorem box18909_12_gram282_checked : box18909_12_gram282.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram268_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram282_run box18909_12_gram282_left_eq box18909_12_gram282_right_eq box18909_12_gram283_checked box18909_12_gram284_checked

def box18909_12_gram268 : Tree 12 := .split 0 0x0 1 9 (111019039492110) box18909_12_gram269 box18909_12_gram282
theorem box18909_12_gram268_checked : box18909_12_gram268.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram267_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram268_run box18909_12_gram268_left_eq box18909_12_gram268_right_eq box18909_12_gram269_checked box18909_12_gram282_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
