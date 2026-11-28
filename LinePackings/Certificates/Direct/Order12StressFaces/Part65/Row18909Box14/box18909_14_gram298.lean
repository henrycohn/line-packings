module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram297_left.bind (run row18909Orientation.signs 8 0x91747495754154919174749575415491))).map Grid.toRows)
private def box18909_14_gram298_run0 : Option (Grid 12) := box18909_14_gram298_run0Rows.map Grid.ofRows
private theorem box18909_14_gram298_run0_eq : (box18909_14_gram297_left.bind (run row18909Orientation.signs 8 0x91747495754154919174749575415491)) = box18909_14_gram298_run0 := by decide +kernel

private theorem box18909_14_gram298_run : box18909_14_gram297_left.bind (run row18909Orientation.signs 8 0x91747495754154919174749575415491) = box18909_14_gram298_run0 :=
  box18909_14_gram298_run0_eq

private def box18909_14_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram298_run0 0 0 1 9 (111147880147595) false).map Grid.toRows)
private def box18909_14_gram298_left : Option (Grid 12) := box18909_14_gram298_leftRows.map Grid.ofRows
private theorem box18909_14_gram298_left_eq : splitChild? row18909Orientation.signs box18909_14_gram298_run0 0 0 1 9 (111147880147595) false = box18909_14_gram298_left := by decide +kernel

private def box18909_14_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram298_run0 0 0 1 9 (111147880147595) true).map Grid.toRows)
private def box18909_14_gram298_right : Option (Grid 12) := box18909_14_gram298_rightRows.map Grid.ofRows
private theorem box18909_14_gram298_right_eq : splitChild? row18909Orientation.signs box18909_14_gram298_run0 0 0 1 9 (111147880147595) true = box18909_14_gram298_right := by decide +kernel

private def box18909_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram298_left.bind (run row18909Orientation.signs 2 0x43519051))).map Grid.toRows)
private def box18909_14_gram299_run0 : Option (Grid 12) := box18909_14_gram299_run0Rows.map Grid.ofRows
private theorem box18909_14_gram299_run0_eq : (box18909_14_gram298_left.bind (run row18909Orientation.signs 2 0x43519051)) = box18909_14_gram299_run0 := by decide +kernel

private theorem box18909_14_gram299_run : box18909_14_gram298_left.bind (run row18909Orientation.signs 2 0x43519051) = box18909_14_gram299_run0 :=
  box18909_14_gram299_run0_eq

private def box18909_14_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram299_run0 0 0 3 9 (-51347244694185) false).map Grid.toRows)
private def box18909_14_gram299_left : Option (Grid 12) := box18909_14_gram299_leftRows.map Grid.ofRows
private theorem box18909_14_gram299_left_eq : splitChild? row18909Orientation.signs box18909_14_gram299_run0 0 0 3 9 (-51347244694185) false = box18909_14_gram299_left := by decide +kernel

private def box18909_14_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram299_run0 0 0 3 9 (-51347244694185) true).map Grid.toRows)
private def box18909_14_gram299_right : Option (Grid 12) := box18909_14_gram299_rightRows.map Grid.ofRows
private theorem box18909_14_gram299_right_eq : splitChild? row18909Orientation.signs box18909_14_gram299_run0 0 0 3 9 (-51347244694185) true = box18909_14_gram299_right := by decide +kernel

private def box18909_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram299_left.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_14_gram300_run0 : Option (Grid 12) := box18909_14_gram300_run0Rows.map Grid.ofRows
private theorem box18909_14_gram300_run0_eq : (box18909_14_gram299_left.bind (run row18909Orientation.signs 1 0x6390)) = box18909_14_gram300_run0 := by decide +kernel

private theorem box18909_14_gram300_run : box18909_14_gram299_left.bind (run row18909Orientation.signs 1 0x6390) = box18909_14_gram300_run0 :=
  box18909_14_gram300_run0_eq

private def box18909_14_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram300_run0 0 0 5 9 (86603111182232) false).map Grid.toRows)
private def box18909_14_gram300_left : Option (Grid 12) := box18909_14_gram300_leftRows.map Grid.ofRows
private theorem box18909_14_gram300_left_eq : splitChild? row18909Orientation.signs box18909_14_gram300_run0 0 0 5 9 (86603111182232) false = box18909_14_gram300_left := by decide +kernel

private def box18909_14_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram300_run0 0 0 5 9 (86603111182232) true).map Grid.toRows)
private def box18909_14_gram300_right : Option (Grid 12) := box18909_14_gram300_rightRows.map Grid.ofRows
private theorem box18909_14_gram300_right_eq : splitChild? row18909Orientation.signs box18909_14_gram300_run0 0 0 5 9 (86603111182232) true = box18909_14_gram300_right := by decide +kernel

private def box18909_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram300_left.bind (run row18909Orientation.signs 9 0x659363902153605250316395659353919051))).map Grid.toRows)
private def box18909_14_gram301_run0 : Option (Grid 12) := box18909_14_gram301_run0Rows.map Grid.ofRows
private theorem box18909_14_gram301_run0_eq : (box18909_14_gram300_left.bind (run row18909Orientation.signs 9 0x659363902153605250316395659353919051)) = box18909_14_gram301_run0 := by decide +kernel

private theorem box18909_14_gram301_run : box18909_14_gram300_left.bind (run row18909Orientation.signs 9 0x659363902153605250316395659353919051) = box18909_14_gram301_run0 :=
  box18909_14_gram301_run0_eq

private def box18909_14_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram301_run0 0 0 1 9 (98643403367010) false).map Grid.toRows)
private def box18909_14_gram301_left : Option (Grid 12) := box18909_14_gram301_leftRows.map Grid.ofRows
private theorem box18909_14_gram301_left_eq : splitChild? row18909Orientation.signs box18909_14_gram301_run0 0 0 1 9 (98643403367010) false = box18909_14_gram301_left := by decide +kernel

private def box18909_14_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram301_run0 0 0 1 9 (98643403367010) true).map Grid.toRows)
private def box18909_14_gram301_right : Option (Grid 12) := box18909_14_gram301_rightRows.map Grid.ofRows
private theorem box18909_14_gram301_right_eq : splitChild? row18909Orientation.signs box18909_14_gram301_run0 0 0 1 9 (98643403367010) true = box18909_14_gram301_right := by decide +kernel

private def box18909_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram301_left.bind (run row18909Orientation.signs 19 0x3120219661956194645392536152653263916390329061946453925365325491539143919051))).map Grid.toRows)
private def box18909_14_gram302_run0 : Option (Grid 12) := box18909_14_gram302_run0Rows.map Grid.ofRows
private theorem box18909_14_gram302_run0_eq : (box18909_14_gram301_left.bind (run row18909Orientation.signs 19 0x3120219661956194645392536152653263916390329061946453925365325491539143919051)) = box18909_14_gram302_run0 := by decide +kernel

private theorem box18909_14_gram302_run : box18909_14_gram301_left.bind (run row18909Orientation.signs 19 0x3120219661956194645392536152653263916390329061946453925365325491539143919051) = box18909_14_gram302_run0 :=
  box18909_14_gram302_run0_eq

def box18909_14_gram302 : Tree 12 := .close 19 0x3120219661956194645392536152653263916390329061946453925365325491539143919051
private theorem box18909_14_gram302_checked : box18909_14_gram302.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram301_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram302_run (by decide +kernel)

private def box18909_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram301_right.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365325491539143913210))).map Grid.toRows)
private def box18909_14_gram303_run0 : Option (Grid 12) := box18909_14_gram303_run0Rows.map Grid.ofRows
private theorem box18909_14_gram303_run0_eq : (box18909_14_gram301_right.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365325491539143913210)) = box18909_14_gram303_run0 := by decide +kernel

private theorem box18909_14_gram303_run : box18909_14_gram301_right.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365325491539143913210) = box18909_14_gram303_run0 :=
  box18909_14_gram303_run0_eq

def box18909_14_gram303 : Tree 12 := .close 12 0x504250314031429664539253425365325491539143913210
private theorem box18909_14_gram303_checked : box18909_14_gram303.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram301_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram303_run (by decide +kernel)

def box18909_14_gram301 : Tree 12 := .split 9 0x659363902153605250316395659353919051 1 9 (98643403367010) box18909_14_gram302 box18909_14_gram303
private theorem box18909_14_gram301_checked : box18909_14_gram301.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram300_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram301_run box18909_14_gram301_left_eq box18909_14_gram301_right_eq box18909_14_gram302_checked box18909_14_gram303_checked

private def box18909_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram300_right.bind (run row18909Orientation.signs 5 0x65326390639565939051))).map Grid.toRows)
private def box18909_14_gram304_run0 : Option (Grid 12) := box18909_14_gram304_run0Rows.map Grid.ofRows
private theorem box18909_14_gram304_run0_eq : (box18909_14_gram300_right.bind (run row18909Orientation.signs 5 0x65326390639565939051)) = box18909_14_gram304_run0 := by decide +kernel

private theorem box18909_14_gram304_run : box18909_14_gram300_right.bind (run row18909Orientation.signs 5 0x65326390639565939051) = box18909_14_gram304_run0 :=
  box18909_14_gram304_run0_eq

private def box18909_14_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram304_run0 0 0 1 9 (98643403367010) false).map Grid.toRows)
private def box18909_14_gram304_left : Option (Grid 12) := box18909_14_gram304_leftRows.map Grid.ofRows
private theorem box18909_14_gram304_left_eq : splitChild? row18909Orientation.signs box18909_14_gram304_run0 0 0 1 9 (98643403367010) false = box18909_14_gram304_left := by decide +kernel

private def box18909_14_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram304_run0 0 0 1 9 (98643403367010) true).map Grid.toRows)
private def box18909_14_gram304_right : Option (Grid 12) := box18909_14_gram304_rightRows.map Grid.ofRows
private theorem box18909_14_gram304_right_eq : splitChild? row18909Orientation.signs box18909_14_gram304_run0 0 0 1 9 (98643403367010) true = box18909_14_gram304_right := by decide +kernel

private def box18909_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram304_left.bind (run row18909Orientation.signs 32 0x653265916321213032102196639561956194645361526532639163903290619464539253605265326391905150316194645365325341639032906395925354915391439190519031))).map Grid.toRows)
private def box18909_14_gram305_run0 : Option (Grid 12) := box18909_14_gram305_run0Rows.map Grid.ofRows
private theorem box18909_14_gram305_run0_eq : (box18909_14_gram304_left.bind (run row18909Orientation.signs 32 0x653265916321213032102196639561956194645361526532639163903290619464539253605265326391905150316194645365325341639032906395925354915391439190519031)) = box18909_14_gram305_run0 := by decide +kernel

private def box18909_14_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram305_run0.bind (run row18909Orientation.signs 4 0x6532659163212130))).map Grid.toRows)
private def box18909_14_gram305_run32 : Option (Grid 12) := box18909_14_gram305_run32Rows.map Grid.ofRows
private theorem box18909_14_gram305_run32_eq : (box18909_14_gram305_run0.bind (run row18909Orientation.signs 4 0x6532659163212130)) = box18909_14_gram305_run32 := by decide +kernel

private theorem box18909_14_gram305_run : box18909_14_gram304_left.bind (run row18909Orientation.signs 36 0x653265916321213032102196639561956194645361526532639163903290619464539253605265326391905150316194645365325341639032906395925354915391439190519031) = box18909_14_gram305_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x653265916321213032102196639561956194645361526532639163903290619464539253605265326391905150316194645365325341639032906395925354915391439190519031 box18909_14_gram305_run0_eq (box18909_14_gram305_run32_eq)

def box18909_14_gram305 : Tree 12 := .close 36 0x653265916321213032102196639561956194645361526532639163903290619464539253605265326391905150316194645365325341639032906395925354915391439190519031
private theorem box18909_14_gram305_checked : box18909_14_gram305.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram304_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram305_run (by decide +kernel)

private def box18909_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram304_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645392534253639261526532639163903290924021303210429621966194645392534253615260526532639143519051503140316390329021303210619464539253215354915391439190519031))).map Grid.toRows)
private def box18909_14_gram306_run0 : Option (Grid 12) := box18909_14_gram306_run0Rows.map Grid.ofRows
private theorem box18909_14_gram306_run0_eq : (box18909_14_gram304_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645392534253639261526532639163903290924021303210429621966194645392534253615260526532639143519051503140316390329021303210619464539253215354915391439190519031)) = box18909_14_gram306_run0 := by decide +kernel

private def box18909_14_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram306_run0.bind (run row18909Orientation.signs 12 0x216565946194219492636453925342536392615265326391))).map Grid.toRows)
private def box18909_14_gram306_run32 : Option (Grid 12) := box18909_14_gram306_run32Rows.map Grid.ofRows
private theorem box18909_14_gram306_run32_eq : (box18909_14_gram306_run0.bind (run row18909Orientation.signs 12 0x216565946194219492636453925342536392615265326391)) = box18909_14_gram306_run32 := by decide +kernel

private theorem box18909_14_gram306_run : box18909_14_gram304_right.bind (run row18909Orientation.signs 44 0x21656594619421949263645392534253639261526532639163903290924021303210429621966194645392534253615260526532639143519051503140316390329021303210619464539253215354915391439190519031) = box18909_14_gram306_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x21656594619421949263645392534253639261526532639163903290924021303210429621966194645392534253615260526532639143519051503140316390329021303210619464539253215354915391439190519031 box18909_14_gram306_run0_eq (box18909_14_gram306_run32_eq)

def box18909_14_gram306 : Tree 12 := .close 44 0x21656594619421949263645392534253639261526532639163903290924021303210429621966194645392534253615260526532639143519051503140316390329021303210619464539253215354915391439190519031
private theorem box18909_14_gram306_checked : box18909_14_gram306.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram304_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram306_run (by decide +kernel)

def box18909_14_gram304 : Tree 12 := .split 5 0x65326390639565939051 1 9 (98643403367010) box18909_14_gram305 box18909_14_gram306
private theorem box18909_14_gram304_checked : box18909_14_gram304.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram300_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram304_run box18909_14_gram304_left_eq box18909_14_gram304_right_eq box18909_14_gram305_checked box18909_14_gram306_checked

def box18909_14_gram300 : Tree 12 := .split 1 0x6390 5 9 (86603111182232) box18909_14_gram301 box18909_14_gram304
private theorem box18909_14_gram300_checked : box18909_14_gram300.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram299_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram300_run box18909_14_gram300_left_eq box18909_14_gram300_right_eq box18909_14_gram301_checked box18909_14_gram304_checked

private theorem box18909_14_gram307_run : box18909_14_gram299_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram299_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram299_right

private def box18909_14_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram299_right 0 0 5 9 (86603111182232) false).map Grid.toRows)
private def box18909_14_gram307_left : Option (Grid 12) := box18909_14_gram307_leftRows.map Grid.ofRows
private theorem box18909_14_gram307_left_eq : splitChild? row18909Orientation.signs box18909_14_gram299_right 0 0 5 9 (86603111182232) false = box18909_14_gram307_left := by decide +kernel

private def box18909_14_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram299_right 0 0 5 9 (86603111182232) true).map Grid.toRows)
private def box18909_14_gram307_right : Option (Grid 12) := box18909_14_gram307_rightRows.map Grid.ofRows
private theorem box18909_14_gram307_right_eq : splitChild? row18909Orientation.signs box18909_14_gram299_right 0 0 5 9 (86603111182232) true = box18909_14_gram307_right := by decide +kernel

private def box18909_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram307_left.bind (run row18909Orientation.signs 4 0x6390609292539051))).map Grid.toRows)
private def box18909_14_gram308_run0 : Option (Grid 12) := box18909_14_gram308_run0Rows.map Grid.ofRows
private theorem box18909_14_gram308_run0_eq : (box18909_14_gram307_left.bind (run row18909Orientation.signs 4 0x6390609292539051)) = box18909_14_gram308_run0 := by decide +kernel

private theorem box18909_14_gram308_run : box18909_14_gram307_left.bind (run row18909Orientation.signs 4 0x6390609292539051) = box18909_14_gram308_run0 :=
  box18909_14_gram308_run0_eq

private def box18909_14_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram308_run0 0 0 1 9 (98643403367010) false).map Grid.toRows)
private def box18909_14_gram308_left : Option (Grid 12) := box18909_14_gram308_leftRows.map Grid.ofRows
private theorem box18909_14_gram308_left_eq : splitChild? row18909Orientation.signs box18909_14_gram308_run0 0 0 1 9 (98643403367010) false = box18909_14_gram308_left := by decide +kernel

private def box18909_14_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram308_run0 0 0 1 9 (98643403367010) true).map Grid.toRows)
private def box18909_14_gram308_right : Option (Grid 12) := box18909_14_gram308_rightRows.map Grid.ofRows
private theorem box18909_14_gram308_right_eq : splitChild? row18909Orientation.signs box18909_14_gram308_run0 0 0 1 9 (98643403367010) true = box18909_14_gram308_right := by decide +kernel

private def box18909_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram308_left.bind (run row18909Orientation.signs 22 0x4321213032104296219661946453925363926152653263912130321061946593649392532153549153914391))).map Grid.toRows)
private def box18909_14_gram309_run0 : Option (Grid 12) := box18909_14_gram309_run0Rows.map Grid.ofRows
private theorem box18909_14_gram309_run0_eq : (box18909_14_gram308_left.bind (run row18909Orientation.signs 22 0x4321213032104296219661946453925363926152653263912130321061946593649392532153549153914391)) = box18909_14_gram309_run0 := by decide +kernel

private theorem box18909_14_gram309_run : box18909_14_gram308_left.bind (run row18909Orientation.signs 22 0x4321213032104296219661946453925363926152653263912130321061946593649392532153549153914391) = box18909_14_gram309_run0 :=
  box18909_14_gram309_run0_eq

def box18909_14_gram309 : Tree 12 := .close 22 0x4321213032104296219661946453925363926152653263912130321061946593649392532153549153914391
private theorem box18909_14_gram309_checked : box18909_14_gram309.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram308_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram309_run (by decide +kernel)

private def box18909_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram308_right.bind (run row18909Orientation.signs 20 0x31202196619565946194619364536532639163903290619465936493925360925491539143919051))).map Grid.toRows)
private def box18909_14_gram310_run0 : Option (Grid 12) := box18909_14_gram310_run0Rows.map Grid.ofRows
private theorem box18909_14_gram310_run0_eq : (box18909_14_gram308_right.bind (run row18909Orientation.signs 20 0x31202196619565946194619364536532639163903290619465936493925360925491539143919051)) = box18909_14_gram310_run0 := by decide +kernel

private theorem box18909_14_gram310_run : box18909_14_gram308_right.bind (run row18909Orientation.signs 20 0x31202196619565946194619364536532639163903290619465936493925360925491539143919051) = box18909_14_gram310_run0 :=
  box18909_14_gram310_run0_eq

def box18909_14_gram310 : Tree 12 := .close 20 0x31202196619565946194619364536532639163903290619465936493925360925491539143919051
private theorem box18909_14_gram310_checked : box18909_14_gram310.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram308_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram310_run (by decide +kernel)

def box18909_14_gram308 : Tree 12 := .split 4 0x6390609292539051 1 9 (98643403367010) box18909_14_gram309 box18909_14_gram310
private theorem box18909_14_gram308_checked : box18909_14_gram308.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram307_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram308_run box18909_14_gram308_left_eq box18909_14_gram308_right_eq box18909_14_gram309_checked box18909_14_gram310_checked

private theorem box18909_14_gram311_run : box18909_14_gram307_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram307_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram307_right

private def box18909_14_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram307_right 0 0 1 9 (98643403367010) false).map Grid.toRows)
private def box18909_14_gram311_left : Option (Grid 12) := box18909_14_gram311_leftRows.map Grid.ofRows
private theorem box18909_14_gram311_left_eq : splitChild? row18909Orientation.signs box18909_14_gram307_right 0 0 1 9 (98643403367010) false = box18909_14_gram311_left := by decide +kernel

private def box18909_14_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram307_right 0 0 1 9 (98643403367010) true).map Grid.toRows)
private def box18909_14_gram311_right : Option (Grid 12) := box18909_14_gram311_rightRows.map Grid.ofRows
private theorem box18909_14_gram311_right_eq : splitChild? row18909Orientation.signs box18909_14_gram307_right 0 0 1 9 (98643403367010) true = box18909_14_gram311_right := by decide +kernel

private def box18909_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram311_left.bind (run row18909Orientation.signs 26 0x51425432534132414231432121303210429621966194649361939253639232109253215363902130321021535491539143919031))).map Grid.toRows)
private def box18909_14_gram312_run0 : Option (Grid 12) := box18909_14_gram312_run0Rows.map Grid.ofRows
private theorem box18909_14_gram312_run0_eq : (box18909_14_gram311_left.bind (run row18909Orientation.signs 26 0x51425432534132414231432121303210429621966194649361939253639232109253215363902130321021535491539143919031)) = box18909_14_gram312_run0 := by decide +kernel

private theorem box18909_14_gram312_run : box18909_14_gram311_left.bind (run row18909Orientation.signs 26 0x51425432534132414231432121303210429621966194649361939253639232109253215363902130321021535491539143919031) = box18909_14_gram312_run0 :=
  box18909_14_gram312_run0_eq

def box18909_14_gram312 : Tree 12 := .close 26 0x51425432534132414231432121303210429621966194649361939253639232109253215363902130321021535491539143919031
private theorem box18909_14_gram312_checked : box18909_14_gram312.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram311_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram312_run (by decide +kernel)

private def box18909_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram311_right.bind (run row18909Orientation.signs 32 0x4321213032104296219661956194645361526532639161946453639265326391639032906194659364939253609263903290213092536092905150414031329092535491539143919051))).map Grid.toRows)
private def box18909_14_gram313_run0 : Option (Grid 12) := box18909_14_gram313_run0Rows.map Grid.ofRows
private theorem box18909_14_gram313_run0_eq : (box18909_14_gram311_right.bind (run row18909Orientation.signs 32 0x4321213032104296219661956194645361526532639161946453639265326391639032906194659364939253609263903290213092536092905150414031329092535491539143919051)) = box18909_14_gram313_run0 := by decide +kernel

private def box18909_14_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram313_run0.bind (run row18909Orientation.signs 5 0x43212130321042962196))).map Grid.toRows)
private def box18909_14_gram313_run32 : Option (Grid 12) := box18909_14_gram313_run32Rows.map Grid.ofRows
private theorem box18909_14_gram313_run32_eq : (box18909_14_gram313_run0.bind (run row18909Orientation.signs 5 0x43212130321042962196)) = box18909_14_gram313_run32 := by decide +kernel

private theorem box18909_14_gram313_run : box18909_14_gram311_right.bind (run row18909Orientation.signs 37 0x4321213032104296219661956194645361526532639161946453639265326391639032906194659364939253609263903290213092536092905150414031329092535491539143919051) = box18909_14_gram313_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x4321213032104296219661956194645361526532639161946453639265326391639032906194659364939253609263903290213092536092905150414031329092535491539143919051 box18909_14_gram313_run0_eq (box18909_14_gram313_run32_eq)

def box18909_14_gram313 : Tree 12 := .close 37 0x4321213032104296219661956194645361526532639161946453639265326391639032906194659364939253609263903290213092536092905150414031329092535491539143919051
private theorem box18909_14_gram313_checked : box18909_14_gram313.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram311_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram313_run (by decide +kernel)

def box18909_14_gram311 : Tree 12 := .split 0 0x0 1 9 (98643403367010) box18909_14_gram312 box18909_14_gram313
private theorem box18909_14_gram311_checked : box18909_14_gram311.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram307_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram311_run box18909_14_gram311_left_eq box18909_14_gram311_right_eq box18909_14_gram312_checked box18909_14_gram313_checked

def box18909_14_gram307 : Tree 12 := .split 0 0x0 5 9 (86603111182232) box18909_14_gram308 box18909_14_gram311
private theorem box18909_14_gram307_checked : box18909_14_gram307.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram299_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram307_run box18909_14_gram307_left_eq box18909_14_gram307_right_eq box18909_14_gram308_checked box18909_14_gram311_checked

def box18909_14_gram299 : Tree 12 := .split 2 0x43519051 3 9 (-51347244694185) box18909_14_gram300 box18909_14_gram307
private theorem box18909_14_gram299_checked : box18909_14_gram299.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram298_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram299_run box18909_14_gram299_left_eq box18909_14_gram299_right_eq box18909_14_gram300_checked box18909_14_gram307_checked

private def box18909_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram298_right.bind (run row18909Orientation.signs 32 0x1052504242314031432121303210429621966194926364539253615265326391639021303210619464532153605265325491639153919351435142315031639021303210619491742153605274915491539193519051503121303210649891742153749153918690984021303210917421536052749153919351905150314031213032109174659321537491539193514351639021303210917421537491549153919351905191747491539143717194917474919831))).map Grid.toRows)
private def box18909_14_gram314_run0 : Option (Grid 12) := box18909_14_gram314_run0Rows.map Grid.ofRows
private theorem box18909_14_gram314_run0_eq : (box18909_14_gram298_right.bind (run row18909Orientation.signs 32 0x1052504242314031432121303210429621966194926364539253615265326391639021303210619464532153605265325491639153919351435142315031639021303210619491742153605274915491539193519051503121303210649891742153749153918690984021303210917421536052749153919351905150314031213032109174659321537491539193514351639021303210917421537491549153919351905191747491539143717194917474919831)) = box18909_14_gram314_run0 := by decide +kernel

private def box18909_14_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram314_run0.bind (run row18909Orientation.signs 32 0x10525042423140314321213032104296219661949263645392536152653263916390213032106194645321536052653254916391539193514351423150316390213032106194917421536052749154915391935190515031213032106498917421537491539186909840213032109174215360527491))).map Grid.toRows)
private def box18909_14_gram314_run32 : Option (Grid 12) := box18909_14_gram314_run32Rows.map Grid.ofRows
private theorem box18909_14_gram314_run32_eq : (box18909_14_gram314_run0.bind (run row18909Orientation.signs 32 0x10525042423140314321213032104296219661949263645392536152653263916390213032106194645321536052653254916391539193514351423150316390213032106194917421536052749154915391935190515031213032106498917421537491539186909840213032109174215360527491)) = box18909_14_gram314_run32 := by decide +kernel

private def box18909_14_gram314_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram314_run32.bind (run row18909Orientation.signs 27 0x105250424231403143212130321042962196619492636453925361526532639163902130321061946453215360526532549163915391))).map Grid.toRows)
private def box18909_14_gram314_run64 : Option (Grid 12) := box18909_14_gram314_run64Rows.map Grid.ofRows
private theorem box18909_14_gram314_run64_eq : (box18909_14_gram314_run32.bind (run row18909Orientation.signs 27 0x105250424231403143212130321042962196619492636453925361526532639163902130321061946453215360526532549163915391)) = box18909_14_gram314_run64 := by decide +kernel

private theorem box18909_14_gram314_run : box18909_14_gram298_right.bind (run row18909Orientation.signs 91 0x1052504242314031432121303210429621966194926364539253615265326391639021303210619464532153605265325491639153919351435142315031639021303210619491742153605274915491539193519051503121303210649891742153749153918690984021303210917421536052749153919351905150314031213032109174659321537491539193514351639021303210917421537491549153919351905191747491539143717194917474919831) = box18909_14_gram314_run64 :=
  run_from_eq row18909Orientation.signs 32 59 0x1052504242314031432121303210429621966194926364539253615265326391639021303210619464532153605265325491639153919351435142315031639021303210619491742153605274915491539193519051503121303210649891742153749153918690984021303210917421536052749153919351905150314031213032109174659321537491539193514351639021303210917421537491549153919351905191747491539143717194917474919831 box18909_14_gram314_run0_eq (run_from_eq row18909Orientation.signs 32 27 0x10525042423140314321213032104296219661949263645392536152653263916390213032106194645321536052653254916391539193514351423150316390213032106194917421536052749154915391935190515031213032106498917421537491539186909840213032109174215360527491 box18909_14_gram314_run32_eq (box18909_14_gram314_run64_eq))

def box18909_14_gram314 : Tree 12 := .close 91 0x1052504242314031432121303210429621966194926364539253615265326391639021303210619464532153605265325491639153919351435142315031639021303210619491742153605274915491539193519051503121303210649891742153749153918690984021303210917421536052749153919351905150314031213032109174659321537491539193514351639021303210917421537491549153919351905191747491539143717194917474919831
private theorem box18909_14_gram314_checked : box18909_14_gram314.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram298_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram314_run (by decide +kernel)

def box18909_14_gram298 : Tree 12 := .split 8 0x91747495754154919174749575415491 1 9 (111147880147595) box18909_14_gram299 box18909_14_gram314
theorem box18909_14_gram298_checked : box18909_14_gram298.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram297_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram298_run box18909_14_gram298_left_eq box18909_14_gram298_right_eq box18909_14_gram299_checked box18909_14_gram314_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
