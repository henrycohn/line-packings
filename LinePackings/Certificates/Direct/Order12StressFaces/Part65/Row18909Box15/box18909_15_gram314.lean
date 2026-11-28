module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_15_gram314_run : box18909_15_gram313_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram313_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram313_left

private def box18909_15_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram313_left 0 0 1 9 (111192190423098) false).map Grid.toRows)
private def box18909_15_gram314_left : Option (Grid 12) := box18909_15_gram314_leftRows.map Grid.ofRows
private theorem box18909_15_gram314_left_eq : splitChild? row18909Orientation.signs box18909_15_gram313_left 0 0 1 9 (111192190423098) false = box18909_15_gram314_left := by decide +kernel

private def box18909_15_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram313_left 0 0 1 9 (111192190423098) true).map Grid.toRows)
private def box18909_15_gram314_right : Option (Grid 12) := box18909_15_gram314_rightRows.map Grid.ofRows
private theorem box18909_15_gram314_right_eq : splitChild? row18909Orientation.signs box18909_15_gram313_left 0 0 1 9 (111192190423098) true = box18909_15_gram314_right := by decide +kernel

private def box18909_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram314_left.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_15_gram315_run0 : Option (Grid 12) := box18909_15_gram315_run0Rows.map Grid.ofRows
private theorem box18909_15_gram315_run0_eq : (box18909_15_gram314_left.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_15_gram315_run0 := by decide +kernel

private theorem box18909_15_gram315_run : box18909_15_gram314_left.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_15_gram315_run0 :=
  box18909_15_gram315_run0_eq

private def box18909_15_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram315_run0 0 0 3 9 (-52354182665582) false).map Grid.toRows)
private def box18909_15_gram315_left : Option (Grid 12) := box18909_15_gram315_leftRows.map Grid.ofRows
private theorem box18909_15_gram315_left_eq : splitChild? row18909Orientation.signs box18909_15_gram315_run0 0 0 3 9 (-52354182665582) false = box18909_15_gram315_left := by decide +kernel

private def box18909_15_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram315_run0 0 0 3 9 (-52354182665582) true).map Grid.toRows)
private def box18909_15_gram315_right : Option (Grid 12) := box18909_15_gram315_rightRows.map Grid.ofRows
private theorem box18909_15_gram315_right_eq : splitChild? row18909Orientation.signs box18909_15_gram315_run0 0 0 3 9 (-52354182665582) true = box18909_15_gram315_right := by decide +kernel

private def box18909_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram315_left.bind (run row18909Orientation.signs 2 0x43916390))).map Grid.toRows)
private def box18909_15_gram316_run0 : Option (Grid 12) := box18909_15_gram316_run0Rows.map Grid.ofRows
private theorem box18909_15_gram316_run0_eq : (box18909_15_gram315_left.bind (run row18909Orientation.signs 2 0x43916390)) = box18909_15_gram316_run0 := by decide +kernel

private theorem box18909_15_gram316_run : box18909_15_gram315_left.bind (run row18909Orientation.signs 2 0x43916390) = box18909_15_gram316_run0 :=
  box18909_15_gram316_run0_eq

private def box18909_15_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram316_run0 0 0 5 9 (87823570639374) false).map Grid.toRows)
private def box18909_15_gram316_left : Option (Grid 12) := box18909_15_gram316_leftRows.map Grid.ofRows
private theorem box18909_15_gram316_left_eq : splitChild? row18909Orientation.signs box18909_15_gram316_run0 0 0 5 9 (87823570639374) false = box18909_15_gram316_left := by decide +kernel

private def box18909_15_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram316_run0 0 0 5 9 (87823570639374) true).map Grid.toRows)
private def box18909_15_gram316_right : Option (Grid 12) := box18909_15_gram316_rightRows.map Grid.ofRows
private theorem box18909_15_gram316_right_eq : splitChild? row18909Orientation.signs box18909_15_gram316_run0 0 0 5 9 (87823570639374) true = box18909_15_gram316_right := by decide +kernel

private def box18909_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram316_left.bind (run row18909Orientation.signs 32 0x312021966195916561949263645392536152653263916395619464536532639161946453653263916194645365326390321065932153605243515031639021303210639565932153549153919051))).map Grid.toRows)
private def box18909_15_gram317_run0 : Option (Grid 12) := box18909_15_gram317_run0Rows.map Grid.ofRows
private theorem box18909_15_gram317_run0_eq : (box18909_15_gram316_left.bind (run row18909Orientation.signs 32 0x312021966195916561949263645392536152653263916395619464536532639161946453653263916194645365326390321065932153605243515031639021303210639565932153549153919051)) = box18909_15_gram317_run0 := by decide +kernel

private def box18909_15_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram317_run0.bind (run row18909Orientation.signs 7 0x3120219661959165619492636453))).map Grid.toRows)
private def box18909_15_gram317_run32 : Option (Grid 12) := box18909_15_gram317_run32Rows.map Grid.ofRows
private theorem box18909_15_gram317_run32_eq : (box18909_15_gram317_run0.bind (run row18909Orientation.signs 7 0x3120219661959165619492636453)) = box18909_15_gram317_run32 := by decide +kernel

private theorem box18909_15_gram317_run : box18909_15_gram316_left.bind (run row18909Orientation.signs 39 0x312021966195916561949263645392536152653263916395619464536532639161946453653263916194645365326390321065932153605243515031639021303210639565932153549153919051) = box18909_15_gram317_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x312021966195916561949263645392536152653263916395619464536532639161946453653263916194645365326390321065932153605243515031639021303210639565932153549153919051 box18909_15_gram317_run0_eq (box18909_15_gram317_run32_eq)

def box18909_15_gram317 : Tree 12 := .close 39 0x312021966195916561949263645392536152653263916395619464536532639161946453653263916194645365326390321065932153605243515031639021303210639565932153549153919051
private theorem box18909_15_gram317_checked : box18909_15_gram317.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram316_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram317_run (by decide +kernel)

private def box18909_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram316_right.bind (run row18909Orientation.signs 1 0x6593))).map Grid.toRows)
private def box18909_15_gram318_run0 : Option (Grid 12) := box18909_15_gram318_run0Rows.map Grid.ofRows
private theorem box18909_15_gram318_run0_eq : (box18909_15_gram316_right.bind (run row18909Orientation.signs 1 0x6593)) = box18909_15_gram318_run0 := by decide +kernel

private theorem box18909_15_gram318_run : box18909_15_gram316_right.bind (run row18909Orientation.signs 1 0x6593) = box18909_15_gram318_run0 :=
  box18909_15_gram318_run0_eq

private def box18909_15_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram318_run0 0 0 1 9 (98928713492674) false).map Grid.toRows)
private def box18909_15_gram318_left : Option (Grid 12) := box18909_15_gram318_leftRows.map Grid.ofRows
private theorem box18909_15_gram318_left_eq : splitChild? row18909Orientation.signs box18909_15_gram318_run0 0 0 1 9 (98928713492674) false = box18909_15_gram318_left := by decide +kernel

private def box18909_15_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram318_run0 0 0 1 9 (98928713492674) true).map Grid.toRows)
private def box18909_15_gram318_right : Option (Grid 12) := box18909_15_gram318_rightRows.map Grid.ofRows
private theorem box18909_15_gram318_right_eq : splitChild? row18909Orientation.signs box18909_15_gram318_run0 0 0 1 9 (98928713492674) true = box18909_15_gram318_right := by decide +kernel

private def box18909_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram318_left.bind (run row18909Orientation.signs 32 0x653265916321213032102196639561956194645392536532639163903290619464539253615260526532639190515031639061946453605265325341639032902130321063959253215354915391439190519031))).map Grid.toRows)
private def box18909_15_gram319_run0 : Option (Grid 12) := box18909_15_gram319_run0Rows.map Grid.ofRows
private theorem box18909_15_gram319_run0_eq : (box18909_15_gram318_left.bind (run row18909Orientation.signs 32 0x653265916321213032102196639561956194645392536532639163903290619464539253615260526532639190515031639061946453605265325341639032902130321063959253215354915391439190519031)) = box18909_15_gram319_run0 := by decide +kernel

private def box18909_15_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram319_run0.bind (run row18909Orientation.signs 10 0x6532659163212130321021966395619561946453))).map Grid.toRows)
private def box18909_15_gram319_run32 : Option (Grid 12) := box18909_15_gram319_run32Rows.map Grid.ofRows
private theorem box18909_15_gram319_run32_eq : (box18909_15_gram319_run0.bind (run row18909Orientation.signs 10 0x6532659163212130321021966395619561946453)) = box18909_15_gram319_run32 := by decide +kernel

private theorem box18909_15_gram319_run : box18909_15_gram318_left.bind (run row18909Orientation.signs 42 0x653265916321213032102196639561956194645392536532639163903290619464539253615260526532639190515031639061946453605265325341639032902130321063959253215354915391439190519031) = box18909_15_gram319_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x653265916321213032102196639561956194645392536532639163903290619464539253615260526532639190515031639061946453605265325341639032902130321063959253215354915391439190519031 box18909_15_gram319_run0_eq (box18909_15_gram319_run32_eq)

def box18909_15_gram319 : Tree 12 := .close 42 0x653265916321213032102196639561956194645392536532639163903290619464539253615260526532639190515031639061946453605265325341639032902130321063959253215354915391439190519031
private theorem box18909_15_gram319_checked : box18909_15_gram319.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram318_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram319_run (by decide +kernel)

private def box18909_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram318_right.bind (run row18909Orientation.signs 22 0x9165619464536152653263916390619464536052653243519051503163903210639521535491539143919051))).map Grid.toRows)
private def box18909_15_gram320_run0 : Option (Grid 12) := box18909_15_gram320_run0Rows.map Grid.ofRows
private theorem box18909_15_gram320_run0_eq : (box18909_15_gram318_right.bind (run row18909Orientation.signs 22 0x9165619464536152653263916390619464536052653243519051503163903210639521535491539143919051)) = box18909_15_gram320_run0 := by decide +kernel

private theorem box18909_15_gram320_run : box18909_15_gram318_right.bind (run row18909Orientation.signs 22 0x9165619464536152653263916390619464536052653243519051503163903210639521535491539143919051) = box18909_15_gram320_run0 :=
  box18909_15_gram320_run0_eq

def box18909_15_gram320 : Tree 12 := .close 22 0x9165619464536152653263916390619464536052653243519051503163903210639521535491539143919051
private theorem box18909_15_gram320_checked : box18909_15_gram320.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram318_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram320_run (by decide +kernel)

def box18909_15_gram318 : Tree 12 := .split 1 0x6593 1 9 (98928713492674) box18909_15_gram319 box18909_15_gram320
private theorem box18909_15_gram318_checked : box18909_15_gram318.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram316_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram318_run box18909_15_gram318_left_eq box18909_15_gram318_right_eq box18909_15_gram319_checked box18909_15_gram320_checked

def box18909_15_gram316 : Tree 12 := .split 2 0x43916390 5 9 (87823570639374) box18909_15_gram317 box18909_15_gram318
private theorem box18909_15_gram316_checked : box18909_15_gram316.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram315_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram316_run box18909_15_gram316_left_eq box18909_15_gram316_right_eq box18909_15_gram317_checked box18909_15_gram318_checked

private theorem box18909_15_gram321_run : box18909_15_gram315_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram315_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram315_right

private def box18909_15_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram315_right 0 0 5 9 (87823570639374) false).map Grid.toRows)
private def box18909_15_gram321_left : Option (Grid 12) := box18909_15_gram321_leftRows.map Grid.ofRows
private theorem box18909_15_gram321_left_eq : splitChild? row18909Orientation.signs box18909_15_gram315_right 0 0 5 9 (87823570639374) false = box18909_15_gram321_left := by decide +kernel

private def box18909_15_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram315_right 0 0 5 9 (87823570639374) true).map Grid.toRows)
private def box18909_15_gram321_right : Option (Grid 12) := box18909_15_gram321_rightRows.map Grid.ofRows
private theorem box18909_15_gram321_right_eq : splitChild? row18909Orientation.signs box18909_15_gram315_right 0 0 5 9 (87823570639374) true = box18909_15_gram321_right := by decide +kernel

private def box18909_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram321_left.bind (run row18909Orientation.signs 4 0x6390609292539051))).map Grid.toRows)
private def box18909_15_gram322_run0 : Option (Grid 12) := box18909_15_gram322_run0Rows.map Grid.ofRows
private theorem box18909_15_gram322_run0_eq : (box18909_15_gram321_left.bind (run row18909Orientation.signs 4 0x6390609292539051)) = box18909_15_gram322_run0 := by decide +kernel

private theorem box18909_15_gram322_run : box18909_15_gram321_left.bind (run row18909Orientation.signs 4 0x6390609292539051) = box18909_15_gram322_run0 :=
  box18909_15_gram322_run0_eq

private def box18909_15_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram322_run0 0 0 1 9 (98928713492674) false).map Grid.toRows)
private def box18909_15_gram322_left : Option (Grid 12) := box18909_15_gram322_leftRows.map Grid.ofRows
private theorem box18909_15_gram322_left_eq : splitChild? row18909Orientation.signs box18909_15_gram322_run0 0 0 1 9 (98928713492674) false = box18909_15_gram322_left := by decide +kernel

private def box18909_15_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram322_run0 0 0 1 9 (98928713492674) true).map Grid.toRows)
private def box18909_15_gram322_right : Option (Grid 12) := box18909_15_gram322_rightRows.map Grid.ofRows
private theorem box18909_15_gram322_right_eq : splitChild? row18909Orientation.signs box18909_15_gram322_run0 0 0 1 9 (98928713492674) true = box18909_15_gram322_right := by decide +kernel

private def box18909_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram322_left.bind (run row18909Orientation.signs 23 0x31202196619561946453615265326391619464536392653263916390329061946593649392535491539143919031))).map Grid.toRows)
private def box18909_15_gram323_run0 : Option (Grid 12) := box18909_15_gram323_run0Rows.map Grid.ofRows
private theorem box18909_15_gram323_run0_eq : (box18909_15_gram322_left.bind (run row18909Orientation.signs 23 0x31202196619561946453615265326391619464536392653263916390329061946593649392535491539143919031)) = box18909_15_gram323_run0 := by decide +kernel

private theorem box18909_15_gram323_run : box18909_15_gram322_left.bind (run row18909Orientation.signs 23 0x31202196619561946453615265326391619464536392653263916390329061946593649392535491539143919031) = box18909_15_gram323_run0 :=
  box18909_15_gram323_run0_eq

def box18909_15_gram323 : Tree 12 := .close 23 0x31202196619561946453615265326391619464536392653263916390329061946593649392535491539143919031
private theorem box18909_15_gram323_checked : box18909_15_gram323.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram322_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram323_run (by decide +kernel)

private def box18909_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram322_right.bind (run row18909Orientation.signs 27 0x542121305420321042962196619461936453925363926532639142315031403163903290619465936493925360925491539143919051))).map Grid.toRows)
private def box18909_15_gram324_run0 : Option (Grid 12) := box18909_15_gram324_run0Rows.map Grid.ofRows
private theorem box18909_15_gram324_run0_eq : (box18909_15_gram322_right.bind (run row18909Orientation.signs 27 0x542121305420321042962196619461936453925363926532639142315031403163903290619465936493925360925491539143919051)) = box18909_15_gram324_run0 := by decide +kernel

private theorem box18909_15_gram324_run : box18909_15_gram322_right.bind (run row18909Orientation.signs 27 0x542121305420321042962196619461936453925363926532639142315031403163903290619465936493925360925491539143919051) = box18909_15_gram324_run0 :=
  box18909_15_gram324_run0_eq

def box18909_15_gram324 : Tree 12 := .close 27 0x542121305420321042962196619461936453925363926532639142315031403163903290619465936493925360925491539143919051
private theorem box18909_15_gram324_checked : box18909_15_gram324.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram322_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram324_run (by decide +kernel)

def box18909_15_gram322 : Tree 12 := .split 4 0x6390609292539051 1 9 (98928713492674) box18909_15_gram323 box18909_15_gram324
private theorem box18909_15_gram322_checked : box18909_15_gram322.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram321_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram322_run box18909_15_gram322_left_eq box18909_15_gram322_right_eq box18909_15_gram323_checked box18909_15_gram324_checked

private theorem box18909_15_gram325_run : box18909_15_gram321_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram321_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram321_right

private def box18909_15_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram321_right 0 0 1 9 (98928713492674) false).map Grid.toRows)
private def box18909_15_gram325_left : Option (Grid 12) := box18909_15_gram325_leftRows.map Grid.ofRows
private theorem box18909_15_gram325_left_eq : splitChild? row18909Orientation.signs box18909_15_gram321_right 0 0 1 9 (98928713492674) false = box18909_15_gram325_left := by decide +kernel

private def box18909_15_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram321_right 0 0 1 9 (98928713492674) true).map Grid.toRows)
private def box18909_15_gram325_right : Option (Grid 12) := box18909_15_gram325_rightRows.map Grid.ofRows
private theorem box18909_15_gram325_right_eq : splitChild? row18909Orientation.signs box18909_15_gram321_right 0 0 1 9 (98928713492674) true = box18909_15_gram325_right := by decide +kernel

private def box18909_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram325_left.bind (run row18909Orientation.signs 27 0x432121303210429621966195615265326432639142966194649363924231639032109253605290515031502121303210215353914391))).map Grid.toRows)
private def box18909_15_gram326_run0 : Option (Grid 12) := box18909_15_gram326_run0Rows.map Grid.ofRows
private theorem box18909_15_gram326_run0_eq : (box18909_15_gram325_left.bind (run row18909Orientation.signs 27 0x432121303210429621966195615265326432639142966194649363924231639032109253605290515031502121303210215353914391)) = box18909_15_gram326_run0 := by decide +kernel

private theorem box18909_15_gram326_run : box18909_15_gram325_left.bind (run row18909Orientation.signs 27 0x432121303210429621966195615265326432639142966194649363924231639032109253605290515031502121303210215353914391) = box18909_15_gram326_run0 :=
  box18909_15_gram326_run0_eq

def box18909_15_gram326 : Tree 12 := .close 27 0x432121303210429621966195615265326432639142966194649363924231639032109253605290515031502121303210215353914391
private theorem box18909_15_gram326_checked : box18909_15_gram326.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram325_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram326_run (by decide +kernel)

private def box18909_15_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram325_right.bind (run row18909Orientation.signs 32 0x54212130321042962196619561949263645361526532639142316194645365326391639032902130619465936493609263909253609232909253905150414031329092535491539143919051))).map Grid.toRows)
private def box18909_15_gram327_run0 : Option (Grid 12) := box18909_15_gram327_run0Rows.map Grid.ofRows
private theorem box18909_15_gram327_run0_eq : (box18909_15_gram325_right.bind (run row18909Orientation.signs 32 0x54212130321042962196619561949263645361526532639142316194645365326391639032902130619465936493609263909253609232909253905150414031329092535491539143919051)) = box18909_15_gram327_run0 := by decide +kernel

private def box18909_15_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram327_run0.bind (run row18909Orientation.signs 6 0x542121303210429621966195))).map Grid.toRows)
private def box18909_15_gram327_run32 : Option (Grid 12) := box18909_15_gram327_run32Rows.map Grid.ofRows
private theorem box18909_15_gram327_run32_eq : (box18909_15_gram327_run0.bind (run row18909Orientation.signs 6 0x542121303210429621966195)) = box18909_15_gram327_run32 := by decide +kernel

private theorem box18909_15_gram327_run : box18909_15_gram325_right.bind (run row18909Orientation.signs 38 0x54212130321042962196619561949263645361526532639142316194645365326391639032902130619465936493609263909253609232909253905150414031329092535491539143919051) = box18909_15_gram327_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x54212130321042962196619561949263645361526532639142316194645365326391639032902130619465936493609263909253609232909253905150414031329092535491539143919051 box18909_15_gram327_run0_eq (box18909_15_gram327_run32_eq)

def box18909_15_gram327 : Tree 12 := .close 38 0x54212130321042962196619561949263645361526532639142316194645365326391639032902130619465936493609263909253609232909253905150414031329092535491539143919051
private theorem box18909_15_gram327_checked : box18909_15_gram327.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram325_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram327_run (by decide +kernel)

def box18909_15_gram325 : Tree 12 := .split 0 0x0 1 9 (98928713492674) box18909_15_gram326 box18909_15_gram327
private theorem box18909_15_gram325_checked : box18909_15_gram325.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram321_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram325_run box18909_15_gram325_left_eq box18909_15_gram325_right_eq box18909_15_gram326_checked box18909_15_gram327_checked

def box18909_15_gram321 : Tree 12 := .split 0 0x0 5 9 (87823570639374) box18909_15_gram322 box18909_15_gram325
private theorem box18909_15_gram321_checked : box18909_15_gram321.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram315_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram321_run box18909_15_gram321_left_eq box18909_15_gram321_right_eq box18909_15_gram322_checked box18909_15_gram325_checked

def box18909_15_gram315 : Tree 12 := .split 3 0x435154919051 3 9 (-52354182665582) box18909_15_gram316 box18909_15_gram321
private theorem box18909_15_gram315_checked : box18909_15_gram315.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram314_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram315_run box18909_15_gram315_left_eq box18909_15_gram315_right_eq box18909_15_gram316_checked box18909_15_gram321_checked

private def box18909_15_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram314_right.bind (run row18909Orientation.signs 32 0x619591656152653263913210619491746453215365327491639163902130321061946453215360526532549163915391935150312130321061949174659363902130321064982153605274915391935143519051503186909840213032109174215360527491549153919351905150314031321091746593215374915391935143515341639091747491549154714371905198417194917481937491))).map Grid.toRows)
private def box18909_15_gram328_run0 : Option (Grid 12) := box18909_15_gram328_run0Rows.map Grid.ofRows
private theorem box18909_15_gram328_run0_eq : (box18909_15_gram314_right.bind (run row18909Orientation.signs 32 0x619591656152653263913210619491746453215365327491639163902130321061946453215360526532549163915391935150312130321061949174659363902130321064982153605274915391935143519051503186909840213032109174215360527491549153919351905150314031321091746593215374915391935143515341639091747491549154714371905198417194917481937491)) = box18909_15_gram328_run0 := by decide +kernel

private def box18909_15_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram328_run0.bind (run row18909Orientation.signs 32 0x6195916561526532639132106194917464532153653274916391639021303210619464532153605265325491639153919351503121303210619491746593639021303210649821536052749153919351435190515031869098402130))).map Grid.toRows)
private def box18909_15_gram328_run32 : Option (Grid 12) := box18909_15_gram328_run32Rows.map Grid.ofRows
private theorem box18909_15_gram328_run32_eq : (box18909_15_gram328_run0.bind (run row18909Orientation.signs 32 0x6195916561526532639132106194917464532153653274916391639021303210619464532153605265325491639153919351503121303210619491746593639021303210649821536052749153919351435190515031869098402130)) = box18909_15_gram328_run32 := by decide +kernel

private def box18909_15_gram328_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram328_run32.bind (run row18909Orientation.signs 14 0x61959165615265326391321061949174645321536532749163916390))).map Grid.toRows)
private def box18909_15_gram328_run64 : Option (Grid 12) := box18909_15_gram328_run64Rows.map Grid.ofRows
private theorem box18909_15_gram328_run64_eq : (box18909_15_gram328_run32.bind (run row18909Orientation.signs 14 0x61959165615265326391321061949174645321536532749163916390)) = box18909_15_gram328_run64 := by decide +kernel

private theorem box18909_15_gram328_run : box18909_15_gram314_right.bind (run row18909Orientation.signs 78 0x619591656152653263913210619491746453215365327491639163902130321061946453215360526532549163915391935150312130321061949174659363902130321064982153605274915391935143519051503186909840213032109174215360527491549153919351905150314031321091746593215374915391935143515341639091747491549154714371905198417194917481937491) = box18909_15_gram328_run64 :=
  run_from_eq row18909Orientation.signs 32 46 0x619591656152653263913210619491746453215365327491639163902130321061946453215360526532549163915391935150312130321061949174659363902130321064982153605274915391935143519051503186909840213032109174215360527491549153919351905150314031321091746593215374915391935143515341639091747491549154714371905198417194917481937491 box18909_15_gram328_run0_eq (run_from_eq row18909Orientation.signs 32 14 0x6195916561526532639132106194917464532153653274916391639021303210619464532153605265325491639153919351503121303210619491746593639021303210649821536052749153919351435190515031869098402130 box18909_15_gram328_run32_eq (box18909_15_gram328_run64_eq))

def box18909_15_gram328 : Tree 12 := .close 78 0x619591656152653263913210619491746453215365327491639163902130321061946453215360526532549163915391935150312130321061949174659363902130321064982153605274915391935143519051503186909840213032109174215360527491549153919351905150314031321091746593215374915391935143515341639091747491549154714371905198417194917481937491
private theorem box18909_15_gram328_checked : box18909_15_gram328.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram314_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram328_run (by decide +kernel)

def box18909_15_gram314 : Tree 12 := .split 0 0x0 1 9 (111192190423098) box18909_15_gram315 box18909_15_gram328
theorem box18909_15_gram314_checked : box18909_15_gram314.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram313_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram314_run box18909_15_gram314_left_eq box18909_15_gram314_right_eq box18909_15_gram315_checked box18909_15_gram328_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
