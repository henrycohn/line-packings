module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram143_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_4_gram144_run0 : Option (Grid 12) := box18909_4_gram144_run0Rows.map Grid.ofRows
private theorem box18909_4_gram144_run0_eq : (box18909_4_gram143_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_4_gram144_run0 := by decide +kernel

private theorem box18909_4_gram144_run : box18909_4_gram143_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_4_gram144_run0 :=
  box18909_4_gram144_run0_eq

private def box18909_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram144_run0 0 0 5 9 (91034913658524) false).map Grid.toRows)
private def box18909_4_gram144_left : Option (Grid 12) := box18909_4_gram144_leftRows.map Grid.ofRows
private theorem box18909_4_gram144_left_eq : splitChild? row18909Orientation.signs box18909_4_gram144_run0 0 0 5 9 (91034913658524) false = box18909_4_gram144_left := by decide +kernel

private def box18909_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram144_run0 0 0 5 9 (91034913658524) true).map Grid.toRows)
private def box18909_4_gram144_right : Option (Grid 12) := box18909_4_gram144_rightRows.map Grid.ofRows
private theorem box18909_4_gram144_right_eq : splitChild? row18909Orientation.signs box18909_4_gram144_run0 0 0 5 9 (91034913658524) true = box18909_4_gram144_right := by decide +kernel

private theorem box18909_4_gram145_run : box18909_4_gram144_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram144_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram144_left

private def box18909_4_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram144_left 0 0 1 9 (109816835840333) false).map Grid.toRows)
private def box18909_4_gram145_left : Option (Grid 12) := box18909_4_gram145_leftRows.map Grid.ofRows
private theorem box18909_4_gram145_left_eq : splitChild? row18909Orientation.signs box18909_4_gram144_left 0 0 1 9 (109816835840333) false = box18909_4_gram145_left := by decide +kernel

private def box18909_4_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram144_left 0 0 1 9 (109816835840333) true).map Grid.toRows)
private def box18909_4_gram145_right : Option (Grid 12) := box18909_4_gram145_rightRows.map Grid.ofRows
private theorem box18909_4_gram145_right_eq : splitChild? row18909Orientation.signs box18909_4_gram144_left 0 0 1 9 (109816835840333) true = box18909_4_gram145_right := by decide +kernel

private def box18909_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram145_left.bind (run row18909Orientation.signs 8 0x40316593435163906194549143919051))).map Grid.toRows)
private def box18909_4_gram146_run0 : Option (Grid 12) := box18909_4_gram146_run0Rows.map Grid.ofRows
private theorem box18909_4_gram146_run0_eq : (box18909_4_gram145_left.bind (run row18909Orientation.signs 8 0x40316593435163906194549143919051)) = box18909_4_gram146_run0 := by decide +kernel

private theorem box18909_4_gram146_run : box18909_4_gram145_left.bind (run row18909Orientation.signs 8 0x40316593435163906194549143919051) = box18909_4_gram146_run0 :=
  box18909_4_gram146_run0_eq

private def box18909_4_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram146_run0 0 0 3 9 (-88303735957386) false).map Grid.toRows)
private def box18909_4_gram146_left : Option (Grid 12) := box18909_4_gram146_leftRows.map Grid.ofRows
private theorem box18909_4_gram146_left_eq : splitChild? row18909Orientation.signs box18909_4_gram146_run0 0 0 3 9 (-88303735957386) false = box18909_4_gram146_left := by decide +kernel

private def box18909_4_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram146_run0 0 0 3 9 (-88303735957386) true).map Grid.toRows)
private def box18909_4_gram146_right : Option (Grid 12) := box18909_4_gram146_rightRows.map Grid.ofRows
private theorem box18909_4_gram146_right_eq : splitChild? row18909Orientation.signs box18909_4_gram146_run0 0 0 3 9 (-88303735957386) true = box18909_4_gram146_right := by decide +kernel

private def box18909_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram146_left.bind (run row18909Orientation.signs 17 0x54212130542032104296219661945093645392534253615265326391539143919531))).map Grid.toRows)
private def box18909_4_gram147_run0 : Option (Grid 12) := box18909_4_gram147_run0Rows.map Grid.ofRows
private theorem box18909_4_gram147_run0_eq : (box18909_4_gram146_left.bind (run row18909Orientation.signs 17 0x54212130542032104296219661945093645392534253615265326391539143919531)) = box18909_4_gram147_run0 := by decide +kernel

private theorem box18909_4_gram147_run : box18909_4_gram146_left.bind (run row18909Orientation.signs 17 0x54212130542032104296219661945093645392534253615265326391539143919531) = box18909_4_gram147_run0 :=
  box18909_4_gram147_run0_eq

def box18909_4_gram147 : Tree 12 := .close 17 0x54212130542032104296219661945093645392534253615265326391539143919531
private theorem box18909_4_gram147_checked : box18909_4_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram146_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram147_run (by decide +kernel)

private theorem box18909_4_gram148_run : box18909_4_gram146_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram146_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram146_right

private def box18909_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram146_right 0 0 5 9 (72387465145694) false).map Grid.toRows)
private def box18909_4_gram148_left : Option (Grid 12) := box18909_4_gram148_leftRows.map Grid.ofRows
private theorem box18909_4_gram148_left_eq : splitChild? row18909Orientation.signs box18909_4_gram146_right 0 0 5 9 (72387465145694) false = box18909_4_gram148_left := by decide +kernel

private def box18909_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram146_right 0 0 5 9 (72387465145694) true).map Grid.toRows)
private def box18909_4_gram148_right : Option (Grid 12) := box18909_4_gram148_rightRows.map Grid.ofRows
private theorem box18909_4_gram148_right_eq : splitChild? row18909Orientation.signs box18909_4_gram146_right 0 0 5 9 (72387465145694) true = box18909_4_gram148_right := by decide +kernel

private def box18909_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram148_left.bind (run row18909Orientation.signs 21 0x543242314321213032104296219661946453925361526532639021303210659321535491539190516390))).map Grid.toRows)
private def box18909_4_gram149_run0 : Option (Grid 12) := box18909_4_gram149_run0Rows.map Grid.ofRows
private theorem box18909_4_gram149_run0_eq : (box18909_4_gram148_left.bind (run row18909Orientation.signs 21 0x543242314321213032104296219661946453925361526532639021303210659321535491539190516390)) = box18909_4_gram149_run0 := by decide +kernel

private theorem box18909_4_gram149_run : box18909_4_gram148_left.bind (run row18909Orientation.signs 21 0x543242314321213032104296219661946453925361526532639021303210659321535491539190516390) = box18909_4_gram149_run0 :=
  box18909_4_gram149_run0_eq

def box18909_4_gram149 : Tree 12 := .close 21 0x543242314321213032104296219661946453925361526532639021303210659321535491539190516390
private theorem box18909_4_gram149_checked : box18909_4_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram149_run (by decide +kernel)

private def box18909_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram148_right.bind (run row18909Orientation.signs 11 0x91656194645361526532639161946453653263906593))).map Grid.toRows)
private def box18909_4_gram150_run0 : Option (Grid 12) := box18909_4_gram150_run0Rows.map Grid.ofRows
private theorem box18909_4_gram150_run0_eq : (box18909_4_gram148_right.bind (run row18909Orientation.signs 11 0x91656194645361526532639161946453653263906593)) = box18909_4_gram150_run0 := by decide +kernel

private theorem box18909_4_gram150_run : box18909_4_gram148_right.bind (run row18909Orientation.signs 11 0x91656194645361526532639161946453653263906593) = box18909_4_gram150_run0 :=
  box18909_4_gram150_run0_eq

def box18909_4_gram150 : Tree 12 := .close 11 0x91656194645361526532639161946453653263906593
private theorem box18909_4_gram150_checked : box18909_4_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram150_run (by decide +kernel)

def box18909_4_gram148 : Tree 12 := .split 0 0x0 5 9 (72387465145694) box18909_4_gram149 box18909_4_gram150
private theorem box18909_4_gram148_checked : box18909_4_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram146_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram148_run box18909_4_gram148_left_eq box18909_4_gram148_right_eq box18909_4_gram149_checked box18909_4_gram150_checked

def box18909_4_gram146 : Tree 12 := .split 8 0x40316593435163906194549143919051 3 9 (-88303735957386) box18909_4_gram147 box18909_4_gram148
private theorem box18909_4_gram146_checked : box18909_4_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram145_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram146_run box18909_4_gram146_left_eq box18909_4_gram146_right_eq box18909_4_gram147_checked box18909_4_gram148_checked

private def box18909_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram145_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_4_gram151_run0 : Option (Grid 12) := box18909_4_gram151_run0Rows.map Grid.ofRows
private theorem box18909_4_gram151_run0_eq : (box18909_4_gram145_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_4_gram151_run0 := by decide +kernel

private theorem box18909_4_gram151_run : box18909_4_gram145_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_4_gram151_run0 :=
  box18909_4_gram151_run0_eq

def box18909_4_gram151 : Tree 12 := .close 1 0x9531
private theorem box18909_4_gram151_checked : box18909_4_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram145_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram151_run (by decide +kernel)

def box18909_4_gram145 : Tree 12 := .split 0 0x0 1 9 (109816835840333) box18909_4_gram146 box18909_4_gram151
private theorem box18909_4_gram145_checked : box18909_4_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram144_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram145_run box18909_4_gram145_left_eq box18909_4_gram145_right_eq box18909_4_gram146_checked box18909_4_gram151_checked

private theorem box18909_4_gram152_run : box18909_4_gram144_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram144_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram144_right

private def box18909_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram144_right 0 0 1 9 (110226205190196) false).map Grid.toRows)
private def box18909_4_gram152_left : Option (Grid 12) := box18909_4_gram152_leftRows.map Grid.ofRows
private theorem box18909_4_gram152_left_eq : splitChild? row18909Orientation.signs box18909_4_gram144_right 0 0 1 9 (110226205190196) false = box18909_4_gram152_left := by decide +kernel

private def box18909_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram144_right 0 0 1 9 (110226205190196) true).map Grid.toRows)
private def box18909_4_gram152_right : Option (Grid 12) := box18909_4_gram152_rightRows.map Grid.ofRows
private theorem box18909_4_gram152_right_eq : splitChild? row18909Orientation.signs box18909_4_gram144_right 0 0 1 9 (110226205190196) true = box18909_4_gram152_right := by decide +kernel

private def box18909_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram152_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051))).map Grid.toRows)
private def box18909_4_gram153_run0 : Option (Grid 12) := box18909_4_gram153_run0Rows.map Grid.ofRows
private theorem box18909_4_gram153_run0_eq : (box18909_4_gram152_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051)) = box18909_4_gram153_run0 := by decide +kernel

private theorem box18909_4_gram153_run : box18909_4_gram152_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051) = box18909_4_gram153_run0 :=
  box18909_4_gram153_run0_eq

private def box18909_4_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram153_run0 0 0 3 9 (-88303735957386) false).map Grid.toRows)
private def box18909_4_gram153_left : Option (Grid 12) := box18909_4_gram153_leftRows.map Grid.ofRows
private theorem box18909_4_gram153_left_eq : splitChild? row18909Orientation.signs box18909_4_gram153_run0 0 0 3 9 (-88303735957386) false = box18909_4_gram153_left := by decide +kernel

private def box18909_4_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram153_run0 0 0 3 9 (-88303735957386) true).map Grid.toRows)
private def box18909_4_gram153_right : Option (Grid 12) := box18909_4_gram153_rightRows.map Grid.ofRows
private theorem box18909_4_gram153_right_eq : splitChild? row18909Orientation.signs box18909_4_gram153_run0 0 0 3 9 (-88303735957386) true = box18909_4_gram153_right := by decide +kernel

private def box18909_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram153_left.bind (run row18909Orientation.signs 27 0xa19561942153a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a97575935341403143919031))).map Grid.toRows)
private def box18909_4_gram154_run0 : Option (Grid 12) := box18909_4_gram154_run0Rows.map Grid.ofRows
private theorem box18909_4_gram154_run0_eq : (box18909_4_gram153_left.bind (run row18909Orientation.signs 27 0xa19561942153a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a97575935341403143919031)) = box18909_4_gram154_run0 := by decide +kernel

private theorem box18909_4_gram154_run : box18909_4_gram153_left.bind (run row18909Orientation.signs 27 0xa19561942153a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a97575935341403143919031) = box18909_4_gram154_run0 :=
  box18909_4_gram154_run0_eq

private def box18909_4_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram154_run0 0 0 5 9 (109682362171354) false).map Grid.toRows)
private def box18909_4_gram154_left : Option (Grid 12) := box18909_4_gram154_leftRows.map Grid.ofRows
private theorem box18909_4_gram154_left_eq : splitChild? row18909Orientation.signs box18909_4_gram154_run0 0 0 5 9 (109682362171354) false = box18909_4_gram154_left := by decide +kernel

private def box18909_4_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram154_run0 0 0 5 9 (109682362171354) true).map Grid.toRows)
private def box18909_4_gram154_right : Option (Grid 12) := box18909_4_gram154_rightRows.map Grid.ofRows
private theorem box18909_4_gram154_right_eq : splitChild? row18909Orientation.signs box18909_4_gram154_run0 0 0 5 9 (109682362171354) true = box18909_4_gram154_right := by decide +kernel

private def box18909_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram154_left.bind (run row18909Orientation.signs 23 0x61526532659121303210219663956195619464539253615265326391534163906194645365325491639190516390))).map Grid.toRows)
private def box18909_4_gram155_run0 : Option (Grid 12) := box18909_4_gram155_run0Rows.map Grid.ofRows
private theorem box18909_4_gram155_run0_eq : (box18909_4_gram154_left.bind (run row18909Orientation.signs 23 0x61526532659121303210219663956195619464539253615265326391534163906194645365325491639190516390)) = box18909_4_gram155_run0 := by decide +kernel

private theorem box18909_4_gram155_run : box18909_4_gram154_left.bind (run row18909Orientation.signs 23 0x61526532659121303210219663956195619464539253615265326391534163906194645365325491639190516390) = box18909_4_gram155_run0 :=
  box18909_4_gram155_run0_eq

def box18909_4_gram155 : Tree 12 := .close 23 0x61526532659121303210219663956195619464539253615265326391534163906194645365325491639190516390
private theorem box18909_4_gram155_checked : box18909_4_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram154_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram155_run (by decide +kernel)

private def box18909_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram154_right.bind (run row18909Orientation.signs 32 0x6510619460946453605265326391905160515031639032105397619464532153605275a163919051605150315397a195a975619464536152653275a163916390a195a9756194759364536052653275a1639190515021639021303210))).map Grid.toRows)
private def box18909_4_gram156_run0 : Option (Grid 12) := box18909_4_gram156_run0Rows.map Grid.ofRows
private theorem box18909_4_gram156_run0_eq : (box18909_4_gram154_right.bind (run row18909Orientation.signs 32 0x6510619460946453605265326391905160515031639032105397619464532153605275a163919051605150315397a195a975619464536152653275a163916390a195a9756194759364536052653275a1639190515021639021303210)) = box18909_4_gram156_run0 := by decide +kernel

private def box18909_4_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram156_run0.bind (run row18909Orientation.signs 14 0x65106194609464536052653263919051605150316390321053976194))).map Grid.toRows)
private def box18909_4_gram156_run32 : Option (Grid 12) := box18909_4_gram156_run32Rows.map Grid.ofRows
private theorem box18909_4_gram156_run32_eq : (box18909_4_gram156_run0.bind (run row18909Orientation.signs 14 0x65106194609464536052653263919051605150316390321053976194)) = box18909_4_gram156_run32 := by decide +kernel

private theorem box18909_4_gram156_run : box18909_4_gram154_right.bind (run row18909Orientation.signs 46 0x6510619460946453605265326391905160515031639032105397619464532153605275a163919051605150315397a195a975619464536152653275a163916390a195a9756194759364536052653275a1639190515021639021303210) = box18909_4_gram156_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x6510619460946453605265326391905160515031639032105397619464532153605275a163919051605150315397a195a975619464536152653275a163916390a195a9756194759364536052653275a1639190515021639021303210 box18909_4_gram156_run0_eq (box18909_4_gram156_run32_eq)

def box18909_4_gram156 : Tree 12 := .close 46 0x6510619460946453605265326391905160515031639032105397619464532153605275a163919051605150315397a195a975619464536152653275a163916390a195a9756194759364536052653275a1639190515021639021303210
private theorem box18909_4_gram156_checked : box18909_4_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram154_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram156_run (by decide +kernel)

def box18909_4_gram154 : Tree 12 := .split 27 0xa19561942153a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a97575935341403143919031 5 9 (109682362171354) box18909_4_gram155 box18909_4_gram156
private theorem box18909_4_gram154_checked : box18909_4_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram153_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram154_run box18909_4_gram154_left_eq box18909_4_gram154_right_eq box18909_4_gram155_checked box18909_4_gram156_checked

private def box18909_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram153_right.bind (run row18909Orientation.signs 2 0x65936390))).map Grid.toRows)
private def box18909_4_gram157_run0 : Option (Grid 12) := box18909_4_gram157_run0Rows.map Grid.ofRows
private theorem box18909_4_gram157_run0_eq : (box18909_4_gram153_right.bind (run row18909Orientation.signs 2 0x65936390)) = box18909_4_gram157_run0 := by decide +kernel

private theorem box18909_4_gram157_run : box18909_4_gram153_right.bind (run row18909Orientation.signs 2 0x65936390) = box18909_4_gram157_run0 :=
  box18909_4_gram157_run0_eq

private def box18909_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram157_run0 0 0 5 9 (109682362171354) false).map Grid.toRows)
private def box18909_4_gram157_left : Option (Grid 12) := box18909_4_gram157_leftRows.map Grid.ofRows
private theorem box18909_4_gram157_left_eq : splitChild? row18909Orientation.signs box18909_4_gram157_run0 0 0 5 9 (109682362171354) false = box18909_4_gram157_left := by decide +kernel

private def box18909_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram157_run0 0 0 5 9 (109682362171354) true).map Grid.toRows)
private def box18909_4_gram157_right : Option (Grid 12) := box18909_4_gram157_rightRows.map Grid.ofRows
private theorem box18909_4_gram157_right_eq : splitChild? row18909Orientation.signs box18909_4_gram157_run0 0 0 5 9 (109682362171354) true = box18909_4_gram157_right := by decide +kernel

private def box18909_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram157_left.bind (run row18909Orientation.signs 28 0x6052659160316321502121303210219663956195619464539253615265326391619464536532639161946453653243516390639554919051))).map Grid.toRows)
private def box18909_4_gram158_run0 : Option (Grid 12) := box18909_4_gram158_run0Rows.map Grid.ofRows
private theorem box18909_4_gram158_run0_eq : (box18909_4_gram157_left.bind (run row18909Orientation.signs 28 0x6052659160316321502121303210219663956195619464539253615265326391619464536532639161946453653243516390639554919051)) = box18909_4_gram158_run0 := by decide +kernel

private theorem box18909_4_gram158_run : box18909_4_gram157_left.bind (run row18909Orientation.signs 28 0x6052659160316321502121303210219663956195619464539253615265326391619464536532639161946453653243516390639554919051) = box18909_4_gram158_run0 :=
  box18909_4_gram158_run0_eq

def box18909_4_gram158 : Tree 12 := .close 28 0x6052659160316321502121303210219663956195619464539253615265326391619464536532639161946453653243516390639554919051
private theorem box18909_4_gram158_checked : box18909_4_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram157_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram158_run (by decide +kernel)

private def box18909_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram157_right.bind (run row18909Orientation.signs 32 0x905160516194645361526052653263915031639021303210539772a56194645321536052653275a16391905150316390213032105397a1956194645321536052653275a16391a971a27190515031213032105397a195619472936453653275a1a9716390213032106395a195925321536052a97190515031539775a1a195a971a195a971a195a97575a1a195a97575a1a9717251a195a9757593))).map Grid.toRows)
private def box18909_4_gram159_run0 : Option (Grid 12) := box18909_4_gram159_run0Rows.map Grid.ofRows
private theorem box18909_4_gram159_run0_eq : (box18909_4_gram157_right.bind (run row18909Orientation.signs 32 0x905160516194645361526052653263915031639021303210539772a56194645321536052653275a16391905150316390213032105397a1956194645321536052653275a16391a971a27190515031213032105397a195619472936453653275a1a9716390213032106395a195925321536052a97190515031539775a1a195a971a195a971a195a97575a1a195a97575a1a9717251a195a9757593)) = box18909_4_gram159_run0 := by decide +kernel

private def box18909_4_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram159_run0.bind (run row18909Orientation.signs 32 0x905160516194645361526052653263915031639021303210539772a56194645321536052653275a16391905150316390213032105397a1956194645321536052653275a16391a971a27190515031213032105397a19561947293))).map Grid.toRows)
private def box18909_4_gram159_run32 : Option (Grid 12) := box18909_4_gram159_run32Rows.map Grid.ofRows
private theorem box18909_4_gram159_run32_eq : (box18909_4_gram159_run0.bind (run row18909Orientation.signs 32 0x905160516194645361526052653263915031639021303210539772a56194645321536052653275a16391905150316390213032105397a1956194645321536052653275a16391a971a27190515031213032105397a19561947293)) = box18909_4_gram159_run32 := by decide +kernel

private def box18909_4_gram159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram159_run32.bind (run row18909Orientation.signs 13 0x9051605161946453615260526532639150316390213032105397))).map Grid.toRows)
private def box18909_4_gram159_run64 : Option (Grid 12) := box18909_4_gram159_run64Rows.map Grid.ofRows
private theorem box18909_4_gram159_run64_eq : (box18909_4_gram159_run32.bind (run row18909Orientation.signs 13 0x9051605161946453615260526532639150316390213032105397)) = box18909_4_gram159_run64 := by decide +kernel

private theorem box18909_4_gram159_run : box18909_4_gram157_right.bind (run row18909Orientation.signs 77 0x905160516194645361526052653263915031639021303210539772a56194645321536052653275a16391905150316390213032105397a1956194645321536052653275a16391a971a27190515031213032105397a195619472936453653275a1a9716390213032106395a195925321536052a97190515031539775a1a195a971a195a971a195a97575a1a195a97575a1a9717251a195a9757593) = box18909_4_gram159_run64 :=
  run_from_eq row18909Orientation.signs 32 45 0x905160516194645361526052653263915031639021303210539772a56194645321536052653275a16391905150316390213032105397a1956194645321536052653275a16391a971a27190515031213032105397a195619472936453653275a1a9716390213032106395a195925321536052a97190515031539775a1a195a971a195a971a195a97575a1a195a97575a1a9717251a195a9757593 box18909_4_gram159_run0_eq (run_from_eq row18909Orientation.signs 32 13 0x905160516194645361526052653263915031639021303210539772a56194645321536052653275a16391905150316390213032105397a1956194645321536052653275a16391a971a27190515031213032105397a19561947293 box18909_4_gram159_run32_eq (box18909_4_gram159_run64_eq))

private def box18909_4_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram159_run64 0 0 1 9 (95428610337366) false).map Grid.toRows)
private def box18909_4_gram159_left : Option (Grid 12) := box18909_4_gram159_leftRows.map Grid.ofRows
private theorem box18909_4_gram159_left_eq : splitChild? row18909Orientation.signs box18909_4_gram159_run64 0 0 1 9 (95428610337366) false = box18909_4_gram159_left := by decide +kernel

private def box18909_4_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram159_run64 0 0 1 9 (95428610337366) true).map Grid.toRows)
private def box18909_4_gram159_right : Option (Grid 12) := box18909_4_gram159_rightRows.map Grid.ofRows
private theorem box18909_4_gram159_right_eq : splitChild? row18909Orientation.signs box18909_4_gram159_run64 0 0 1 9 (95428610337366) true = box18909_4_gram159_right := by decide +kernel

private def box18909_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram159_left.bind (run row18909Orientation.signs 31 0x219692a56194615265326391a291a9719261a9516451639021303210219692a5a19561947193645361526532549163914391a971a271a951905163903210))).map Grid.toRows)
private def box18909_4_gram160_run0 : Option (Grid 12) := box18909_4_gram160_run0Rows.map Grid.ofRows
private theorem box18909_4_gram160_run0_eq : (box18909_4_gram159_left.bind (run row18909Orientation.signs 31 0x219692a56194615265326391a291a9719261a9516451639021303210219692a5a19561947193645361526532549163914391a971a271a951905163903210)) = box18909_4_gram160_run0 := by decide +kernel

private theorem box18909_4_gram160_run : box18909_4_gram159_left.bind (run row18909Orientation.signs 31 0x219692a56194615265326391a291a9719261a9516451639021303210219692a5a19561947193645361526532549163914391a971a271a951905163903210) = box18909_4_gram160_run0 :=
  box18909_4_gram160_run0_eq

def box18909_4_gram160 : Tree 12 := .close 31 0x219692a56194615265326391a291a9719261a9516451639021303210219692a5a19561947193645361526532549163914391a971a271a951905163903210
private theorem box18909_4_gram160_checked : box18909_4_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram159_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram160_run (by decide +kernel)

private def box18909_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram159_right.bind (run row18909Orientation.signs 22 0x2196619492535362615265326591649163919261534163906194645361526532549163914391905190316390))).map Grid.toRows)
private def box18909_4_gram161_run0 : Option (Grid 12) := box18909_4_gram161_run0Rows.map Grid.ofRows
private theorem box18909_4_gram161_run0_eq : (box18909_4_gram159_right.bind (run row18909Orientation.signs 22 0x2196619492535362615265326591649163919261534163906194645361526532549163914391905190316390)) = box18909_4_gram161_run0 := by decide +kernel

private theorem box18909_4_gram161_run : box18909_4_gram159_right.bind (run row18909Orientation.signs 22 0x2196619492535362615265326591649163919261534163906194645361526532549163914391905190316390) = box18909_4_gram161_run0 :=
  box18909_4_gram161_run0_eq

def box18909_4_gram161 : Tree 12 := .close 22 0x2196619492535362615265326591649163919261534163906194645361526532549163914391905190316390
private theorem box18909_4_gram161_checked : box18909_4_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram159_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram161_run (by decide +kernel)

def box18909_4_gram159 : Tree 12 := .split 77 0x905160516194645361526052653263915031639021303210539772a56194645321536052653275a16391905150316390213032105397a1956194645321536052653275a16391a971a27190515031213032105397a195619472936453653275a1a9716390213032106395a195925321536052a97190515031539775a1a195a971a195a971a195a97575a1a195a97575a1a9717251a195a9757593 1 9 (95428610337366) box18909_4_gram160 box18909_4_gram161
private theorem box18909_4_gram159_checked : box18909_4_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram157_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram159_run box18909_4_gram159_left_eq box18909_4_gram159_right_eq box18909_4_gram160_checked box18909_4_gram161_checked

def box18909_4_gram157 : Tree 12 := .split 2 0x65936390 5 9 (109682362171354) box18909_4_gram158 box18909_4_gram159
private theorem box18909_4_gram157_checked : box18909_4_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram153_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram157_run box18909_4_gram157_left_eq box18909_4_gram157_right_eq box18909_4_gram158_checked box18909_4_gram159_checked

def box18909_4_gram153 : Tree 12 := .split 6 0x435175416594549143919051 3 9 (-88303735957386) box18909_4_gram154 box18909_4_gram157
private theorem box18909_4_gram153_checked : box18909_4_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram152_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram153_run box18909_4_gram153_left_eq box18909_4_gram153_right_eq box18909_4_gram154_checked box18909_4_gram157_checked

private def box18909_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram152_right.bind (run row18909Orientation.signs 32 0x605265916051503161946453615265326391534163902130321061949174645321536052653274915491639143919051903150316390619491747491935143519051534190316594719454914391))).map Grid.toRows)
private def box18909_4_gram162_run0 : Option (Grid 12) := box18909_4_gram162_run0Rows.map Grid.ofRows
private theorem box18909_4_gram162_run0_eq : (box18909_4_gram152_right.bind (run row18909Orientation.signs 32 0x605265916051503161946453615265326391534163902130321061949174645321536052653274915491639143919051903150316390619491747491935143519051534190316594719454914391)) = box18909_4_gram162_run0 := by decide +kernel

private def box18909_4_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram162_run0.bind (run row18909Orientation.signs 7 0x6052659160515031619464536152))).map Grid.toRows)
private def box18909_4_gram162_run32 : Option (Grid 12) := box18909_4_gram162_run32Rows.map Grid.ofRows
private theorem box18909_4_gram162_run32_eq : (box18909_4_gram162_run0.bind (run row18909Orientation.signs 7 0x6052659160515031619464536152)) = box18909_4_gram162_run32 := by decide +kernel

private theorem box18909_4_gram162_run : box18909_4_gram152_right.bind (run row18909Orientation.signs 39 0x605265916051503161946453615265326391534163902130321061949174645321536052653274915491639143919051903150316390619491747491935143519051534190316594719454914391) = box18909_4_gram162_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x605265916051503161946453615265326391534163902130321061949174645321536052653274915491639143919051903150316390619491747491935143519051534190316594719454914391 box18909_4_gram162_run0_eq (box18909_4_gram162_run32_eq)

def box18909_4_gram162 : Tree 12 := .close 39 0x605265916051503161946453615265326391534163902130321061949174645321536052653274915491639143919051903150316390619491747491935143519051534190316594719454914391
private theorem box18909_4_gram162_checked : box18909_4_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram152_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram162_run (by decide +kernel)

def box18909_4_gram152 : Tree 12 := .split 0 0x0 1 9 (110226205190196) box18909_4_gram153 box18909_4_gram162
private theorem box18909_4_gram152_checked : box18909_4_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram144_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram152_run box18909_4_gram152_left_eq box18909_4_gram152_right_eq box18909_4_gram153_checked box18909_4_gram162_checked

def box18909_4_gram144 : Tree 12 := .split 1 0x6397 5 9 (91034913658524) box18909_4_gram145 box18909_4_gram152
theorem box18909_4_gram144_checked : box18909_4_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram143_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram144_run box18909_4_gram144_left_eq box18909_4_gram144_right_eq box18909_4_gram145_checked box18909_4_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
