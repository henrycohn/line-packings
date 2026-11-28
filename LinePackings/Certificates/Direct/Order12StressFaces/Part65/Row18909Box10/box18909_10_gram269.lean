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
private theorem box18909_10_gram269_run : box18909_10_gram251_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram251_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram251_right

private def box18909_10_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram251_right 0 0 1 9 (111310876229380) false).map Grid.toRows)
private def box18909_10_gram269_left : Option (Grid 12) := box18909_10_gram269_leftRows.map Grid.ofRows
private theorem box18909_10_gram269_left_eq : splitChild? row18909Orientation.signs box18909_10_gram251_right 0 0 1 9 (111310876229380) false = box18909_10_gram269_left := by decide +kernel

private def box18909_10_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram251_right 0 0 1 9 (111310876229380) true).map Grid.toRows)
private def box18909_10_gram269_right : Option (Grid 12) := box18909_10_gram269_rightRows.map Grid.ofRows
private theorem box18909_10_gram269_right_eq : splitChild? row18909Orientation.signs box18909_10_gram251_right 0 0 1 9 (111310876229380) true = box18909_10_gram269_right := by decide +kernel

private def box18909_10_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram269_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_10_gram270_run0 : Option (Grid 12) := box18909_10_gram270_run0Rows.map Grid.ofRows
private theorem box18909_10_gram270_run0_eq : (box18909_10_gram269_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_10_gram270_run0 := by decide +kernel

private theorem box18909_10_gram270_run : box18909_10_gram269_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_10_gram270_run0 :=
  box18909_10_gram270_run0_eq

private def box18909_10_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram270_run0 0 0 3 9 (-47336463770566) false).map Grid.toRows)
private def box18909_10_gram270_left : Option (Grid 12) := box18909_10_gram270_leftRows.map Grid.ofRows
private theorem box18909_10_gram270_left_eq : splitChild? row18909Orientation.signs box18909_10_gram270_run0 0 0 3 9 (-47336463770566) false = box18909_10_gram270_left := by decide +kernel

private def box18909_10_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram270_run0 0 0 3 9 (-47336463770566) true).map Grid.toRows)
private def box18909_10_gram270_right : Option (Grid 12) := box18909_10_gram270_rightRows.map Grid.ofRows
private theorem box18909_10_gram270_right_eq : splitChild? row18909Orientation.signs box18909_10_gram270_run0 0 0 3 9 (-47336463770566) true = box18909_10_gram270_right := by decide +kernel

private def box18909_10_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram270_left.bind (run row18909Orientation.signs 2 0x65936390))).map Grid.toRows)
private def box18909_10_gram271_run0 : Option (Grid 12) := box18909_10_gram271_run0Rows.map Grid.ofRows
private theorem box18909_10_gram271_run0_eq : (box18909_10_gram270_left.bind (run row18909Orientation.signs 2 0x65936390)) = box18909_10_gram271_run0 := by decide +kernel

private theorem box18909_10_gram271_run : box18909_10_gram270_left.bind (run row18909Orientation.signs 2 0x65936390) = box18909_10_gram271_run0 :=
  box18909_10_gram271_run0_eq

private def box18909_10_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram271_run0 0 0 5 9 (114852909680595) false).map Grid.toRows)
private def box18909_10_gram271_left : Option (Grid 12) := box18909_10_gram271_leftRows.map Grid.ofRows
private theorem box18909_10_gram271_left_eq : splitChild? row18909Orientation.signs box18909_10_gram271_run0 0 0 5 9 (114852909680595) false = box18909_10_gram271_left := by decide +kernel

private def box18909_10_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram271_run0 0 0 5 9 (114852909680595) true).map Grid.toRows)
private def box18909_10_gram271_right : Option (Grid 12) := box18909_10_gram271_rightRows.map Grid.ofRows
private theorem box18909_10_gram271_right_eq : splitChild? row18909Orientation.signs box18909_10_gram271_run0 0 0 5 9 (114852909680595) true = box18909_10_gram271_right := by decide +kernel

private def box18909_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram271_left.bind (run row18909Orientation.signs 3 0x639543959051))).map Grid.toRows)
private def box18909_10_gram272_run0 : Option (Grid 12) := box18909_10_gram272_run0Rows.map Grid.ofRows
private theorem box18909_10_gram272_run0_eq : (box18909_10_gram271_left.bind (run row18909Orientation.signs 3 0x639543959051)) = box18909_10_gram272_run0 := by decide +kernel

private theorem box18909_10_gram272_run : box18909_10_gram271_left.bind (run row18909Orientation.signs 3 0x639543959051) = box18909_10_gram272_run0 :=
  box18909_10_gram272_run0_eq

private def box18909_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram272_run0 0 0 1 9 (97648398053122) false).map Grid.toRows)
private def box18909_10_gram272_left : Option (Grid 12) := box18909_10_gram272_leftRows.map Grid.ofRows
private theorem box18909_10_gram272_left_eq : splitChild? row18909Orientation.signs box18909_10_gram272_run0 0 0 1 9 (97648398053122) false = box18909_10_gram272_left := by decide +kernel

private def box18909_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram272_run0 0 0 1 9 (97648398053122) true).map Grid.toRows)
private def box18909_10_gram272_right : Option (Grid 12) := box18909_10_gram272_rightRows.map Grid.ofRows
private theorem box18909_10_gram272_right_eq : splitChild? row18909Orientation.signs box18909_10_gram272_run0 0 0 1 9 (97648398053122) true = box18909_10_gram272_right := by decide +kernel

private def box18909_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram272_left.bind (run row18909Orientation.signs 32 0x916261526532639192612130321021966194645361526532639163903290619464539253605265326391502121306194645365326390329092535491539143919031))).map Grid.toRows)
private def box18909_10_gram273_run0 : Option (Grid 12) := box18909_10_gram273_run0Rows.map Grid.ofRows
private theorem box18909_10_gram273_run0_eq : (box18909_10_gram272_left.bind (run row18909Orientation.signs 32 0x916261526532639192612130321021966194645361526532639163903290619464539253605265326391502121306194645365326390329092535491539143919031)) = box18909_10_gram273_run0 := by decide +kernel

private def box18909_10_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram273_run0.bind (run row18909Orientation.signs 1 0x9162))).map Grid.toRows)
private def box18909_10_gram273_run32 : Option (Grid 12) := box18909_10_gram273_run32Rows.map Grid.ofRows
private theorem box18909_10_gram273_run32_eq : (box18909_10_gram273_run0.bind (run row18909Orientation.signs 1 0x9162)) = box18909_10_gram273_run32 := by decide +kernel

private theorem box18909_10_gram273_run : box18909_10_gram272_left.bind (run row18909Orientation.signs 33 0x916261526532639192612130321021966194645361526532639163903290619464539253605265326391502121306194645365326390329092535491539143919031) = box18909_10_gram273_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x916261526532639192612130321021966194645361526532639163903290619464539253605265326391502121306194645365326390329092535491539143919031 box18909_10_gram273_run0_eq (box18909_10_gram273_run32_eq)

def box18909_10_gram273 : Tree 12 := .close 33 0x916261526532639192612130321021966194645361526532639163903290619464539253605265326391502121306194645365326390329092535491539143919031
private theorem box18909_10_gram273_checked : box18909_10_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram272_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram273_run (by decide +kernel)

private def box18909_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram272_right.bind (run row18909Orientation.signs 32 0x2196619591656194645392536532639192616390213032102196619464539253615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031))).map Grid.toRows)
private def box18909_10_gram274_run0 : Option (Grid 12) := box18909_10_gram274_run0Rows.map Grid.ofRows
private theorem box18909_10_gram274_run0_eq : (box18909_10_gram272_right.bind (run row18909Orientation.signs 32 0x2196619591656194645392536532639192616390213032102196619464539253615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031)) = box18909_10_gram274_run0 := by decide +kernel

private def box18909_10_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram274_run0.bind (run row18909Orientation.signs 11 0x21966195916561946453925365326391926163902130))).map Grid.toRows)
private def box18909_10_gram274_run32 : Option (Grid 12) := box18909_10_gram274_run32Rows.map Grid.ofRows
private theorem box18909_10_gram274_run32_eq : (box18909_10_gram274_run0.bind (run row18909Orientation.signs 11 0x21966195916561946453925365326391926163902130)) = box18909_10_gram274_run32 := by decide +kernel

private theorem box18909_10_gram274_run : box18909_10_gram272_right.bind (run row18909Orientation.signs 43 0x2196619591656194645392536532639192616390213032102196619464539253615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031) = box18909_10_gram274_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x2196619591656194645392536532639192616390213032102196619464539253615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031 box18909_10_gram274_run0_eq (box18909_10_gram274_run32_eq)

def box18909_10_gram274 : Tree 12 := .close 43 0x2196619591656194645392536532639192616390213032102196619464539253615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031
private theorem box18909_10_gram274_checked : box18909_10_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram272_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram274_run (by decide +kernel)

def box18909_10_gram272 : Tree 12 := .split 3 0x639543959051 1 9 (97648398053122) box18909_10_gram273 box18909_10_gram274
private theorem box18909_10_gram272_checked : box18909_10_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram271_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram272_run box18909_10_gram272_left_eq box18909_10_gram272_right_eq box18909_10_gram273_checked box18909_10_gram274_checked

private def box18909_10_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram271_right.bind (run row18909Orientation.signs 5 0x63954395a19592539051))).map Grid.toRows)
private def box18909_10_gram275_run0 : Option (Grid 12) := box18909_10_gram275_run0Rows.map Grid.ofRows
private theorem box18909_10_gram275_run0_eq : (box18909_10_gram271_right.bind (run row18909Orientation.signs 5 0x63954395a19592539051)) = box18909_10_gram275_run0 := by decide +kernel

private theorem box18909_10_gram275_run : box18909_10_gram271_right.bind (run row18909Orientation.signs 5 0x63954395a19592539051) = box18909_10_gram275_run0 :=
  box18909_10_gram275_run0_eq

private def box18909_10_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram275_run0 0 0 1 9 (97648398053122) false).map Grid.toRows)
private def box18909_10_gram275_left : Option (Grid 12) := box18909_10_gram275_leftRows.map Grid.ofRows
private theorem box18909_10_gram275_left_eq : splitChild? row18909Orientation.signs box18909_10_gram275_run0 0 0 1 9 (97648398053122) false = box18909_10_gram275_left := by decide +kernel

private def box18909_10_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram275_run0 0 0 1 9 (97648398053122) true).map Grid.toRows)
private def box18909_10_gram275_right : Option (Grid 12) := box18909_10_gram275_rightRows.map Grid.ofRows
private theorem box18909_10_gram275_right_eq : splitChild? row18909Orientation.signs box18909_10_gram275_run0 0 0 1 9 (97648398053122) true = box18909_10_gram275_right := by decide +kernel

private def box18909_10_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram275_left.bind (run row18909Orientation.signs 32 0x619391626152653263913291926192316321213032106194219361526532649163919261213032106194219392536152653264a1a691a4916391a971a951639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031))).map Grid.toRows)
private def box18909_10_gram276_run0 : Option (Grid 12) := box18909_10_gram276_run0Rows.map Grid.ofRows
private theorem box18909_10_gram276_run0_eq : (box18909_10_gram275_left.bind (run row18909Orientation.signs 32 0x619391626152653263913291926192316321213032106194219361526532649163919261213032106194219392536152653264a1a691a4916391a971a951639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031)) = box18909_10_gram276_run0 := by decide +kernel

private def box18909_10_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram276_run0.bind (run row18909Orientation.signs 25 0x6193916261526532639132919261923163212130321061942193615265326491639192612130321061942193925361526532))).map Grid.toRows)
private def box18909_10_gram276_run32 : Option (Grid 12) := box18909_10_gram276_run32Rows.map Grid.ofRows
private theorem box18909_10_gram276_run32_eq : (box18909_10_gram276_run0.bind (run row18909Orientation.signs 25 0x6193916261526532639132919261923163212130321061942193615265326491639192612130321061942193925361526532)) = box18909_10_gram276_run32 := by decide +kernel

private theorem box18909_10_gram276_run : box18909_10_gram275_left.bind (run row18909Orientation.signs 57 0x619391626152653263913291926192316321213032106194219361526532649163919261213032106194219392536152653264a1a691a4916391a971a951639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031) = box18909_10_gram276_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x619391626152653263913291926192316321213032106194219361526532649163919261213032106194219392536152653264a1a691a4916391a971a951639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031 box18909_10_gram276_run0_eq (box18909_10_gram276_run32_eq)

def box18909_10_gram276 : Tree 12 := .close 57 0x619391626152653263913291926192316321213032106194219361526532649163919261213032106194219392536152653264a1a691a4916391a971a951639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031
private theorem box18909_10_gram276_checked : box18909_10_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram275_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram276_run (by decide +kernel)

private def box18909_10_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram275_right.bind (run row18909Orientation.signs 32 0x924121303210429621969165926392535362615265326591632132902130321063956194219461526532649163919261423121304296619461526532639164516390329021306194609364539253215361526052653263915021329021306194645392536532534163903290549143919031))).map Grid.toRows)
private def box18909_10_gram277_run0 : Option (Grid 12) := box18909_10_gram277_run0Rows.map Grid.ofRows
private theorem box18909_10_gram277_run0_eq : (box18909_10_gram275_right.bind (run row18909Orientation.signs 32 0x924121303210429621969165926392535362615265326591632132902130321063956194219461526532649163919261423121304296619461526532639164516390329021306194609364539253215361526052653263915021329021306194645392536532534163903290549143919031)) = box18909_10_gram277_run0 := by decide +kernel

private def box18909_10_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram277_run0.bind (run row18909Orientation.signs 25 0x9241213032104296219691659263925353626152653265916321329021303210639561942194615265326491639192614231))).map Grid.toRows)
private def box18909_10_gram277_run32 : Option (Grid 12) := box18909_10_gram277_run32Rows.map Grid.ofRows
private theorem box18909_10_gram277_run32_eq : (box18909_10_gram277_run0.bind (run row18909Orientation.signs 25 0x9241213032104296219691659263925353626152653265916321329021303210639561942194615265326491639192614231)) = box18909_10_gram277_run32 := by decide +kernel

private theorem box18909_10_gram277_run : box18909_10_gram275_right.bind (run row18909Orientation.signs 57 0x924121303210429621969165926392535362615265326591632132902130321063956194219461526532649163919261423121304296619461526532639164516390329021306194609364539253215361526052653263915021329021306194645392536532534163903290549143919031) = box18909_10_gram277_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x924121303210429621969165926392535362615265326591632132902130321063956194219461526532649163919261423121304296619461526532639164516390329021306194609364539253215361526052653263915021329021306194645392536532534163903290549143919031 box18909_10_gram277_run0_eq (box18909_10_gram277_run32_eq)

def box18909_10_gram277 : Tree 12 := .close 57 0x924121303210429621969165926392535362615265326591632132902130321063956194219461526532649163919261423121304296619461526532639164516390329021306194609364539253215361526052653263915021329021306194645392536532534163903290549143919031
private theorem box18909_10_gram277_checked : box18909_10_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram275_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram277_run (by decide +kernel)

def box18909_10_gram275 : Tree 12 := .split 5 0x63954395a19592539051 1 9 (97648398053122) box18909_10_gram276 box18909_10_gram277
private theorem box18909_10_gram275_checked : box18909_10_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram271_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram275_run box18909_10_gram275_left_eq box18909_10_gram275_right_eq box18909_10_gram276_checked box18909_10_gram277_checked

def box18909_10_gram271 : Tree 12 := .split 2 0x65936390 5 9 (114852909680595) box18909_10_gram272 box18909_10_gram275
private theorem box18909_10_gram271_checked : box18909_10_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram270_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram271_run box18909_10_gram271_left_eq box18909_10_gram271_right_eq box18909_10_gram272_checked box18909_10_gram275_checked

private def box18909_10_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram270_right.bind (run row18909Orientation.signs 3 0x439143959031))).map Grid.toRows)
private def box18909_10_gram278_run0 : Option (Grid 12) := box18909_10_gram278_run0Rows.map Grid.ofRows
private theorem box18909_10_gram278_run0_eq : (box18909_10_gram270_right.bind (run row18909Orientation.signs 3 0x439143959031)) = box18909_10_gram278_run0 := by decide +kernel

private theorem box18909_10_gram278_run : box18909_10_gram270_right.bind (run row18909Orientation.signs 3 0x439143959031) = box18909_10_gram278_run0 :=
  box18909_10_gram278_run0_eq

private def box18909_10_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram278_run0 0 0 5 9 (114852909680595) false).map Grid.toRows)
private def box18909_10_gram278_left : Option (Grid 12) := box18909_10_gram278_leftRows.map Grid.ofRows
private theorem box18909_10_gram278_left_eq : splitChild? row18909Orientation.signs box18909_10_gram278_run0 0 0 5 9 (114852909680595) false = box18909_10_gram278_left := by decide +kernel

private def box18909_10_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram278_run0 0 0 5 9 (114852909680595) true).map Grid.toRows)
private def box18909_10_gram278_right : Option (Grid 12) := box18909_10_gram278_rightRows.map Grid.ofRows
private theorem box18909_10_gram278_right_eq : splitChild? row18909Orientation.signs box18909_10_gram278_run0 0 0 5 9 (114852909680595) true = box18909_10_gram278_right := by decide +kernel

private def box18909_10_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram278_left.bind (run row18909Orientation.signs 32 0x21939253213032102193925321303210219392532130321021939253213032102193925321303210219392532130321021939253213032102130321021939253))).map Grid.toRows)
private def box18909_10_gram279_run0 : Option (Grid 12) := box18909_10_gram279_run0Rows.map Grid.ofRows
private theorem box18909_10_gram279_run0_eq : (box18909_10_gram278_left.bind (run row18909Orientation.signs 32 0x21939253213032102193925321303210219392532130321021939253213032102193925321303210219392532130321021939253213032102130321021939253)) = box18909_10_gram279_run0 := by decide +kernel

private theorem box18909_10_gram279_run : box18909_10_gram278_left.bind (run row18909Orientation.signs 32 0x21939253213032102193925321303210219392532130321021939253213032102193925321303210219392532130321021939253213032102130321021939253) = box18909_10_gram279_run0 :=
  box18909_10_gram279_run0_eq

private def box18909_10_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram279_run0 0 0 1 9 (97648398053122) false).map Grid.toRows)
private def box18909_10_gram279_left : Option (Grid 12) := box18909_10_gram279_leftRows.map Grid.ofRows
private theorem box18909_10_gram279_left_eq : splitChild? row18909Orientation.signs box18909_10_gram279_run0 0 0 1 9 (97648398053122) false = box18909_10_gram279_left := by decide +kernel

private def box18909_10_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram279_run0 0 0 1 9 (97648398053122) true).map Grid.toRows)
private def box18909_10_gram279_right : Option (Grid 12) := box18909_10_gram279_rightRows.map Grid.ofRows
private theorem box18909_10_gram279_right_eq : splitChild? row18909Orientation.signs box18909_10_gram279_run0 0 0 1 9 (97648398053122) true = box18909_10_gram279_right := by decide +kernel

private def box18909_10_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram279_left.bind (run row18909Orientation.signs 12 0x219661946493619363929231639021303210219392535391))).map Grid.toRows)
private def box18909_10_gram280_run0 : Option (Grid 12) := box18909_10_gram280_run0Rows.map Grid.ofRows
private theorem box18909_10_gram280_run0_eq : (box18909_10_gram279_left.bind (run row18909Orientation.signs 12 0x219661946493619363929231639021303210219392535391)) = box18909_10_gram280_run0 := by decide +kernel

private theorem box18909_10_gram280_run : box18909_10_gram279_left.bind (run row18909Orientation.signs 12 0x219661946493619363929231639021303210219392535391) = box18909_10_gram280_run0 :=
  box18909_10_gram280_run0_eq

def box18909_10_gram280 : Tree 12 := .close 12 0x219661946493619363929231639021303210219392535391
private theorem box18909_10_gram280_checked : box18909_10_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram279_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram280_run (by decide +kernel)

private def box18909_10_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram279_right.bind (run row18909Orientation.signs 32 0x9341432121303210429621966194619364539253639265326391639032902130321061946593649392532153609290515021639032902130321092532153605254915391439190519031502121303210))).map Grid.toRows)
private def box18909_10_gram281_run0 : Option (Grid 12) := box18909_10_gram281_run0Rows.map Grid.ofRows
private theorem box18909_10_gram281_run0_eq : (box18909_10_gram279_right.bind (run row18909Orientation.signs 32 0x9341432121303210429621966194619364539253639265326391639032902130321061946593649392532153609290515021639032902130321092532153605254915391439190519031502121303210)) = box18909_10_gram281_run0 := by decide +kernel

private def box18909_10_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram281_run0.bind (run row18909Orientation.signs 8 0x93414321213032104296219661946193))).map Grid.toRows)
private def box18909_10_gram281_run32 : Option (Grid 12) := box18909_10_gram281_run32Rows.map Grid.ofRows
private theorem box18909_10_gram281_run32_eq : (box18909_10_gram281_run0.bind (run row18909Orientation.signs 8 0x93414321213032104296219661946193)) = box18909_10_gram281_run32 := by decide +kernel

private theorem box18909_10_gram281_run : box18909_10_gram279_right.bind (run row18909Orientation.signs 40 0x9341432121303210429621966194619364539253639265326391639032902130321061946593649392532153609290515021639032902130321092532153605254915391439190519031502121303210) = box18909_10_gram281_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x9341432121303210429621966194619364539253639265326391639032902130321061946593649392532153609290515021639032902130321092532153605254915391439190519031502121303210 box18909_10_gram281_run0_eq (box18909_10_gram281_run32_eq)

def box18909_10_gram281 : Tree 12 := .close 40 0x9341432121303210429621966194619364539253639265326391639032902130321061946593649392532153609290515021639032902130321092532153605254915391439190519031502121303210
private theorem box18909_10_gram281_checked : box18909_10_gram281.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram279_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram281_run (by decide +kernel)

def box18909_10_gram279 : Tree 12 := .split 32 0x21939253213032102193925321303210219392532130321021939253213032102193925321303210219392532130321021939253213032102130321021939253 1 9 (97648398053122) box18909_10_gram280 box18909_10_gram281
private theorem box18909_10_gram279_checked : box18909_10_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram278_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram279_run box18909_10_gram279_left_eq box18909_10_gram279_right_eq box18909_10_gram280_checked box18909_10_gram281_checked

private def box18909_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram278_right.bind (run row18909Orientation.signs 32 0x94329341924132414231432121303210429621946451923142312130321042966194649321939253639261526532923163902130321021939253605290515021213032102193925321303210639565932193925354915391))).map Grid.toRows)
private def box18909_10_gram282_run0 : Option (Grid 12) := box18909_10_gram282_run0Rows.map Grid.ofRows
private theorem box18909_10_gram282_run0_eq : (box18909_10_gram278_right.bind (run row18909Orientation.signs 32 0x94329341924132414231432121303210429621946451923142312130321042966194649321939253639261526532923163902130321021939253605290515021213032102193925321303210639565932193925354915391)) = box18909_10_gram282_run0 := by decide +kernel

private def box18909_10_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram282_run0.bind (run row18909Orientation.signs 12 0x943293419241324142314321213032104296219464519231))).map Grid.toRows)
private def box18909_10_gram282_run32 : Option (Grid 12) := box18909_10_gram282_run32Rows.map Grid.ofRows
private theorem box18909_10_gram282_run32_eq : (box18909_10_gram282_run0.bind (run row18909Orientation.signs 12 0x943293419241324142314321213032104296219464519231)) = box18909_10_gram282_run32 := by decide +kernel

private theorem box18909_10_gram282_run : box18909_10_gram278_right.bind (run row18909Orientation.signs 44 0x94329341924132414231432121303210429621946451923142312130321042966194649321939253639261526532923163902130321021939253605290515021213032102193925321303210639565932193925354915391) = box18909_10_gram282_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x94329341924132414231432121303210429621946451923142312130321042966194649321939253639261526532923163902130321021939253605290515021213032102193925321303210639565932193925354915391 box18909_10_gram282_run0_eq (box18909_10_gram282_run32_eq)

def box18909_10_gram282 : Tree 12 := .close 44 0x94329341924132414231432121303210429621946451923142312130321042966194649321939253639261526532923163902130321021939253605290515021213032102193925321303210639565932193925354915391
private theorem box18909_10_gram282_checked : box18909_10_gram282.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram278_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram282_run (by decide +kernel)

def box18909_10_gram278 : Tree 12 := .split 3 0x439143959031 5 9 (114852909680595) box18909_10_gram279 box18909_10_gram282
private theorem box18909_10_gram278_checked : box18909_10_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram270_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram278_run box18909_10_gram278_left_eq box18909_10_gram278_right_eq box18909_10_gram279_checked box18909_10_gram282_checked

def box18909_10_gram270 : Tree 12 := .split 2 0x54919051 3 9 (-47336463770566) box18909_10_gram271 box18909_10_gram278
private theorem box18909_10_gram270_checked : box18909_10_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram269_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram270_run box18909_10_gram270_left_eq box18909_10_gram270_right_eq box18909_10_gram271_checked box18909_10_gram278_checked

private def box18909_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram269_right.bind (run row18909Orientation.signs 21 0x549143519051917465937491639091747491549191747491917474914371905198418194719491747491))).map Grid.toRows)
private def box18909_10_gram283_run0 : Option (Grid 12) := box18909_10_gram283_run0Rows.map Grid.ofRows
private theorem box18909_10_gram283_run0_eq : (box18909_10_gram269_right.bind (run row18909Orientation.signs 21 0x549143519051917465937491639091747491549191747491917474914371905198418194719491747491)) = box18909_10_gram283_run0 := by decide +kernel

private theorem box18909_10_gram283_run : box18909_10_gram269_right.bind (run row18909Orientation.signs 21 0x549143519051917465937491639091747491549191747491917474914371905198418194719491747491) = box18909_10_gram283_run0 :=
  box18909_10_gram283_run0_eq

private def box18909_10_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram283_run0 0 0 3 9 (-47336463770566) false).map Grid.toRows)
private def box18909_10_gram283_left : Option (Grid 12) := box18909_10_gram283_leftRows.map Grid.ofRows
private theorem box18909_10_gram283_left_eq : splitChild? row18909Orientation.signs box18909_10_gram283_run0 0 0 3 9 (-47336463770566) false = box18909_10_gram283_left := by decide +kernel

private def box18909_10_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram283_run0 0 0 3 9 (-47336463770566) true).map Grid.toRows)
private def box18909_10_gram283_right : Option (Grid 12) := box18909_10_gram283_rightRows.map Grid.ofRows
private theorem box18909_10_gram283_right_eq : splitChild? row18909Orientation.signs box18909_10_gram283_run0 0 0 3 9 (-47336463770566) true = box18909_10_gram283_right := by decide +kernel

private def box18909_10_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram283_left.bind (run row18909Orientation.signs 12 0x215363902130321021536052503163955341403143919031))).map Grid.toRows)
private def box18909_10_gram284_run0 : Option (Grid 12) := box18909_10_gram284_run0Rows.map Grid.ofRows
private theorem box18909_10_gram284_run0_eq : (box18909_10_gram283_left.bind (run row18909Orientation.signs 12 0x215363902130321021536052503163955341403143919031)) = box18909_10_gram284_run0 := by decide +kernel

private theorem box18909_10_gram284_run : box18909_10_gram283_left.bind (run row18909Orientation.signs 12 0x215363902130321021536052503163955341403143919031) = box18909_10_gram284_run0 :=
  box18909_10_gram284_run0_eq

private def box18909_10_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram284_run0 0 0 5 9 (114852909680595) false).map Grid.toRows)
private def box18909_10_gram284_left : Option (Grid 12) := box18909_10_gram284_leftRows.map Grid.ofRows
private theorem box18909_10_gram284_left_eq : splitChild? row18909Orientation.signs box18909_10_gram284_run0 0 0 5 9 (114852909680595) false = box18909_10_gram284_left := by decide +kernel

private def box18909_10_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram284_run0 0 0 5 9 (114852909680595) true).map Grid.toRows)
private def box18909_10_gram284_right : Option (Grid 12) := box18909_10_gram284_rightRows.map Grid.ofRows
private theorem box18909_10_gram284_right_eq : splitChild? row18909Orientation.signs box18909_10_gram284_run0 0 0 5 9 (114852909680595) true = box18909_10_gram284_right := by decide +kernel

private def box18909_10_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram284_left.bind (run row18909Orientation.signs 32 0x2165659461942194926364539253639243526152653254326391639032909240429661946453605265326391435190515031639032106194645392534253215365325491539190513210))).map Grid.toRows)
private def box18909_10_gram285_run0 : Option (Grid 12) := box18909_10_gram285_run0Rows.map Grid.ofRows
private theorem box18909_10_gram285_run0_eq : (box18909_10_gram284_left.bind (run row18909Orientation.signs 32 0x2165659461942194926364539253639243526152653254326391639032909240429661946453605265326391435190515031639032106194645392534253215365325491539190513210)) = box18909_10_gram285_run0 := by decide +kernel

private def box18909_10_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram285_run0.bind (run row18909Orientation.signs 5 0x21656594619421949263))).map Grid.toRows)
private def box18909_10_gram285_run32 : Option (Grid 12) := box18909_10_gram285_run32Rows.map Grid.ofRows
private theorem box18909_10_gram285_run32_eq : (box18909_10_gram285_run0.bind (run row18909Orientation.signs 5 0x21656594619421949263)) = box18909_10_gram285_run32 := by decide +kernel

private theorem box18909_10_gram285_run : box18909_10_gram284_left.bind (run row18909Orientation.signs 37 0x2165659461942194926364539253639243526152653254326391639032909240429661946453605265326391435190515031639032106194645392534253215365325491539190513210) = box18909_10_gram285_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x2165659461942194926364539253639243526152653254326391639032909240429661946453605265326391435190515031639032106194645392534253215365325491539190513210 box18909_10_gram285_run0_eq (box18909_10_gram285_run32_eq)

def box18909_10_gram285 : Tree 12 := .close 37 0x2165659461942194926364539253639243526152653254326391639032909240429661946453605265326391435190515031639032106194645392534253215365325491539190513210
private theorem box18909_10_gram285_checked : box18909_10_gram285.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram284_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram285_run (by decide +kernel)

private def box18909_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram284_right.bind (run row18909Orientation.signs 32 0x31203296219492535362632163902130321042962194926392536052632150216390213032104296219492539261605121303210429661942194615265326491647142316390429661947693645392536152605265327691639150312130321061946453215365325341639021303210639521535491905121303210))).map Grid.toRows)
private def box18909_10_gram286_run0 : Option (Grid 12) := box18909_10_gram286_run0Rows.map Grid.ofRows
private theorem box18909_10_gram286_run0_eq : (box18909_10_gram284_right.bind (run row18909Orientation.signs 32 0x31203296219492535362632163902130321042962194926392536052632150216390213032104296219492539261605121303210429661942194615265326491647142316390429661947693645392536152605265327691639150312130321061946453215365325341639021303210639521535491905121303210)) = box18909_10_gram286_run0 := by decide +kernel

private def box18909_10_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram286_run0.bind (run row18909Orientation.signs 30 0x312032962194925353626321639021303210429621949263925360526321502163902130321042962194925392616051213032104296619421946152))).map Grid.toRows)
private def box18909_10_gram286_run32 : Option (Grid 12) := box18909_10_gram286_run32Rows.map Grid.ofRows
private theorem box18909_10_gram286_run32_eq : (box18909_10_gram286_run0.bind (run row18909Orientation.signs 30 0x312032962194925353626321639021303210429621949263925360526321502163902130321042962194925392616051213032104296619421946152)) = box18909_10_gram286_run32 := by decide +kernel

private theorem box18909_10_gram286_run : box18909_10_gram284_right.bind (run row18909Orientation.signs 62 0x31203296219492535362632163902130321042962194926392536052632150216390213032104296219492539261605121303210429661942194615265326491647142316390429661947693645392536152605265327691639150312130321061946453215365325341639021303210639521535491905121303210) = box18909_10_gram286_run32 :=
  run_from_eq row18909Orientation.signs 32 30 0x31203296219492535362632163902130321042962194926392536052632150216390213032104296219492539261605121303210429661942194615265326491647142316390429661947693645392536152605265327691639150312130321061946453215365325341639021303210639521535491905121303210 box18909_10_gram286_run0_eq (box18909_10_gram286_run32_eq)

def box18909_10_gram286 : Tree 12 := .close 62 0x31203296219492535362632163902130321042962194926392536052632150216390213032104296219492539261605121303210429661942194615265326491647142316390429661947693645392536152605265327691639150312130321061946453215365325341639021303210639521535491905121303210
private theorem box18909_10_gram286_checked : box18909_10_gram286.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram284_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram286_run (by decide +kernel)

def box18909_10_gram284 : Tree 12 := .split 12 0x215363902130321021536052503163955341403143919031 5 9 (114852909680595) box18909_10_gram285 box18909_10_gram286
private theorem box18909_10_gram284_checked : box18909_10_gram284.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram283_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram284_run box18909_10_gram284_left_eq box18909_10_gram284_right_eq box18909_10_gram285_checked box18909_10_gram286_checked

private def box18909_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram283_right.bind (run row18909Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box18909_10_gram287_run0 : Option (Grid 12) := box18909_10_gram287_run0Rows.map Grid.ofRows
private theorem box18909_10_gram287_run0_eq : (box18909_10_gram283_right.bind (run row18909Orientation.signs 3 0x403143919031)) = box18909_10_gram287_run0 := by decide +kernel

private theorem box18909_10_gram287_run : box18909_10_gram283_right.bind (run row18909Orientation.signs 3 0x403143919031) = box18909_10_gram287_run0 :=
  box18909_10_gram287_run0_eq

private def box18909_10_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram287_run0 0 0 5 9 (114852909680595) false).map Grid.toRows)
private def box18909_10_gram287_left : Option (Grid 12) := box18909_10_gram287_leftRows.map Grid.ofRows
private theorem box18909_10_gram287_left_eq : splitChild? row18909Orientation.signs box18909_10_gram287_run0 0 0 5 9 (114852909680595) false = box18909_10_gram287_left := by decide +kernel

private def box18909_10_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram287_run0 0 0 5 9 (114852909680595) true).map Grid.toRows)
private def box18909_10_gram287_right : Option (Grid 12) := box18909_10_gram287_rightRows.map Grid.ofRows
private theorem box18909_10_gram287_right_eq : splitChild? row18909Orientation.signs box18909_10_gram287_run0 0 0 5 9 (114852909680595) true = box18909_10_gram287_right := by decide +kernel

private def box18909_10_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram287_left.bind (run row18909Orientation.signs 32 0x43212130321042962194645392536532639132909240429661946453653263914231639061946092649892538690329098408093925360929051504132909840925354919051))).map Grid.toRows)
private def box18909_10_gram288_run0 : Option (Grid 12) := box18909_10_gram288_run0Rows.map Grid.ofRows
private theorem box18909_10_gram288_run0_eq : (box18909_10_gram287_left.bind (run row18909Orientation.signs 32 0x43212130321042962194645392536532639132909240429661946453653263914231639061946092649892538690329098408093925360929051504132909840925354919051)) = box18909_10_gram288_run0 := by decide +kernel

private def box18909_10_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram288_run0.bind (run row18909Orientation.signs 3 0x432121303210))).map Grid.toRows)
private def box18909_10_gram288_run32 : Option (Grid 12) := box18909_10_gram288_run32Rows.map Grid.ofRows
private theorem box18909_10_gram288_run32_eq : (box18909_10_gram288_run0.bind (run row18909Orientation.signs 3 0x432121303210)) = box18909_10_gram288_run32 := by decide +kernel

private theorem box18909_10_gram288_run : box18909_10_gram287_left.bind (run row18909Orientation.signs 35 0x43212130321042962194645392536532639132909240429661946453653263914231639061946092649892538690329098408093925360929051504132909840925354919051) = box18909_10_gram288_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x43212130321042962194645392536532639132909240429661946453653263914231639061946092649892538690329098408093925360929051504132909840925354919051 box18909_10_gram288_run0_eq (box18909_10_gram288_run32_eq)

def box18909_10_gram288 : Tree 12 := .close 35 0x43212130321042962194645392536532639132909240429661946453653263914231639061946092649892538690329098408093925360929051504132909840925354919051
private theorem box18909_10_gram288_checked : box18909_10_gram288.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram287_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram288_run (by decide +kernel)

private def box18909_10_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram287_right.bind (run row18909Orientation.signs 11 0x90515021329092532153905150212130329063959253))).map Grid.toRows)
private def box18909_10_gram289_run0 : Option (Grid 12) := box18909_10_gram289_run0Rows.map Grid.ofRows
private theorem box18909_10_gram289_run0_eq : (box18909_10_gram287_right.bind (run row18909Orientation.signs 11 0x90515021329092532153905150212130329063959253)) = box18909_10_gram289_run0 := by decide +kernel

private theorem box18909_10_gram289_run : box18909_10_gram287_right.bind (run row18909Orientation.signs 11 0x90515021329092532153905150212130329063959253) = box18909_10_gram289_run0 :=
  box18909_10_gram289_run0_eq

private def box18909_10_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram289_run0 0 0 3 9 (-35871091317408) false).map Grid.toRows)
private def box18909_10_gram289_left : Option (Grid 12) := box18909_10_gram289_leftRows.map Grid.ofRows
private theorem box18909_10_gram289_left_eq : splitChild? row18909Orientation.signs box18909_10_gram289_run0 0 0 3 9 (-35871091317408) false = box18909_10_gram289_left := by decide +kernel

private def box18909_10_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram289_run0 0 0 3 9 (-35871091317408) true).map Grid.toRows)
private def box18909_10_gram289_right : Option (Grid 12) := box18909_10_gram289_rightRows.map Grid.ofRows
private theorem box18909_10_gram289_right_eq : splitChild? row18909Orientation.signs box18909_10_gram289_run0 0 0 3 9 (-35871091317408) true = box18909_10_gram289_right := by decide +kernel

private def box18909_10_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram289_left.bind (run row18909Orientation.signs 32 0x90525042905192414031432150212130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130))).map Grid.toRows)
private def box18909_10_gram290_run0 : Option (Grid 12) := box18909_10_gram290_run0Rows.map Grid.ofRows
private theorem box18909_10_gram290_run0_eq : (box18909_10_gram289_left.bind (run row18909Orientation.signs 32 0x90525042905192414031432150212130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130)) = box18909_10_gram290_run0 := by decide +kernel

private def box18909_10_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram290_run0.bind (run row18909Orientation.signs 6 0x905250429051924140314321))).map Grid.toRows)
private def box18909_10_gram290_run32 : Option (Grid 12) := box18909_10_gram290_run32Rows.map Grid.ofRows
private theorem box18909_10_gram290_run32_eq : (box18909_10_gram290_run0.bind (run row18909Orientation.signs 6 0x905250429051924140314321)) = box18909_10_gram290_run32 := by decide +kernel

private theorem box18909_10_gram290_run : box18909_10_gram289_left.bind (run row18909Orientation.signs 38 0x90525042905192414031432150212130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130) = box18909_10_gram290_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x90525042905192414031432150212130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130 box18909_10_gram290_run0_eq (box18909_10_gram290_run32_eq)

def box18909_10_gram290 : Tree 12 := .close 38 0x90525042905192414031432150212130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130
private theorem box18909_10_gram290_checked : box18909_10_gram290.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram289_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram290_run (by decide +kernel)

private def box18909_10_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram289_right.bind (run row18909Orientation.signs 23 0x43212130321042962194645392536532639142313290213042966194645392536532639032909253605243919031))).map Grid.toRows)
private def box18909_10_gram291_run0 : Option (Grid 12) := box18909_10_gram291_run0Rows.map Grid.ofRows
private theorem box18909_10_gram291_run0_eq : (box18909_10_gram289_right.bind (run row18909Orientation.signs 23 0x43212130321042962194645392536532639142313290213042966194645392536532639032909253605243919031)) = box18909_10_gram291_run0 := by decide +kernel

private theorem box18909_10_gram291_run : box18909_10_gram289_right.bind (run row18909Orientation.signs 23 0x43212130321042962194645392536532639142313290213042966194645392536532639032909253605243919031) = box18909_10_gram291_run0 :=
  box18909_10_gram291_run0_eq

def box18909_10_gram291 : Tree 12 := .close 23 0x43212130321042962194645392536532639142313290213042966194645392536532639032909253605243919031
private theorem box18909_10_gram291_checked : box18909_10_gram291.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram289_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram291_run (by decide +kernel)

def box18909_10_gram289 : Tree 12 := .split 11 0x90515021329092532153905150212130329063959253 3 9 (-35871091317408) box18909_10_gram290 box18909_10_gram291
private theorem box18909_10_gram289_checked : box18909_10_gram289.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram287_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram289_run box18909_10_gram289_left_eq box18909_10_gram289_right_eq box18909_10_gram290_checked box18909_10_gram291_checked

def box18909_10_gram287 : Tree 12 := .split 3 0x403143919031 5 9 (114852909680595) box18909_10_gram288 box18909_10_gram289
private theorem box18909_10_gram287_checked : box18909_10_gram287.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram283_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram287_run box18909_10_gram287_left_eq box18909_10_gram287_right_eq box18909_10_gram288_checked box18909_10_gram289_checked

def box18909_10_gram283 : Tree 12 := .split 21 0x549143519051917465937491639091747491549191747491917474914371905198418194719491747491 3 9 (-47336463770566) box18909_10_gram284 box18909_10_gram287
private theorem box18909_10_gram283_checked : box18909_10_gram283.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram269_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram283_run box18909_10_gram283_left_eq box18909_10_gram283_right_eq box18909_10_gram284_checked box18909_10_gram287_checked

def box18909_10_gram269 : Tree 12 := .split 0 0x0 1 9 (111310876229380) box18909_10_gram270 box18909_10_gram283
theorem box18909_10_gram269_checked : box18909_10_gram269.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram251_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram269_run box18909_10_gram269_left_eq box18909_10_gram269_right_eq box18909_10_gram270_checked box18909_10_gram283_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
