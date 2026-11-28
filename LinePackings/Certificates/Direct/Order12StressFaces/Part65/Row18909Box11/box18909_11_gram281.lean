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
private theorem box18909_11_gram281_run : box18909_11_gram263_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram263_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram263_right

private def box18909_11_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram263_right 0 0 1 9 (111461825215968) false).map Grid.toRows)
private def box18909_11_gram281_left : Option (Grid 12) := box18909_11_gram281_leftRows.map Grid.ofRows
private theorem box18909_11_gram281_left_eq : splitChild? row18909Orientation.signs box18909_11_gram263_right 0 0 1 9 (111461825215968) false = box18909_11_gram281_left := by decide +kernel

private def box18909_11_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram263_right 0 0 1 9 (111461825215968) true).map Grid.toRows)
private def box18909_11_gram281_right : Option (Grid 12) := box18909_11_gram281_rightRows.map Grid.ofRows
private theorem box18909_11_gram281_right_eq : splitChild? row18909Orientation.signs box18909_11_gram263_right 0 0 1 9 (111461825215968) true = box18909_11_gram281_right := by decide +kernel

private def box18909_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram281_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_11_gram282_run0 : Option (Grid 12) := box18909_11_gram282_run0Rows.map Grid.ofRows
private theorem box18909_11_gram282_run0_eq : (box18909_11_gram281_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_11_gram282_run0 := by decide +kernel

private theorem box18909_11_gram282_run : box18909_11_gram281_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_11_gram282_run0 :=
  box18909_11_gram282_run0_eq

private def box18909_11_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram282_run0 0 0 3 9 (-48336613357175) false).map Grid.toRows)
private def box18909_11_gram282_left : Option (Grid 12) := box18909_11_gram282_leftRows.map Grid.ofRows
private theorem box18909_11_gram282_left_eq : splitChild? row18909Orientation.signs box18909_11_gram282_run0 0 0 3 9 (-48336613357175) false = box18909_11_gram282_left := by decide +kernel

private def box18909_11_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram282_run0 0 0 3 9 (-48336613357175) true).map Grid.toRows)
private def box18909_11_gram282_right : Option (Grid 12) := box18909_11_gram282_rightRows.map Grid.ofRows
private theorem box18909_11_gram282_right_eq : splitChild? row18909Orientation.signs box18909_11_gram282_run0 0 0 3 9 (-48336613357175) true = box18909_11_gram282_right := by decide +kernel

private def box18909_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram282_left.bind (run row18909Orientation.signs 1 0x6593))).map Grid.toRows)
private def box18909_11_gram283_run0 : Option (Grid 12) := box18909_11_gram283_run0Rows.map Grid.ofRows
private theorem box18909_11_gram283_run0_eq : (box18909_11_gram282_left.bind (run row18909Orientation.signs 1 0x6593)) = box18909_11_gram283_run0 := by decide +kernel

private theorem box18909_11_gram283_run : box18909_11_gram282_left.bind (run row18909Orientation.signs 1 0x6593) = box18909_11_gram283_run0 :=
  box18909_11_gram283_run0_eq

private def box18909_11_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram283_run0 0 0 5 9 (115692189374333) false).map Grid.toRows)
private def box18909_11_gram283_left : Option (Grid 12) := box18909_11_gram283_leftRows.map Grid.ofRows
private theorem box18909_11_gram283_left_eq : splitChild? row18909Orientation.signs box18909_11_gram283_run0 0 0 5 9 (115692189374333) false = box18909_11_gram283_left := by decide +kernel

private def box18909_11_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram283_run0 0 0 5 9 (115692189374333) true).map Grid.toRows)
private def box18909_11_gram283_right : Option (Grid 12) := box18909_11_gram283_rightRows.map Grid.ofRows
private theorem box18909_11_gram283_right_eq : splitChild? row18909Orientation.signs box18909_11_gram283_run0 0 0 5 9 (115692189374333) true = box18909_11_gram283_right := by decide +kernel

private def box18909_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram283_left.bind (run row18909Orientation.signs 4 0x6395439592539051))).map Grid.toRows)
private def box18909_11_gram284_run0 : Option (Grid 12) := box18909_11_gram284_run0Rows.map Grid.ofRows
private theorem box18909_11_gram284_run0_eq : (box18909_11_gram283_left.bind (run row18909Orientation.signs 4 0x6395439592539051)) = box18909_11_gram284_run0 := by decide +kernel

private theorem box18909_11_gram284_run : box18909_11_gram283_left.bind (run row18909Orientation.signs 4 0x6395439592539051) = box18909_11_gram284_run0 :=
  box18909_11_gram284_run0_eq

private def box18909_11_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram284_run0 0 0 1 9 (97996411221940) false).map Grid.toRows)
private def box18909_11_gram284_left : Option (Grid 12) := box18909_11_gram284_leftRows.map Grid.ofRows
private theorem box18909_11_gram284_left_eq : splitChild? row18909Orientation.signs box18909_11_gram284_run0 0 0 1 9 (97996411221940) false = box18909_11_gram284_left := by decide +kernel

private def box18909_11_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram284_run0 0 0 1 9 (97996411221940) true).map Grid.toRows)
private def box18909_11_gram284_right : Option (Grid 12) := box18909_11_gram284_rightRows.map Grid.ofRows
private theorem box18909_11_gram284_right_eq : splitChild? row18909Orientation.signs box18909_11_gram284_run0 0 0 1 9 (97996411221940) true = box18909_11_gram284_right := by decide +kernel

private def box18909_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram284_left.bind (run row18909Orientation.signs 32 0x4321213032104296219661956194925365326391926164512130321021966194645392536152653263916390329061946453605265326391905150212130619464539253653263903290549143919031))).map Grid.toRows)
private def box18909_11_gram285_run0 : Option (Grid 12) := box18909_11_gram285_run0Rows.map Grid.ofRows
private theorem box18909_11_gram285_run0_eq : (box18909_11_gram284_left.bind (run row18909Orientation.signs 32 0x4321213032104296219661956194925365326391926164512130321021966194645392536152653263916390329061946453605265326391905150212130619464539253653263903290549143919031)) = box18909_11_gram285_run0 := by decide +kernel

private def box18909_11_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram285_run0.bind (run row18909Orientation.signs 8 0x43212130321042962196619561949253))).map Grid.toRows)
private def box18909_11_gram285_run32 : Option (Grid 12) := box18909_11_gram285_run32Rows.map Grid.ofRows
private theorem box18909_11_gram285_run32_eq : (box18909_11_gram285_run0.bind (run row18909Orientation.signs 8 0x43212130321042962196619561949253)) = box18909_11_gram285_run32 := by decide +kernel

private theorem box18909_11_gram285_run : box18909_11_gram284_left.bind (run row18909Orientation.signs 40 0x4321213032104296219661956194925365326391926164512130321021966194645392536152653263916390329061946453605265326391905150212130619464539253653263903290549143919031) = box18909_11_gram285_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x4321213032104296219661956194925365326391926164512130321021966194645392536152653263916390329061946453605265326391905150212130619464539253653263903290549143919031 box18909_11_gram285_run0_eq (box18909_11_gram285_run32_eq)

def box18909_11_gram285 : Tree 12 := .close 40 0x4321213032104296219661956194925365326391926164512130321021966194645392536152653263916390329061946453605265326391905150212130619464539253653263903290549143919031
private theorem box18909_11_gram285_checked : box18909_11_gram285.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram284_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram285_run (by decide +kernel)

private def box18909_11_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram284_right.bind (run row18909Orientation.signs 32 0x3120219661959165619492536532649163919261645163903210219661946453615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031))).map Grid.toRows)
private def box18909_11_gram286_run0 : Option (Grid 12) := box18909_11_gram286_run0Rows.map Grid.ofRows
private theorem box18909_11_gram286_run0_eq : (box18909_11_gram284_right.bind (run row18909Orientation.signs 32 0x3120219661959165619492536532649163919261645163903210219661946453615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031)) = box18909_11_gram286_run0 := by decide +kernel

private def box18909_11_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram286_run0.bind (run row18909Orientation.signs 11 0x31202196619591656194925365326491639192616451))).map Grid.toRows)
private def box18909_11_gram286_run32 : Option (Grid 12) := box18909_11_gram286_run32Rows.map Grid.ofRows
private theorem box18909_11_gram286_run32_eq : (box18909_11_gram286_run0.bind (run row18909Orientation.signs 11 0x31202196619591656194925365326491639192616451)) = box18909_11_gram286_run32 := by decide +kernel

private theorem box18909_11_gram286_run : box18909_11_gram284_right.bind (run row18909Orientation.signs 43 0x3120219661959165619492536532649163919261645163903210219661946453615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031) = box18909_11_gram286_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x3120219661959165619492536532649163919261645163903210219661946453615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031 box18909_11_gram286_run0_eq (box18909_11_gram286_run32_eq)

def box18909_11_gram286 : Tree 12 := .close 43 0x3120219661959165619492536532649163919261645163903210219661946453615260526532639150316390329021306194645392536052653253415021639032902130321063959253215354915391439190519031
private theorem box18909_11_gram286_checked : box18909_11_gram286.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram284_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram286_run (by decide +kernel)

def box18909_11_gram284 : Tree 12 := .split 4 0x6395439592539051 1 9 (97996411221940) box18909_11_gram285 box18909_11_gram286
private theorem box18909_11_gram284_checked : box18909_11_gram284.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram283_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram284_run box18909_11_gram284_left_eq box18909_11_gram284_right_eq box18909_11_gram285_checked box18909_11_gram286_checked

private def box18909_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram283_right.bind (run row18909Orientation.signs 3 0x63954395a195))).map Grid.toRows)
private def box18909_11_gram287_run0 : Option (Grid 12) := box18909_11_gram287_run0Rows.map Grid.ofRows
private theorem box18909_11_gram287_run0_eq : (box18909_11_gram283_right.bind (run row18909Orientation.signs 3 0x63954395a195)) = box18909_11_gram287_run0 := by decide +kernel

private theorem box18909_11_gram287_run : box18909_11_gram283_right.bind (run row18909Orientation.signs 3 0x63954395a195) = box18909_11_gram287_run0 :=
  box18909_11_gram287_run0_eq

private def box18909_11_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram287_run0 0 0 1 9 (97996411221940) false).map Grid.toRows)
private def box18909_11_gram287_left : Option (Grid 12) := box18909_11_gram287_leftRows.map Grid.ofRows
private theorem box18909_11_gram287_left_eq : splitChild? row18909Orientation.signs box18909_11_gram287_run0 0 0 1 9 (97996411221940) false = box18909_11_gram287_left := by decide +kernel

private def box18909_11_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram287_run0 0 0 1 9 (97996411221940) true).map Grid.toRows)
private def box18909_11_gram287_right : Option (Grid 12) := box18909_11_gram287_rightRows.map Grid.ofRows
private theorem box18909_11_gram287_right_eq : splitChild? row18909Orientation.signs box18909_11_gram287_run0 0 0 1 9 (97996411221940) true = box18909_11_gram287_right := by decide +kernel

private def box18909_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram287_left.bind (run row18909Orientation.signs 32 0x9632639132919261923163212130321091652193926361526532639163212130321061942193615265326391926164513290213032106194925321536152653264a1a691a4916391a97190515021639021303210a495a195619464532153615260526532a971a4715021639021303210a19571932153549153914391a9719031))).map Grid.toRows)
private def box18909_11_gram288_run0 : Option (Grid 12) := box18909_11_gram288_run0Rows.map Grid.ofRows
private theorem box18909_11_gram288_run0_eq : (box18909_11_gram287_left.bind (run row18909Orientation.signs 32 0x9632639132919261923163212130321091652193926361526532639163212130321061942193615265326391926164513290213032106194925321536152653264a1a691a4916391a97190515021639021303210a495a195619464532153615260526532a971a4715021639021303210a19571932153549153914391a9719031)) = box18909_11_gram288_run0 := by decide +kernel

private def box18909_11_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram288_run0.bind (run row18909Orientation.signs 32 0x96326391329192619231632121303210916521939263615265326391632121303210619421936152653263919261645132902130321061949253215361526532))).map Grid.toRows)
private def box18909_11_gram288_run32 : Option (Grid 12) := box18909_11_gram288_run32Rows.map Grid.ofRows
private theorem box18909_11_gram288_run32_eq : (box18909_11_gram288_run0.bind (run row18909Orientation.signs 32 0x96326391329192619231632121303210916521939263615265326391632121303210619421936152653263919261645132902130321061949253215361526532)) = box18909_11_gram288_run32 := by decide +kernel

private theorem box18909_11_gram288_run : box18909_11_gram287_left.bind (run row18909Orientation.signs 64 0x9632639132919261923163212130321091652193926361526532639163212130321061942193615265326391926164513290213032106194925321536152653264a1a691a4916391a97190515021639021303210a495a195619464532153615260526532a971a4715021639021303210a19571932153549153914391a9719031) = box18909_11_gram288_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x9632639132919261923163212130321091652193926361526532639163212130321061942193615265326391926164513290213032106194925321536152653264a1a691a4916391a97190515021639021303210a495a195619464532153615260526532a971a4715021639021303210a19571932153549153914391a9719031 box18909_11_gram288_run0_eq (box18909_11_gram288_run32_eq)

def box18909_11_gram288 : Tree 12 := .close 64 0x9632639132919261923163212130321091652193926361526532639163212130321061942193615265326391926164513290213032106194925321536152653264a1a691a4916391a97190515021639021303210a495a195619464532153615260526532a971a4715021639021303210a19571932153549153914391a9719031
private theorem box18909_11_gram288_checked : box18909_11_gram288.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram287_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram288_run (by decide +kernel)

private def box18909_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram287_right.bind (run row18909Orientation.signs 32 0x60526591603163215021213032106395219492639253506261526532423160316321329021304296639592639253653263916321329021306152653263919261329021306194615265326391926164516390329021306194609392536152605265326391645150213290213061946453925321536152653263913290619464539253653253416390549143919031))).map Grid.toRows)
private def box18909_11_gram289_run0 : Option (Grid 12) := box18909_11_gram289_run0Rows.map Grid.ofRows
private theorem box18909_11_gram289_run0_eq : (box18909_11_gram287_right.bind (run row18909Orientation.signs 32 0x60526591603163215021213032106395219492639253506261526532423160316321329021304296639592639253653263916321329021306152653263919261329021306194615265326391926164516390329021306194609392536152605265326391645150213290213061946453925321536152653263913290619464539253653253416390549143919031)) = box18909_11_gram289_run0 := by decide +kernel

private def box18909_11_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram289_run0.bind (run row18909Orientation.signs 32 0x605265916031632150212130321063952194926392535062615265324231603163213290213042966395926392536532639163213290213061526532639192613290213061946152653263919261))).map Grid.toRows)
private def box18909_11_gram289_run32 : Option (Grid 12) := box18909_11_gram289_run32Rows.map Grid.ofRows
private theorem box18909_11_gram289_run32_eq : (box18909_11_gram289_run0.bind (run row18909Orientation.signs 32 0x605265916031632150212130321063952194926392535062615265324231603163213290213042966395926392536532639163213290213061526532639192613290213061946152653263919261)) = box18909_11_gram289_run32 := by decide +kernel

private def box18909_11_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram289_run32.bind (run row18909Orientation.signs 7 0x6052659160316321502121303210))).map Grid.toRows)
private def box18909_11_gram289_run64 : Option (Grid 12) := box18909_11_gram289_run64Rows.map Grid.ofRows
private theorem box18909_11_gram289_run64_eq : (box18909_11_gram289_run32.bind (run row18909Orientation.signs 7 0x6052659160316321502121303210)) = box18909_11_gram289_run64 := by decide +kernel

private theorem box18909_11_gram289_run : box18909_11_gram287_right.bind (run row18909Orientation.signs 71 0x60526591603163215021213032106395219492639253506261526532423160316321329021304296639592639253653263916321329021306152653263919261329021306194615265326391926164516390329021306194609392536152605265326391645150213290213061946453925321536152653263913290619464539253653253416390549143919031) = box18909_11_gram289_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x60526591603163215021213032106395219492639253506261526532423160316321329021304296639592639253653263916321329021306152653263919261329021306194615265326391926164516390329021306194609392536152605265326391645150213290213061946453925321536152653263913290619464539253653253416390549143919031 box18909_11_gram289_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x605265916031632150212130321063952194926392535062615265324231603163213290213042966395926392536532639163213290213061526532639192613290213061946152653263919261 box18909_11_gram289_run32_eq (box18909_11_gram289_run64_eq))

def box18909_11_gram289 : Tree 12 := .close 71 0x60526591603163215021213032106395219492639253506261526532423160316321329021304296639592639253653263916321329021306152653263919261329021306194615265326391926164516390329021306194609392536152605265326391645150213290213061946453925321536152653263913290619464539253653253416390549143919031
private theorem box18909_11_gram289_checked : box18909_11_gram289.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram287_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram289_run (by decide +kernel)

def box18909_11_gram287 : Tree 12 := .split 3 0x63954395a195 1 9 (97996411221940) box18909_11_gram288 box18909_11_gram289
private theorem box18909_11_gram287_checked : box18909_11_gram287.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram283_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram287_run box18909_11_gram287_left_eq box18909_11_gram287_right_eq box18909_11_gram288_checked box18909_11_gram289_checked

def box18909_11_gram283 : Tree 12 := .split 1 0x6593 5 9 (115692189374333) box18909_11_gram284 box18909_11_gram287
private theorem box18909_11_gram283_checked : box18909_11_gram283.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram282_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram283_run box18909_11_gram283_left_eq box18909_11_gram283_right_eq box18909_11_gram284_checked box18909_11_gram287_checked

private def box18909_11_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram282_right.bind (run row18909Orientation.signs 20 0x21932130321021939253213032102193925321303210219392534391213032104395219392539031))).map Grid.toRows)
private def box18909_11_gram290_run0 : Option (Grid 12) := box18909_11_gram290_run0Rows.map Grid.ofRows
private theorem box18909_11_gram290_run0_eq : (box18909_11_gram282_right.bind (run row18909Orientation.signs 20 0x21932130321021939253213032102193925321303210219392534391213032104395219392539031)) = box18909_11_gram290_run0 := by decide +kernel

private theorem box18909_11_gram290_run : box18909_11_gram282_right.bind (run row18909Orientation.signs 20 0x21932130321021939253213032102193925321303210219392534391213032104395219392539031) = box18909_11_gram290_run0 :=
  box18909_11_gram290_run0_eq

private def box18909_11_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram290_run0 0 0 5 9 (115692189374333) false).map Grid.toRows)
private def box18909_11_gram290_left : Option (Grid 12) := box18909_11_gram290_leftRows.map Grid.ofRows
private theorem box18909_11_gram290_left_eq : splitChild? row18909Orientation.signs box18909_11_gram290_run0 0 0 5 9 (115692189374333) false = box18909_11_gram290_left := by decide +kernel

private def box18909_11_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram290_run0 0 0 5 9 (115692189374333) true).map Grid.toRows)
private def box18909_11_gram290_right : Option (Grid 12) := box18909_11_gram290_rightRows.map Grid.ofRows
private theorem box18909_11_gram290_right_eq : splitChild? row18909Orientation.signs box18909_11_gram290_run0 0 0 5 9 (115692189374333) true = box18909_11_gram290_right := by decide +kernel

private def box18909_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram290_left.bind (run row18909Orientation.signs 21 0x219392532130321021939253213032102193925332102193925321303210219392532130321021939253))).map Grid.toRows)
private def box18909_11_gram291_run0 : Option (Grid 12) := box18909_11_gram291_run0Rows.map Grid.ofRows
private theorem box18909_11_gram291_run0_eq : (box18909_11_gram290_left.bind (run row18909Orientation.signs 21 0x219392532130321021939253213032102193925332102193925321303210219392532130321021939253)) = box18909_11_gram291_run0 := by decide +kernel

private theorem box18909_11_gram291_run : box18909_11_gram290_left.bind (run row18909Orientation.signs 21 0x219392532130321021939253213032102193925332102193925321303210219392532130321021939253) = box18909_11_gram291_run0 :=
  box18909_11_gram291_run0_eq

private def box18909_11_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram291_run0 0 0 1 9 (97996411221940) false).map Grid.toRows)
private def box18909_11_gram291_left : Option (Grid 12) := box18909_11_gram291_leftRows.map Grid.ofRows
private theorem box18909_11_gram291_left_eq : splitChild? row18909Orientation.signs box18909_11_gram291_run0 0 0 1 9 (97996411221940) false = box18909_11_gram291_left := by decide +kernel

private def box18909_11_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram291_run0 0 0 1 9 (97996411221940) true).map Grid.toRows)
private def box18909_11_gram291_right : Option (Grid 12) := box18909_11_gram291_rightRows.map Grid.ofRows
private theorem box18909_11_gram291_right_eq : splitChild? row18909Orientation.signs box18909_11_gram291_run0 0 0 1 9 (97996411221940) true = box18909_11_gram291_right := by decide +kernel

private def box18909_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram291_left.bind (run row18909Orientation.signs 12 0x429664936392925192314231639021303210219392535391))).map Grid.toRows)
private def box18909_11_gram292_run0 : Option (Grid 12) := box18909_11_gram292_run0Rows.map Grid.ofRows
private theorem box18909_11_gram292_run0_eq : (box18909_11_gram291_left.bind (run row18909Orientation.signs 12 0x429664936392925192314231639021303210219392535391)) = box18909_11_gram292_run0 := by decide +kernel

private theorem box18909_11_gram292_run : box18909_11_gram291_left.bind (run row18909Orientation.signs 12 0x429664936392925192314231639021303210219392535391) = box18909_11_gram292_run0 :=
  box18909_11_gram292_run0_eq

def box18909_11_gram292 : Tree 12 := .close 12 0x429664936392925192314231639021303210219392535391
private theorem box18909_11_gram292_checked : box18909_11_gram292.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram291_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram292_run (by decide +kernel)

private def box18909_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram291_right.bind (run row18909Orientation.signs 32 0x2196619591656194926364539253615265326391934132414321213032104296219661946453925361526532639142316390329021306194645392536092653263919051502163903290213061946593649392532153609290515021639032902130925321536052905150213290213032109253215354915391439190519031502121303210))).map Grid.toRows)
private def box18909_11_gram293_run0 : Option (Grid 12) := box18909_11_gram293_run0Rows.map Grid.ofRows
private theorem box18909_11_gram293_run0_eq : (box18909_11_gram291_right.bind (run row18909Orientation.signs 32 0x2196619591656194926364539253615265326391934132414321213032104296219661946453925361526532639142316390329021306194645392536092653263919051502163903290213061946593649392532153609290515021639032902130925321536052905150213290213032109253215354915391439190519031502121303210)) = box18909_11_gram293_run0 := by decide +kernel

private def box18909_11_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram293_run0.bind (run row18909Orientation.signs 32 0x21966195916561949263645392536152653263919341324143212130321042962196619464539253615265326391423163903290213061946453925360926532639190515021))).map Grid.toRows)
private def box18909_11_gram293_run32 : Option (Grid 12) := box18909_11_gram293_run32Rows.map Grid.ofRows
private theorem box18909_11_gram293_run32_eq : (box18909_11_gram293_run0.bind (run row18909Orientation.signs 32 0x21966195916561949263645392536152653263919341324143212130321042962196619464539253615265326391423163903290213061946453925360926532639190515021)) = box18909_11_gram293_run32 := by decide +kernel

private def box18909_11_gram293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram293_run32.bind (run row18909Orientation.signs 3 0x219661959165))).map Grid.toRows)
private def box18909_11_gram293_run64 : Option (Grid 12) := box18909_11_gram293_run64Rows.map Grid.ofRows
private theorem box18909_11_gram293_run64_eq : (box18909_11_gram293_run32.bind (run row18909Orientation.signs 3 0x219661959165)) = box18909_11_gram293_run64 := by decide +kernel

private theorem box18909_11_gram293_run : box18909_11_gram291_right.bind (run row18909Orientation.signs 67 0x2196619591656194926364539253615265326391934132414321213032104296219661946453925361526532639142316390329021306194645392536092653263919051502163903290213061946593649392532153609290515021639032902130925321536052905150213290213032109253215354915391439190519031502121303210) = box18909_11_gram293_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x2196619591656194926364539253615265326391934132414321213032104296219661946453925361526532639142316390329021306194645392536092653263919051502163903290213061946593649392532153609290515021639032902130925321536052905150213290213032109253215354915391439190519031502121303210 box18909_11_gram293_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x21966195916561949263645392536152653263919341324143212130321042962196619464539253615265326391423163903290213061946453925360926532639190515021 box18909_11_gram293_run32_eq (box18909_11_gram293_run64_eq))

def box18909_11_gram293 : Tree 12 := .close 67 0x2196619591656194926364539253615265326391934132414321213032104296219661946453925361526532639142316390329021306194645392536092653263919051502163903290213061946593649392532153609290515021639032902130925321536052905150213290213032109253215354915391439190519031502121303210
private theorem box18909_11_gram293_checked : box18909_11_gram293.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram291_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram293_run (by decide +kernel)

def box18909_11_gram291 : Tree 12 := .split 21 0x219392532130321021939253213032102193925332102193925321303210219392532130321021939253 1 9 (97996411221940) box18909_11_gram292 box18909_11_gram293
private theorem box18909_11_gram291_checked : box18909_11_gram291.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram290_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram291_run box18909_11_gram291_left_eq box18909_11_gram291_right_eq box18909_11_gram292_checked box18909_11_gram293_checked

private def box18909_11_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram290_right.bind (run row18909Orientation.signs 32 0x40939043906260426432639160519341423140314321213032104296619465326391645192314231213032106194219392536431619461526532643163902130321061946493219392536092615260526532905192315021639021303210219392536092605290519231502121303210219392532130321063956593219392535491539121303210))).map Grid.toRows)
private def box18909_11_gram294_run0 : Option (Grid 12) := box18909_11_gram294_run0Rows.map Grid.ofRows
private theorem box18909_11_gram294_run0_eq : (box18909_11_gram290_right.bind (run row18909Orientation.signs 32 0x40939043906260426432639160519341423140314321213032104296619465326391645192314231213032106194219392536431619461526532643163902130321061946493219392536092615260526532905192315021639021303210219392536092605290519231502121303210219392532130321063956593219392535491539121303210)) = box18909_11_gram294_run0 := by decide +kernel

private def box18909_11_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram294_run0.bind (run row18909Orientation.signs 32 0x409390439062604264326391605193414231403143212130321042966194653263916451923142312130321061942193925364316194615265326431639021303210619464932193))).map Grid.toRows)
private def box18909_11_gram294_run32 : Option (Grid 12) := box18909_11_gram294_run32Rows.map Grid.ofRows
private theorem box18909_11_gram294_run32_eq : (box18909_11_gram294_run0.bind (run row18909Orientation.signs 32 0x409390439062604264326391605193414231403143212130321042966194653263916451923142312130321061942193925364316194615265326431639021303210619464932193)) = box18909_11_gram294_run32 := by decide +kernel

private def box18909_11_gram294_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram294_run32.bind (run row18909Orientation.signs 4 0x4093904390626042))).map Grid.toRows)
private def box18909_11_gram294_run64 : Option (Grid 12) := box18909_11_gram294_run64Rows.map Grid.ofRows
private theorem box18909_11_gram294_run64_eq : (box18909_11_gram294_run32.bind (run row18909Orientation.signs 4 0x4093904390626042)) = box18909_11_gram294_run64 := by decide +kernel

private theorem box18909_11_gram294_run : box18909_11_gram290_right.bind (run row18909Orientation.signs 68 0x40939043906260426432639160519341423140314321213032104296619465326391645192314231213032106194219392536431619461526532643163902130321061946493219392536092615260526532905192315021639021303210219392536092605290519231502121303210219392532130321063956593219392535491539121303210) = box18909_11_gram294_run64 :=
  run_from_eq row18909Orientation.signs 32 36 0x40939043906260426432639160519341423140314321213032104296619465326391645192314231213032106194219392536431619461526532643163902130321061946493219392536092615260526532905192315021639021303210219392536092605290519231502121303210219392532130321063956593219392535491539121303210 box18909_11_gram294_run0_eq (run_from_eq row18909Orientation.signs 32 4 0x409390439062604264326391605193414231403143212130321042966194653263916451923142312130321061942193925364316194615265326431639021303210619464932193 box18909_11_gram294_run32_eq (box18909_11_gram294_run64_eq))

def box18909_11_gram294 : Tree 12 := .close 68 0x40939043906260426432639160519341423140314321213032104296619465326391645192314231213032106194219392536431619461526532643163902130321061946493219392536092615260526532905192315021639021303210219392536092605290519231502121303210219392532130321063956593219392535491539121303210
private theorem box18909_11_gram294_checked : box18909_11_gram294.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram290_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram294_run (by decide +kernel)

def box18909_11_gram290 : Tree 12 := .split 20 0x21932130321021939253213032102193925321303210219392534391213032104395219392539031 5 9 (115692189374333) box18909_11_gram291 box18909_11_gram294
private theorem box18909_11_gram290_checked : box18909_11_gram290.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram282_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram290_run box18909_11_gram290_left_eq box18909_11_gram290_right_eq box18909_11_gram291_checked box18909_11_gram294_checked

def box18909_11_gram282 : Tree 12 := .split 2 0x54919051 3 9 (-48336613357175) box18909_11_gram283 box18909_11_gram290
private theorem box18909_11_gram282_checked : box18909_11_gram282.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram281_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram282_run box18909_11_gram282_left_eq box18909_11_gram282_right_eq box18909_11_gram283_checked box18909_11_gram290_checked

private def box18909_11_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram281_right.bind (run row18909Orientation.signs 21 0x549143519051917465937491549163909174749191747491917474914371905198418194719491747491))).map Grid.toRows)
private def box18909_11_gram295_run0 : Option (Grid 12) := box18909_11_gram295_run0Rows.map Grid.ofRows
private theorem box18909_11_gram295_run0_eq : (box18909_11_gram281_right.bind (run row18909Orientation.signs 21 0x549143519051917465937491549163909174749191747491917474914371905198418194719491747491)) = box18909_11_gram295_run0 := by decide +kernel

private theorem box18909_11_gram295_run : box18909_11_gram281_right.bind (run row18909Orientation.signs 21 0x549143519051917465937491549163909174749191747491917474914371905198418194719491747491) = box18909_11_gram295_run0 :=
  box18909_11_gram295_run0_eq

private def box18909_11_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram295_run0 0 0 3 9 (-48336613357175) false).map Grid.toRows)
private def box18909_11_gram295_left : Option (Grid 12) := box18909_11_gram295_leftRows.map Grid.ofRows
private theorem box18909_11_gram295_left_eq : splitChild? row18909Orientation.signs box18909_11_gram295_run0 0 0 3 9 (-48336613357175) false = box18909_11_gram295_left := by decide +kernel

private def box18909_11_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram295_run0 0 0 3 9 (-48336613357175) true).map Grid.toRows)
private def box18909_11_gram295_right : Option (Grid 12) := box18909_11_gram295_rightRows.map Grid.ofRows
private theorem box18909_11_gram295_right_eq : splitChild? row18909Orientation.signs box18909_11_gram295_run0 0 0 3 9 (-48336613357175) true = box18909_11_gram295_right := by decide +kernel

private def box18909_11_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram295_left.bind (run row18909Orientation.signs 32 0x924121303210429621949263925342535362632163902130321042962194926392534253605290516321502163902130321042962194926392534253506263919051605163903290213042966194926392535062653264916391605163903290619460949263653263916471619476936453615265327691639121303210619464532153653263902130321021536052503121303210639521535341403143919031))).map Grid.toRows)
private def box18909_11_gram296_run0 : Option (Grid 12) := box18909_11_gram296_run0Rows.map Grid.ofRows
private theorem box18909_11_gram296_run0_eq : (box18909_11_gram295_left.bind (run row18909Orientation.signs 32 0x924121303210429621949263925342535362632163902130321042962194926392534253605290516321502163902130321042962194926392534253506263919051605163903290213042966194926392535062653264916391605163903290619460949263653263916471619476936453615265327691639121303210619464532153653263902130321021536052503121303210639521535341403143919031)) = box18909_11_gram296_run0 := by decide +kernel

private def box18909_11_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram296_run0.bind (run row18909Orientation.signs 32 0x9241213032104296219492639253425353626321639021303210429621949263925342536052905163215021639021303210429621949263925342535062639190516051639032902130429661949263925350626532649163916051639032906194))).map Grid.toRows)
private def box18909_11_gram296_run32 : Option (Grid 12) := box18909_11_gram296_run32Rows.map Grid.ofRows
private theorem box18909_11_gram296_run32_eq : (box18909_11_gram296_run0.bind (run row18909Orientation.signs 32 0x9241213032104296219492639253425353626321639021303210429621949263925342536052905163215021639021303210429621949263925342535062639190516051639032902130429661949263925350626532649163916051639032906194)) = box18909_11_gram296_run32 := by decide +kernel

private def box18909_11_gram296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram296_run32.bind (run row18909Orientation.signs 17 0x92412130321042962194926392534253536263216390213032104296219492639253))).map Grid.toRows)
private def box18909_11_gram296_run64 : Option (Grid 12) := box18909_11_gram296_run64Rows.map Grid.ofRows
private theorem box18909_11_gram296_run64_eq : (box18909_11_gram296_run32.bind (run row18909Orientation.signs 17 0x92412130321042962194926392534253536263216390213032104296219492639253)) = box18909_11_gram296_run64 := by decide +kernel

private theorem box18909_11_gram296_run : box18909_11_gram295_left.bind (run row18909Orientation.signs 81 0x924121303210429621949263925342535362632163902130321042962194926392534253605290516321502163902130321042962194926392534253506263919051605163903290213042966194926392535062653264916391605163903290619460949263653263916471619476936453615265327691639121303210619464532153653263902130321021536052503121303210639521535341403143919031) = box18909_11_gram296_run64 :=
  run_from_eq row18909Orientation.signs 32 49 0x924121303210429621949263925342535362632163902130321042962194926392534253605290516321502163902130321042962194926392534253506263919051605163903290213042966194926392535062653264916391605163903290619460949263653263916471619476936453615265327691639121303210619464532153653263902130321021536052503121303210639521535341403143919031 box18909_11_gram296_run0_eq (run_from_eq row18909Orientation.signs 32 17 0x9241213032104296219492639253425353626321639021303210429621949263925342536052905163215021639021303210429621949263925342535062639190516051639032902130429661949263925350626532649163916051639032906194 box18909_11_gram296_run32_eq (box18909_11_gram296_run64_eq))

def box18909_11_gram296 : Tree 12 := .close 81 0x924121303210429621949263925342535362632163902130321042962194926392534253605290516321502163902130321042962194926392534253506263919051605163903290213042966194926392535062653264916391605163903290619460949263653263916471619476936453615265327691639121303210619464532153653263902130321021536052503121303210639521535341403143919031
private theorem box18909_11_gram296_checked : box18909_11_gram296.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram295_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram296_run (by decide +kernel)

private def box18909_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram295_right.bind (run row18909Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box18909_11_gram297_run0 : Option (Grid 12) := box18909_11_gram297_run0Rows.map Grid.ofRows
private theorem box18909_11_gram297_run0_eq : (box18909_11_gram295_right.bind (run row18909Orientation.signs 3 0x403143919031)) = box18909_11_gram297_run0 := by decide +kernel

private theorem box18909_11_gram297_run : box18909_11_gram295_right.bind (run row18909Orientation.signs 3 0x403143919031) = box18909_11_gram297_run0 :=
  box18909_11_gram297_run0_eq

private def box18909_11_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram297_run0 0 0 5 9 (115692189374333) false).map Grid.toRows)
private def box18909_11_gram297_left : Option (Grid 12) := box18909_11_gram297_leftRows.map Grid.ofRows
private theorem box18909_11_gram297_left_eq : splitChild? row18909Orientation.signs box18909_11_gram297_run0 0 0 5 9 (115692189374333) false = box18909_11_gram297_left := by decide +kernel

private def box18909_11_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram297_run0 0 0 5 9 (115692189374333) true).map Grid.toRows)
private def box18909_11_gram297_right : Option (Grid 12) := box18909_11_gram297_rightRows.map Grid.ofRows
private theorem box18909_11_gram297_right_eq : splitChild? row18909Orientation.signs box18909_11_gram297_run0 0 0 5 9 (115692189374333) true = box18909_11_gram297_right := by decide +kernel

private def box18909_11_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram297_left.bind (run row18909Orientation.signs 32 0x9241924021303210429621946453653263914231429661946453653263916194645363916390329061946593925360926390329021306498925360928690329098408093925360529051504132909840925354919051))).map Grid.toRows)
private def box18909_11_gram298_run0 : Option (Grid 12) := box18909_11_gram298_run0Rows.map Grid.ofRows
private theorem box18909_11_gram298_run0_eq : (box18909_11_gram297_left.bind (run row18909Orientation.signs 32 0x9241924021303210429621946453653263914231429661946453653263916194645363916390329061946593925360926390329021306498925360928690329098408093925360529051504132909840925354919051)) = box18909_11_gram298_run0 := by decide +kernel

private def box18909_11_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram298_run0.bind (run row18909Orientation.signs 11 0x92419240213032104296219464536532639142314296))).map Grid.toRows)
private def box18909_11_gram298_run32 : Option (Grid 12) := box18909_11_gram298_run32Rows.map Grid.ofRows
private theorem box18909_11_gram298_run32_eq : (box18909_11_gram298_run0.bind (run row18909Orientation.signs 11 0x92419240213032104296219464536532639142314296)) = box18909_11_gram298_run32 := by decide +kernel

private theorem box18909_11_gram298_run : box18909_11_gram297_left.bind (run row18909Orientation.signs 43 0x9241924021303210429621946453653263914231429661946453653263916194645363916390329061946593925360926390329021306498925360928690329098408093925360529051504132909840925354919051) = box18909_11_gram298_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x9241924021303210429621946453653263914231429661946453653263916194645363916390329061946593925360926390329021306498925360928690329098408093925360529051504132909840925354919051 box18909_11_gram298_run0_eq (box18909_11_gram298_run32_eq)

def box18909_11_gram298 : Tree 12 := .close 43 0x9241924021303210429621946453653263914231429661946453653263916194645363916390329061946593925360926390329021306498925360928690329098408093925360529051504132909840925354919051
private theorem box18909_11_gram298_checked : box18909_11_gram298.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram297_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram298_run (by decide +kernel)

private def box18909_11_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram297_right.bind (run row18909Orientation.signs 32 0x6194905150213290213064a9a495925321536052a9719051502132902130a195a9719051502132902130a19592532153a9719051502132902130a19592532153a9719051502132902130a195a9719051502132902130a195a97190513290a195a971a195a9716395a19592535491))).map Grid.toRows)
private def box18909_11_gram299_run0 : Option (Grid 12) := box18909_11_gram299_run0Rows.map Grid.ofRows
private theorem box18909_11_gram299_run0_eq : (box18909_11_gram297_right.bind (run row18909Orientation.signs 32 0x6194905150213290213064a9a495925321536052a9719051502132902130a195a9719051502132902130a19592532153a9719051502132902130a19592532153a9719051502132902130a195a9719051502132902130a195a97190513290a195a971a195a9716395a19592535491)) = box18909_11_gram299_run0 := by decide +kernel

private def box18909_11_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram299_run0.bind (run row18909Orientation.signs 23 0x6194905150213290213064a9a495925321536052a9719051502132902130a195a9719051502132902130a1959253))).map Grid.toRows)
private def box18909_11_gram299_run32 : Option (Grid 12) := box18909_11_gram299_run32Rows.map Grid.ofRows
private theorem box18909_11_gram299_run32_eq : (box18909_11_gram299_run0.bind (run row18909Orientation.signs 23 0x6194905150213290213064a9a495925321536052a9719051502132902130a195a9719051502132902130a1959253)) = box18909_11_gram299_run32 := by decide +kernel

private theorem box18909_11_gram299_run : box18909_11_gram297_right.bind (run row18909Orientation.signs 55 0x6194905150213290213064a9a495925321536052a9719051502132902130a195a9719051502132902130a19592532153a9719051502132902130a19592532153a9719051502132902130a195a9719051502132902130a195a97190513290a195a971a195a9716395a19592535491) = box18909_11_gram299_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x6194905150213290213064a9a495925321536052a9719051502132902130a195a9719051502132902130a19592532153a9719051502132902130a19592532153a9719051502132902130a195a9719051502132902130a195a97190513290a195a971a195a9716395a19592535491 box18909_11_gram299_run0_eq (box18909_11_gram299_run32_eq)

private def box18909_11_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram299_run32 0 0 3 9 (-36916291881137) false).map Grid.toRows)
private def box18909_11_gram299_left : Option (Grid 12) := box18909_11_gram299_leftRows.map Grid.ofRows
private theorem box18909_11_gram299_left_eq : splitChild? row18909Orientation.signs box18909_11_gram299_run32 0 0 3 9 (-36916291881137) false = box18909_11_gram299_left := by decide +kernel

private def box18909_11_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram299_run32 0 0 3 9 (-36916291881137) true).map Grid.toRows)
private def box18909_11_gram299_right : Option (Grid 12) := box18909_11_gram299_rightRows.map Grid.ofRows
private theorem box18909_11_gram299_right_eq : splitChild? row18909Orientation.signs box18909_11_gram299_run32 0 0 3 9 (-36916291881137) true = box18909_11_gram299_right := by decide +kernel

private def box18909_11_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram299_left.bind (run row18909Orientation.signs 32 0x5421213032104296219492639253649163916431423163903290213042966194609364539253615260526532639150216390329021306194645392532153605265326391439190315021639032902130))).map Grid.toRows)
private def box18909_11_gram300_run0 : Option (Grid 12) := box18909_11_gram300_run0Rows.map Grid.ofRows
private theorem box18909_11_gram300_run0_eq : (box18909_11_gram299_left.bind (run row18909Orientation.signs 32 0x5421213032104296219492639253649163916431423163903290213042966194609364539253615260526532639150216390329021306194645392532153605265326391439190315021639032902130)) = box18909_11_gram300_run0 := by decide +kernel

private def box18909_11_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram300_run0.bind (run row18909Orientation.signs 8 0x54212130321042962194926392536491))).map Grid.toRows)
private def box18909_11_gram300_run32 : Option (Grid 12) := box18909_11_gram300_run32Rows.map Grid.ofRows
private theorem box18909_11_gram300_run32_eq : (box18909_11_gram300_run0.bind (run row18909Orientation.signs 8 0x54212130321042962194926392536491)) = box18909_11_gram300_run32 := by decide +kernel

private theorem box18909_11_gram300_run : box18909_11_gram299_left.bind (run row18909Orientation.signs 40 0x5421213032104296219492639253649163916431423163903290213042966194609364539253615260526532639150216390329021306194645392532153605265326391439190315021639032902130) = box18909_11_gram300_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x5421213032104296219492639253649163916431423163903290213042966194609364539253615260526532639150216390329021306194645392532153605265326391439190315021639032902130 box18909_11_gram300_run0_eq (box18909_11_gram300_run32_eq)

def box18909_11_gram300 : Tree 12 := .close 40 0x5421213032104296219492639253649163916431423163903290213042966194609364539253615260526532639150216390329021306194645392532153605265326391439190315021639032902130
private theorem box18909_11_gram300_checked : box18909_11_gram300.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram299_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram300_run (by decide +kernel)

private def box18909_11_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram299_right.bind (run row18909Orientation.signs 21 0x432121303210429621946432639164714231213042966194645392536152653263903290925343919031))).map Grid.toRows)
private def box18909_11_gram301_run0 : Option (Grid 12) := box18909_11_gram301_run0Rows.map Grid.ofRows
private theorem box18909_11_gram301_run0_eq : (box18909_11_gram299_right.bind (run row18909Orientation.signs 21 0x432121303210429621946432639164714231213042966194645392536152653263903290925343919031)) = box18909_11_gram301_run0 := by decide +kernel

private theorem box18909_11_gram301_run : box18909_11_gram299_right.bind (run row18909Orientation.signs 21 0x432121303210429621946432639164714231213042966194645392536152653263903290925343919031) = box18909_11_gram301_run0 :=
  box18909_11_gram301_run0_eq

def box18909_11_gram301 : Tree 12 := .close 21 0x432121303210429621946432639164714231213042966194645392536152653263903290925343919031
private theorem box18909_11_gram301_checked : box18909_11_gram301.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram299_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram301_run (by decide +kernel)

def box18909_11_gram299 : Tree 12 := .split 55 0x6194905150213290213064a9a495925321536052a9719051502132902130a195a9719051502132902130a19592532153a9719051502132902130a19592532153a9719051502132902130a195a9719051502132902130a195a97190513290a195a971a195a9716395a19592535491 3 9 (-36916291881137) box18909_11_gram300 box18909_11_gram301
private theorem box18909_11_gram299_checked : box18909_11_gram299.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram297_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram299_run box18909_11_gram299_left_eq box18909_11_gram299_right_eq box18909_11_gram300_checked box18909_11_gram301_checked

def box18909_11_gram297 : Tree 12 := .split 3 0x403143919031 5 9 (115692189374333) box18909_11_gram298 box18909_11_gram299
private theorem box18909_11_gram297_checked : box18909_11_gram297.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram295_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram297_run box18909_11_gram297_left_eq box18909_11_gram297_right_eq box18909_11_gram298_checked box18909_11_gram299_checked

def box18909_11_gram295 : Tree 12 := .split 21 0x549143519051917465937491549163909174749191747491917474914371905198418194719491747491 3 9 (-48336613357175) box18909_11_gram296 box18909_11_gram297
private theorem box18909_11_gram295_checked : box18909_11_gram295.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram281_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram295_run box18909_11_gram295_left_eq box18909_11_gram295_right_eq box18909_11_gram296_checked box18909_11_gram297_checked

def box18909_11_gram281 : Tree 12 := .split 0 0x0 1 9 (111461825215968) box18909_11_gram282 box18909_11_gram295
theorem box18909_11_gram281_checked : box18909_11_gram281.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram263_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram281_run box18909_11_gram281_left_eq box18909_11_gram281_right_eq box18909_11_gram282_checked box18909_11_gram295_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
