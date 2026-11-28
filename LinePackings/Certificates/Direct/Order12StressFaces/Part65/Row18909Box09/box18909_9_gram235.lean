module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_9_gram235_run : box18909_9_gram215_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram215_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram215_right

private def box18909_9_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram215_right 0 0 5 9 (96981885010838) false).map Grid.toRows)
private def box18909_9_gram235_left : Option (Grid 12) := box18909_9_gram235_leftRows.map Grid.ofRows
private theorem box18909_9_gram235_left_eq : splitChild? row18909Orientation.signs box18909_9_gram215_right 0 0 5 9 (96981885010838) false = box18909_9_gram235_left := by decide +kernel

private def box18909_9_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram215_right 0 0 5 9 (96981885010838) true).map Grid.toRows)
private def box18909_9_gram235_right : Option (Grid 12) := box18909_9_gram235_rightRows.map Grid.ofRows
private theorem box18909_9_gram235_right_eq : splitChild? row18909Orientation.signs box18909_9_gram215_right 0 0 5 9 (96981885010838) true = box18909_9_gram235_right := by decide +kernel

private theorem box18909_9_gram236_run : box18909_9_gram235_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram235_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram235_left

private def box18909_9_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram235_left 0 0 1 9 (110725285970558) false).map Grid.toRows)
private def box18909_9_gram236_left : Option (Grid 12) := box18909_9_gram236_leftRows.map Grid.ofRows
private theorem box18909_9_gram236_left_eq : splitChild? row18909Orientation.signs box18909_9_gram235_left 0 0 1 9 (110725285970558) false = box18909_9_gram236_left := by decide +kernel

private def box18909_9_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram235_left 0 0 1 9 (110725285970558) true).map Grid.toRows)
private def box18909_9_gram236_right : Option (Grid 12) := box18909_9_gram236_rightRows.map Grid.ofRows
private theorem box18909_9_gram236_right_eq : splitChild? row18909Orientation.signs box18909_9_gram235_left 0 0 1 9 (110725285970558) true = box18909_9_gram236_right := by decide +kernel

private def box18909_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram236_left.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_9_gram237_run0 : Option (Grid 12) := box18909_9_gram237_run0Rows.map Grid.ofRows
private theorem box18909_9_gram237_run0_eq : (box18909_9_gram236_left.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_9_gram237_run0 := by decide +kernel

private theorem box18909_9_gram237_run : box18909_9_gram236_left.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_9_gram237_run0 :=
  box18909_9_gram237_run0_eq

private def box18909_9_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram237_run0 0 0 3 9 (-46338011280155) false).map Grid.toRows)
private def box18909_9_gram237_left : Option (Grid 12) := box18909_9_gram237_leftRows.map Grid.ofRows
private theorem box18909_9_gram237_left_eq : splitChild? row18909Orientation.signs box18909_9_gram237_run0 0 0 3 9 (-46338011280155) false = box18909_9_gram237_left := by decide +kernel

private def box18909_9_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram237_run0 0 0 3 9 (-46338011280155) true).map Grid.toRows)
private def box18909_9_gram237_right : Option (Grid 12) := box18909_9_gram237_rightRows.map Grid.ofRows
private theorem box18909_9_gram237_right_eq : splitChild? row18909Orientation.signs box18909_9_gram237_run0 0 0 3 9 (-46338011280155) true = box18909_9_gram237_right := by decide +kernel

private def box18909_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram237_left.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_9_gram238_run0 : Option (Grid 12) := box18909_9_gram238_run0Rows.map Grid.ofRows
private theorem box18909_9_gram238_run0_eq : (box18909_9_gram237_left.bind (run row18909Orientation.signs 1 0x6390)) = box18909_9_gram238_run0 := by decide +kernel

private theorem box18909_9_gram238_run : box18909_9_gram237_left.bind (run row18909Orientation.signs 1 0x6390) = box18909_9_gram238_run0 :=
  box18909_9_gram238_run0_eq

private def box18909_9_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram238_run0 0 0 5 9 (80018685767666) false).map Grid.toRows)
private def box18909_9_gram238_left : Option (Grid 12) := box18909_9_gram238_leftRows.map Grid.ofRows
private theorem box18909_9_gram238_left_eq : splitChild? row18909Orientation.signs box18909_9_gram238_run0 0 0 5 9 (80018685767666) false = box18909_9_gram238_left := by decide +kernel

private def box18909_9_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram238_run0 0 0 5 9 (80018685767666) true).map Grid.toRows)
private def box18909_9_gram238_right : Option (Grid 12) := box18909_9_gram238_rightRows.map Grid.ofRows
private theorem box18909_9_gram238_right_eq : splitChild? row18909Orientation.signs box18909_9_gram238_run0 0 0 5 9 (80018685767666) true = box18909_9_gram238_right := by decide +kernel

private def box18909_9_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram238_left.bind (run row18909Orientation.signs 25 0x3120219661956594619464536152653263916194659364936392639021303210925321536092321043959253215354915391))).map Grid.toRows)
private def box18909_9_gram239_run0 : Option (Grid 12) := box18909_9_gram239_run0Rows.map Grid.ofRows
private theorem box18909_9_gram239_run0_eq : (box18909_9_gram238_left.bind (run row18909Orientation.signs 25 0x3120219661956594619464536152653263916194659364936392639021303210925321536092321043959253215354915391)) = box18909_9_gram239_run0 := by decide +kernel

private theorem box18909_9_gram239_run : box18909_9_gram238_left.bind (run row18909Orientation.signs 25 0x3120219661956594619464536152653263916194659364936392639021303210925321536092321043959253215354915391) = box18909_9_gram239_run0 :=
  box18909_9_gram239_run0_eq

def box18909_9_gram239 : Tree 12 := .close 25 0x3120219661956594619464536152653263916194659364936392639021303210925321536092321043959253215354915391
private theorem box18909_9_gram239_checked : box18909_9_gram239.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram238_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram239_run (by decide +kernel)

private def box18909_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram238_right.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_9_gram240_run0 : Option (Grid 12) := box18909_9_gram240_run0Rows.map Grid.ofRows
private theorem box18909_9_gram240_run0_eq : (box18909_9_gram238_right.bind (run row18909Orientation.signs 1 0x9253)) = box18909_9_gram240_run0 := by decide +kernel

private theorem box18909_9_gram240_run : box18909_9_gram238_right.bind (run row18909Orientation.signs 1 0x9253) = box18909_9_gram240_run0 :=
  box18909_9_gram240_run0_eq

private def box18909_9_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram240_run0 0 0 1 9 (97080925371693) false).map Grid.toRows)
private def box18909_9_gram240_left : Option (Grid 12) := box18909_9_gram240_leftRows.map Grid.ofRows
private theorem box18909_9_gram240_left_eq : splitChild? row18909Orientation.signs box18909_9_gram240_run0 0 0 1 9 (97080925371693) false = box18909_9_gram240_left := by decide +kernel

private def box18909_9_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram240_run0 0 0 1 9 (97080925371693) true).map Grid.toRows)
private def box18909_9_gram240_right : Option (Grid 12) := box18909_9_gram240_rightRows.map Grid.ofRows
private theorem box18909_9_gram240_right_eq : splitChild? row18909Orientation.signs box18909_9_gram240_run0 0 0 1 9 (97080925371693) true = box18909_9_gram240_right := by decide +kernel

private def box18909_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram240_left.bind (run row18909Orientation.signs 31 0x9165619464536152653263916390321021966194645360926152653263916194645365326391329061946593649392536390329054915391439190519031))).map Grid.toRows)
private def box18909_9_gram241_run0 : Option (Grid 12) := box18909_9_gram241_run0Rows.map Grid.ofRows
private theorem box18909_9_gram241_run0_eq : (box18909_9_gram240_left.bind (run row18909Orientation.signs 31 0x9165619464536152653263916390321021966194645360926152653263916194645365326391329061946593649392536390329054915391439190519031)) = box18909_9_gram241_run0 := by decide +kernel

private theorem box18909_9_gram241_run : box18909_9_gram240_left.bind (run row18909Orientation.signs 31 0x9165619464536152653263916390321021966194645360926152653263916194645365326391329061946593649392536390329054915391439190519031) = box18909_9_gram241_run0 :=
  box18909_9_gram241_run0_eq

def box18909_9_gram241 : Tree 12 := .close 31 0x9165619464536152653263916390321021966194645360926152653263916194645365326391329061946593649392536390329054915391439190519031
private theorem box18909_9_gram241_checked : box18909_9_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram240_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram241_run (by decide +kernel)

private def box18909_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram240_right.bind (run row18909Orientation.signs 29 0x65946453639243525342653254326391329092404296619464539253653290514231503140316390321063956593215360925491539143919051))).map Grid.toRows)
private def box18909_9_gram242_run0 : Option (Grid 12) := box18909_9_gram242_run0Rows.map Grid.ofRows
private theorem box18909_9_gram242_run0_eq : (box18909_9_gram240_right.bind (run row18909Orientation.signs 29 0x65946453639243525342653254326391329092404296619464539253653290514231503140316390321063956593215360925491539143919051)) = box18909_9_gram242_run0 := by decide +kernel

private theorem box18909_9_gram242_run : box18909_9_gram240_right.bind (run row18909Orientation.signs 29 0x65946453639243525342653254326391329092404296619464539253653290514231503140316390321063956593215360925491539143919051) = box18909_9_gram242_run0 :=
  box18909_9_gram242_run0_eq

def box18909_9_gram242 : Tree 12 := .close 29 0x65946453639243525342653254326391329092404296619464539253653290514231503140316390321063956593215360925491539143919051
private theorem box18909_9_gram242_checked : box18909_9_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram240_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram242_run (by decide +kernel)

def box18909_9_gram240 : Tree 12 := .split 1 0x9253 1 9 (97080925371693) box18909_9_gram241 box18909_9_gram242
private theorem box18909_9_gram240_checked : box18909_9_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram238_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram240_run box18909_9_gram240_left_eq box18909_9_gram240_right_eq box18909_9_gram241_checked box18909_9_gram242_checked

def box18909_9_gram238 : Tree 12 := .split 1 0x6390 5 9 (80018685767666) box18909_9_gram239 box18909_9_gram240
private theorem box18909_9_gram238_checked : box18909_9_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram237_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram238_run box18909_9_gram238_left_eq box18909_9_gram238_right_eq box18909_9_gram239_checked box18909_9_gram240_checked

private def box18909_9_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram237_right.bind (run row18909Orientation.signs 3 0x423143919031))).map Grid.toRows)
private def box18909_9_gram243_run0 : Option (Grid 12) := box18909_9_gram243_run0Rows.map Grid.ofRows
private theorem box18909_9_gram243_run0_eq : (box18909_9_gram237_right.bind (run row18909Orientation.signs 3 0x423143919031)) = box18909_9_gram243_run0 := by decide +kernel

private theorem box18909_9_gram243_run : box18909_9_gram237_right.bind (run row18909Orientation.signs 3 0x423143919031) = box18909_9_gram243_run0 :=
  box18909_9_gram243_run0_eq

private def box18909_9_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram243_run0 0 0 5 9 (80018685767666) false).map Grid.toRows)
private def box18909_9_gram243_left : Option (Grid 12) := box18909_9_gram243_leftRows.map Grid.ofRows
private theorem box18909_9_gram243_left_eq : splitChild? row18909Orientation.signs box18909_9_gram243_run0 0 0 5 9 (80018685767666) false = box18909_9_gram243_left := by decide +kernel

private def box18909_9_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram243_run0 0 0 5 9 (80018685767666) true).map Grid.toRows)
private def box18909_9_gram243_right : Option (Grid 12) := box18909_9_gram243_rightRows.map Grid.ofRows
private theorem box18909_9_gram243_right_eq : splitChild? row18909Orientation.signs box18909_9_gram243_run0 0 0 5 9 (80018685767666) true = box18909_9_gram243_right := by decide +kernel

private def box18909_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram243_left.bind (run row18909Orientation.signs 24 0x543253413241432121303210429621966194645361526532639132102196619465936493619363926390609292535491))).map Grid.toRows)
private def box18909_9_gram244_run0 : Option (Grid 12) := box18909_9_gram244_run0Rows.map Grid.ofRows
private theorem box18909_9_gram244_run0_eq : (box18909_9_gram243_left.bind (run row18909Orientation.signs 24 0x543253413241432121303210429621966194645361526532639132102196619465936493619363926390609292535491)) = box18909_9_gram244_run0 := by decide +kernel

private theorem box18909_9_gram244_run : box18909_9_gram243_left.bind (run row18909Orientation.signs 24 0x543253413241432121303210429621966194645361526532639132102196619465936493619363926390609292535491) = box18909_9_gram244_run0 :=
  box18909_9_gram244_run0_eq

def box18909_9_gram244 : Tree 12 := .close 24 0x543253413241432121303210429621966194645361526532639132102196619465936493619363926390609292535491
private theorem box18909_9_gram244_checked : box18909_9_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram243_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram244_run (by decide +kernel)

private def box18909_9_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram243_right.bind (run row18909Orientation.signs 20 0x43212130321042962194645392536392653232102194639142966194659364936392639060929253))).map Grid.toRows)
private def box18909_9_gram245_run0 : Option (Grid 12) := box18909_9_gram245_run0Rows.map Grid.ofRows
private theorem box18909_9_gram245_run0_eq : (box18909_9_gram243_right.bind (run row18909Orientation.signs 20 0x43212130321042962194645392536392653232102194639142966194659364936392639060929253)) = box18909_9_gram245_run0 := by decide +kernel

private theorem box18909_9_gram245_run : box18909_9_gram243_right.bind (run row18909Orientation.signs 20 0x43212130321042962194645392536392653232102194639142966194659364936392639060929253) = box18909_9_gram245_run0 :=
  box18909_9_gram245_run0_eq

def box18909_9_gram245 : Tree 12 := .close 20 0x43212130321042962194645392536392653232102194639142966194659364936392639060929253
private theorem box18909_9_gram245_checked : box18909_9_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram243_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram245_run (by decide +kernel)

def box18909_9_gram243 : Tree 12 := .split 3 0x423143919031 5 9 (80018685767666) box18909_9_gram244 box18909_9_gram245
private theorem box18909_9_gram243_checked : box18909_9_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram237_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram243_run box18909_9_gram243_left_eq box18909_9_gram243_right_eq box18909_9_gram244_checked box18909_9_gram245_checked

def box18909_9_gram237 : Tree 12 := .split 3 0x435154919051 3 9 (-46338011280155) box18909_9_gram238 box18909_9_gram243
private theorem box18909_9_gram237_checked : box18909_9_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram236_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram237_run box18909_9_gram237_left_eq box18909_9_gram237_right_eq box18909_9_gram238_checked box18909_9_gram243_checked

private def box18909_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram236_right.bind (run row18909Orientation.signs 19 0x2153605243519051503191746593749154915391639061949174749190519174749143717194))).map Grid.toRows)
private def box18909_9_gram246_run0 : Option (Grid 12) := box18909_9_gram246_run0Rows.map Grid.ofRows
private theorem box18909_9_gram246_run0_eq : (box18909_9_gram236_right.bind (run row18909Orientation.signs 19 0x2153605243519051503191746593749154915391639061949174749190519174749143717194)) = box18909_9_gram246_run0 := by decide +kernel

private theorem box18909_9_gram246_run : box18909_9_gram236_right.bind (run row18909Orientation.signs 19 0x2153605243519051503191746593749154915391639061949174749190519174749143717194) = box18909_9_gram246_run0 :=
  box18909_9_gram246_run0_eq

private def box18909_9_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram246_run0 0 0 3 9 (-46338011280155) false).map Grid.toRows)
private def box18909_9_gram246_left : Option (Grid 12) := box18909_9_gram246_leftRows.map Grid.ofRows
private theorem box18909_9_gram246_left_eq : splitChild? row18909Orientation.signs box18909_9_gram246_run0 0 0 3 9 (-46338011280155) false = box18909_9_gram246_left := by decide +kernel

private def box18909_9_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram246_run0 0 0 3 9 (-46338011280155) true).map Grid.toRows)
private def box18909_9_gram246_right : Option (Grid 12) := box18909_9_gram246_rightRows.map Grid.ofRows
private theorem box18909_9_gram246_right_eq : splitChild? row18909Orientation.signs box18909_9_gram246_run0 0 0 3 9 (-46338011280155) true = box18909_9_gram246_right := by decide +kernel

private def box18909_9_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram246_left.bind (run row18909Orientation.signs 21 0x542042966453925365329351503140316390321065932153549163915391439190519531903121303210))).map Grid.toRows)
private def box18909_9_gram247_run0 : Option (Grid 12) := box18909_9_gram247_run0Rows.map Grid.ofRows
private theorem box18909_9_gram247_run0_eq : (box18909_9_gram246_left.bind (run row18909Orientation.signs 21 0x542042966453925365329351503140316390321065932153549163915391439190519531903121303210)) = box18909_9_gram247_run0 := by decide +kernel

private theorem box18909_9_gram247_run : box18909_9_gram246_left.bind (run row18909Orientation.signs 21 0x542042966453925365329351503140316390321065932153549163915391439190519531903121303210) = box18909_9_gram247_run0 :=
  box18909_9_gram247_run0_eq

def box18909_9_gram247 : Tree 12 := .close 21 0x542042966453925365329351503140316390321065932153549163915391439190519531903121303210
private theorem box18909_9_gram247_checked : box18909_9_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram246_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram247_run (by decide +kernel)

private def box18909_9_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram246_right.bind (run row18909Orientation.signs 22 0x1052504242312130321042966453215365326391619465936493639021306092403192535391439190313210))).map Grid.toRows)
private def box18909_9_gram248_run0 : Option (Grid 12) := box18909_9_gram248_run0Rows.map Grid.ofRows
private theorem box18909_9_gram248_run0_eq : (box18909_9_gram246_right.bind (run row18909Orientation.signs 22 0x1052504242312130321042966453215365326391619465936493639021306092403192535391439190313210)) = box18909_9_gram248_run0 := by decide +kernel

private theorem box18909_9_gram248_run : box18909_9_gram246_right.bind (run row18909Orientation.signs 22 0x1052504242312130321042966453215365326391619465936493639021306092403192535391439190313210) = box18909_9_gram248_run0 :=
  box18909_9_gram248_run0_eq

def box18909_9_gram248 : Tree 12 := .close 22 0x1052504242312130321042966453215365326391619465936493639021306092403192535391439190313210
private theorem box18909_9_gram248_checked : box18909_9_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram246_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram248_run (by decide +kernel)

def box18909_9_gram246 : Tree 12 := .split 19 0x2153605243519051503191746593749154915391639061949174749190519174749143717194 3 9 (-46338011280155) box18909_9_gram247 box18909_9_gram248
private theorem box18909_9_gram246_checked : box18909_9_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram236_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram246_run box18909_9_gram246_left_eq box18909_9_gram246_right_eq box18909_9_gram247_checked box18909_9_gram248_checked

def box18909_9_gram236 : Tree 12 := .split 0 0x0 1 9 (110725285970558) box18909_9_gram237 box18909_9_gram246
private theorem box18909_9_gram236_checked : box18909_9_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram235_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram236_run box18909_9_gram236_left_eq box18909_9_gram236_right_eq box18909_9_gram237_checked box18909_9_gram246_checked

private theorem box18909_9_gram249_run : box18909_9_gram235_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram235_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram235_right

private def box18909_9_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram235_right 0 0 1 9 (111150878002374) false).map Grid.toRows)
private def box18909_9_gram249_left : Option (Grid 12) := box18909_9_gram249_leftRows.map Grid.ofRows
private theorem box18909_9_gram249_left_eq : splitChild? row18909Orientation.signs box18909_9_gram235_right 0 0 1 9 (111150878002374) false = box18909_9_gram249_left := by decide +kernel

private def box18909_9_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram235_right 0 0 1 9 (111150878002374) true).map Grid.toRows)
private def box18909_9_gram249_right : Option (Grid 12) := box18909_9_gram249_rightRows.map Grid.ofRows
private theorem box18909_9_gram249_right_eq : splitChild? row18909Orientation.signs box18909_9_gram235_right 0 0 1 9 (111150878002374) true = box18909_9_gram249_right := by decide +kernel

private def box18909_9_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram249_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_9_gram250_run0 : Option (Grid 12) := box18909_9_gram250_run0Rows.map Grid.ofRows
private theorem box18909_9_gram250_run0_eq : (box18909_9_gram249_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_9_gram250_run0 := by decide +kernel

private theorem box18909_9_gram250_run : box18909_9_gram249_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_9_gram250_run0 :=
  box18909_9_gram250_run0_eq

private def box18909_9_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram250_run0 0 0 3 9 (-46338011280155) false).map Grid.toRows)
private def box18909_9_gram250_left : Option (Grid 12) := box18909_9_gram250_leftRows.map Grid.ofRows
private theorem box18909_9_gram250_left_eq : splitChild? row18909Orientation.signs box18909_9_gram250_run0 0 0 3 9 (-46338011280155) false = box18909_9_gram250_left := by decide +kernel

private def box18909_9_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram250_run0 0 0 3 9 (-46338011280155) true).map Grid.toRows)
private def box18909_9_gram250_right : Option (Grid 12) := box18909_9_gram250_rightRows.map Grid.ofRows
private theorem box18909_9_gram250_right_eq : splitChild? row18909Orientation.signs box18909_9_gram250_run0 0 0 3 9 (-46338011280155) true = box18909_9_gram250_right := by decide +kernel

private def box18909_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram250_left.bind (run row18909Orientation.signs 3 0x659390316390))).map Grid.toRows)
private def box18909_9_gram251_run0 : Option (Grid 12) := box18909_9_gram251_run0Rows.map Grid.ofRows
private theorem box18909_9_gram251_run0_eq : (box18909_9_gram250_left.bind (run row18909Orientation.signs 3 0x659390316390)) = box18909_9_gram251_run0 := by decide +kernel

private theorem box18909_9_gram251_run : box18909_9_gram250_left.bind (run row18909Orientation.signs 3 0x659390316390) = box18909_9_gram251_run0 :=
  box18909_9_gram251_run0_eq

private def box18909_9_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram251_run0 0 0 5 9 (113945084254009) false).map Grid.toRows)
private def box18909_9_gram251_left : Option (Grid 12) := box18909_9_gram251_leftRows.map Grid.ofRows
private theorem box18909_9_gram251_left_eq : splitChild? row18909Orientation.signs box18909_9_gram251_run0 0 0 5 9 (113945084254009) false = box18909_9_gram251_left := by decide +kernel

private def box18909_9_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram251_run0 0 0 5 9 (113945084254009) true).map Grid.toRows)
private def box18909_9_gram251_right : Option (Grid 12) := box18909_9_gram251_rightRows.map Grid.ofRows
private theorem box18909_9_gram251_right_eq : splitChild? row18909Orientation.signs box18909_9_gram251_run0 0 0 5 9 (113945084254009) true = box18909_9_gram251_right := by decide +kernel

private def box18909_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram251_left.bind (run row18909Orientation.signs 3 0x639543959051))).map Grid.toRows)
private def box18909_9_gram252_run0 : Option (Grid 12) := box18909_9_gram252_run0Rows.map Grid.ofRows
private theorem box18909_9_gram252_run0_eq : (box18909_9_gram251_left.bind (run row18909Orientation.signs 3 0x639543959051)) = box18909_9_gram252_run0 := by decide +kernel

private theorem box18909_9_gram252_run : box18909_9_gram251_left.bind (run row18909Orientation.signs 3 0x639543959051) = box18909_9_gram252_run0 :=
  box18909_9_gram252_run0_eq

private def box18909_9_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram252_run0 0 0 1 9 (97293721387601) false).map Grid.toRows)
private def box18909_9_gram252_left : Option (Grid 12) := box18909_9_gram252_leftRows.map Grid.ofRows
private theorem box18909_9_gram252_left_eq : splitChild? row18909Orientation.signs box18909_9_gram252_run0 0 0 1 9 (97293721387601) false = box18909_9_gram252_left := by decide +kernel

private def box18909_9_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram252_run0 0 0 1 9 (97293721387601) true).map Grid.toRows)
private def box18909_9_gram252_right : Option (Grid 12) := box18909_9_gram252_rightRows.map Grid.ofRows
private theorem box18909_9_gram252_right_eq : splitChild? row18909Orientation.signs box18909_9_gram252_run0 0 0 1 9 (97293721387601) true = box18909_9_gram252_right := by decide +kernel

private def box18909_9_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram252_left.bind (run row18909Orientation.signs 32 0x6052604265916491643142316031403143215021213032104296219663956195619464536152653263916194645365326391329061946453925365326390329092535491539143919031))).map Grid.toRows)
private def box18909_9_gram253_run0 : Option (Grid 12) := box18909_9_gram253_run0Rows.map Grid.ofRows
private theorem box18909_9_gram253_run0_eq : (box18909_9_gram252_left.bind (run row18909Orientation.signs 32 0x6052604265916491643142316031403143215021213032104296219663956195619464536152653263916194645365326391329061946453925365326390329092535491539143919031)) = box18909_9_gram253_run0 := by decide +kernel

private def box18909_9_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram253_run0.bind (run row18909Orientation.signs 5 0x60526042659164916431))).map Grid.toRows)
private def box18909_9_gram253_run32 : Option (Grid 12) := box18909_9_gram253_run32Rows.map Grid.ofRows
private theorem box18909_9_gram253_run32_eq : (box18909_9_gram253_run0.bind (run row18909Orientation.signs 5 0x60526042659164916431)) = box18909_9_gram253_run32 := by decide +kernel

private theorem box18909_9_gram253_run : box18909_9_gram252_left.bind (run row18909Orientation.signs 37 0x6052604265916491643142316031403143215021213032104296219663956195619464536152653263916194645365326391329061946453925365326390329092535491539143919031) = box18909_9_gram253_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x6052604265916491643142316031403143215021213032104296219663956195619464536152653263916194645365326391329061946453925365326390329092535491539143919031 box18909_9_gram253_run0_eq (box18909_9_gram253_run32_eq)

def box18909_9_gram253 : Tree 12 := .close 37 0x6052604265916491643142316031403143215021213032104296219663956195619464536152653263916194645365326391329061946453925365326390329092535491539143919031
private theorem box18909_9_gram253_checked : box18909_9_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram252_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram253_run (by decide +kernel)

private def box18909_9_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram252_right.bind (run row18909Orientation.signs 27 0x916561946453653263913210219661946453925321536152653263913290619464539253653253416390639554915391439190519031))).map Grid.toRows)
private def box18909_9_gram254_run0 : Option (Grid 12) := box18909_9_gram254_run0Rows.map Grid.ofRows
private theorem box18909_9_gram254_run0_eq : (box18909_9_gram252_right.bind (run row18909Orientation.signs 27 0x916561946453653263913210219661946453925321536152653263913290619464539253653253416390639554915391439190519031)) = box18909_9_gram254_run0 := by decide +kernel

private theorem box18909_9_gram254_run : box18909_9_gram252_right.bind (run row18909Orientation.signs 27 0x916561946453653263913210219661946453925321536152653263913290619464539253653253416390639554915391439190519031) = box18909_9_gram254_run0 :=
  box18909_9_gram254_run0_eq

def box18909_9_gram254 : Tree 12 := .close 27 0x916561946453653263913210219661946453925321536152653263913290619464539253653253416390639554915391439190519031
private theorem box18909_9_gram254_checked : box18909_9_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram252_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram254_run (by decide +kernel)

def box18909_9_gram252 : Tree 12 := .split 3 0x639543959051 1 9 (97293721387601) box18909_9_gram253 box18909_9_gram254
private theorem box18909_9_gram252_checked : box18909_9_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram251_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram252_run box18909_9_gram252_left_eq box18909_9_gram252_right_eq box18909_9_gram253_checked box18909_9_gram254_checked

private def box18909_9_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram251_right.bind (run row18909Orientation.signs 13 0xa195a971a195a971a1956532a971639063954395a19592539051))).map Grid.toRows)
private def box18909_9_gram255_run0 : Option (Grid 12) := box18909_9_gram255_run0Rows.map Grid.ofRows
private theorem box18909_9_gram255_run0_eq : (box18909_9_gram251_right.bind (run row18909Orientation.signs 13 0xa195a971a195a971a1956532a971639063954395a19592539051)) = box18909_9_gram255_run0 := by decide +kernel

private theorem box18909_9_gram255_run : box18909_9_gram251_right.bind (run row18909Orientation.signs 13 0xa195a971a195a971a1956532a971639063954395a19592539051) = box18909_9_gram255_run0 :=
  box18909_9_gram255_run0_eq

private def box18909_9_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram255_run0 0 0 1 9 (97293721387601) false).map Grid.toRows)
private def box18909_9_gram255_left : Option (Grid 12) := box18909_9_gram255_leftRows.map Grid.ofRows
private theorem box18909_9_gram255_left_eq : splitChild? row18909Orientation.signs box18909_9_gram255_run0 0 0 1 9 (97293721387601) false = box18909_9_gram255_left := by decide +kernel

private def box18909_9_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram255_run0 0 0 1 9 (97293721387601) true).map Grid.toRows)
private def box18909_9_gram255_right : Option (Grid 12) := box18909_9_gram255_rightRows.map Grid.ofRows
private theorem box18909_9_gram255_right_eq : splitChild? row18909Orientation.signs box18909_9_gram255_run0 0 0 1 9 (97293721387601) true = box18909_9_gram255_right := by decide +kernel

private def box18909_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram255_left.bind (run row18909Orientation.signs 32 0x916363929162615265326391329192619231632121303210219692a5619492536152653264a1a691a4916391a971a951a251639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031))).map Grid.toRows)
private def box18909_9_gram256_run0 : Option (Grid 12) := box18909_9_gram256_run0Rows.map Grid.ofRows
private theorem box18909_9_gram256_run0_eq : (box18909_9_gram255_left.bind (run row18909Orientation.signs 32 0x916363929162615265326391329192619231632121303210219692a5619492536152653264a1a691a4916391a971a951a251639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031)) = box18909_9_gram256_run0 := by decide +kernel

private def box18909_9_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram256_run0.bind (run row18909Orientation.signs 19 0x916363929162615265326391329192619231632121303210219692a5619492536152653264a1))).map Grid.toRows)
private def box18909_9_gram256_run32 : Option (Grid 12) := box18909_9_gram256_run32Rows.map Grid.ofRows
private theorem box18909_9_gram256_run32_eq : (box18909_9_gram256_run0.bind (run row18909Orientation.signs 19 0x916363929162615265326391329192619231632121303210219692a5619492536152653264a1)) = box18909_9_gram256_run32 := by decide +kernel

private theorem box18909_9_gram256_run : box18909_9_gram255_left.bind (run row18909Orientation.signs 51 0x916363929162615265326391329192619231632121303210219692a5619492536152653264a1a691a4916391a971a951a251639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031) = box18909_9_gram256_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x916363929162615265326391329192619231632121303210219692a5619492536152653264a1a691a4916391a971a951a251639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031 box18909_9_gram256_run0_eq (box18909_9_gram256_run32_eq)

def box18909_9_gram256 : Tree 12 := .close 51 0x916363929162615265326391329192619231632121303210219692a5619492536152653264a1a691a4916391a971a951a251639021303210a1956194219364539253615260526532a971a45190515021639021303210a19571932153549153914391a9719031
private theorem box18909_9_gram256_checked : box18909_9_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram255_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram256_run (by decide +kernel)

private def box18909_9_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram255_right.bind (run row18909Orientation.signs 32 0x602121306120321021962165659392639253536261526052653265916391605163215021329021303210619421949253615265326391926164514231639032902130429661946453925321536152605265326391502132902130619464539253653263916390329061946453549143919031))).map Grid.toRows)
private def box18909_9_gram257_run0 : Option (Grid 12) := box18909_9_gram257_run0Rows.map Grid.ofRows
private theorem box18909_9_gram257_run0_eq : (box18909_9_gram255_right.bind (run row18909Orientation.signs 32 0x602121306120321021962165659392639253536261526052653265916391605163215021329021303210619421949253615265326391926164514231639032902130429661946453925321536152605265326391502132902130619464539253653263916390329061946453549143919031)) = box18909_9_gram257_run0 := by decide +kernel

private def box18909_9_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram257_run0.bind (run row18909Orientation.signs 25 0x6021213061203210219621656593926392535362615260526532659163916051632150213290213032106194219492536152))).map Grid.toRows)
private def box18909_9_gram257_run32 : Option (Grid 12) := box18909_9_gram257_run32Rows.map Grid.ofRows
private theorem box18909_9_gram257_run32_eq : (box18909_9_gram257_run0.bind (run row18909Orientation.signs 25 0x6021213061203210219621656593926392535362615260526532659163916051632150213290213032106194219492536152)) = box18909_9_gram257_run32 := by decide +kernel

private theorem box18909_9_gram257_run : box18909_9_gram255_right.bind (run row18909Orientation.signs 57 0x602121306120321021962165659392639253536261526052653265916391605163215021329021303210619421949253615265326391926164514231639032902130429661946453925321536152605265326391502132902130619464539253653263916390329061946453549143919031) = box18909_9_gram257_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x602121306120321021962165659392639253536261526052653265916391605163215021329021303210619421949253615265326391926164514231639032902130429661946453925321536152605265326391502132902130619464539253653263916390329061946453549143919031 box18909_9_gram257_run0_eq (box18909_9_gram257_run32_eq)

def box18909_9_gram257 : Tree 12 := .close 57 0x602121306120321021962165659392639253536261526052653265916391605163215021329021303210619421949253615265326391926164514231639032902130429661946453925321536152605265326391502132902130619464539253653263916390329061946453549143919031
private theorem box18909_9_gram257_checked : box18909_9_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram255_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram257_run (by decide +kernel)

def box18909_9_gram255 : Tree 12 := .split 13 0xa195a971a195a971a1956532a971639063954395a19592539051 1 9 (97293721387601) box18909_9_gram256 box18909_9_gram257
private theorem box18909_9_gram255_checked : box18909_9_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram251_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram255_run box18909_9_gram255_left_eq box18909_9_gram255_right_eq box18909_9_gram256_checked box18909_9_gram257_checked

def box18909_9_gram251 : Tree 12 := .split 3 0x659390316390 5 9 (113945084254009) box18909_9_gram252 box18909_9_gram255
private theorem box18909_9_gram251_checked : box18909_9_gram251.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram250_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram251_run box18909_9_gram251_left_eq box18909_9_gram251_right_eq box18909_9_gram252_checked box18909_9_gram255_checked

private def box18909_9_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram250_right.bind (run row18909Orientation.signs 16 0x2193925321303210219392532130321021939253439132104395219392539031))).map Grid.toRows)
private def box18909_9_gram258_run0 : Option (Grid 12) := box18909_9_gram258_run0Rows.map Grid.ofRows
private theorem box18909_9_gram258_run0_eq : (box18909_9_gram250_right.bind (run row18909Orientation.signs 16 0x2193925321303210219392532130321021939253439132104395219392539031)) = box18909_9_gram258_run0 := by decide +kernel

private theorem box18909_9_gram258_run : box18909_9_gram250_right.bind (run row18909Orientation.signs 16 0x2193925321303210219392532130321021939253439132104395219392539031) = box18909_9_gram258_run0 :=
  box18909_9_gram258_run0_eq

private def box18909_9_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram258_run0 0 0 5 9 (113945084254009) false).map Grid.toRows)
private def box18909_9_gram258_left : Option (Grid 12) := box18909_9_gram258_leftRows.map Grid.ofRows
private theorem box18909_9_gram258_left_eq : splitChild? row18909Orientation.signs box18909_9_gram258_run0 0 0 5 9 (113945084254009) false = box18909_9_gram258_left := by decide +kernel

private def box18909_9_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram258_run0 0 0 5 9 (113945084254009) true).map Grid.toRows)
private def box18909_9_gram258_right : Option (Grid 12) := box18909_9_gram258_rightRows.map Grid.ofRows
private theorem box18909_9_gram258_right_eq : splitChild? row18909Orientation.signs box18909_9_gram258_run0 0 0 5 9 (113945084254009) true = box18909_9_gram258_right := by decide +kernel

private def box18909_9_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram258_left.bind (run row18909Orientation.signs 9 0x219392536052502121303210219392533210))).map Grid.toRows)
private def box18909_9_gram259_run0 : Option (Grid 12) := box18909_9_gram259_run0Rows.map Grid.ofRows
private theorem box18909_9_gram259_run0_eq : (box18909_9_gram258_left.bind (run row18909Orientation.signs 9 0x219392536052502121303210219392533210)) = box18909_9_gram259_run0 := by decide +kernel

private theorem box18909_9_gram259_run : box18909_9_gram258_left.bind (run row18909Orientation.signs 9 0x219392536052502121303210219392533210) = box18909_9_gram259_run0 :=
  box18909_9_gram259_run0_eq

private def box18909_9_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram259_run0 0 0 1 9 (97293721387601) false).map Grid.toRows)
private def box18909_9_gram259_left : Option (Grid 12) := box18909_9_gram259_leftRows.map Grid.ofRows
private theorem box18909_9_gram259_left_eq : splitChild? row18909Orientation.signs box18909_9_gram259_run0 0 0 1 9 (97293721387601) false = box18909_9_gram259_left := by decide +kernel

private def box18909_9_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram259_run0 0 0 1 9 (97293721387601) true).map Grid.toRows)
private def box18909_9_gram259_right : Option (Grid 12) := box18909_9_gram259_rightRows.map Grid.ofRows
private theorem box18909_9_gram259_right_eq : splitChild? row18909Orientation.signs box18909_9_gram259_run0 0 0 1 9 (97293721387601) true = box18909_9_gram259_right := by decide +kernel

private def box18909_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram259_left.bind (run row18909Orientation.signs 7 0x4321429664936392439192316390))).map Grid.toRows)
private def box18909_9_gram260_run0 : Option (Grid 12) := box18909_9_gram260_run0Rows.map Grid.ofRows
private theorem box18909_9_gram260_run0_eq : (box18909_9_gram259_left.bind (run row18909Orientation.signs 7 0x4321429664936392439192316390)) = box18909_9_gram260_run0 := by decide +kernel

private theorem box18909_9_gram260_run : box18909_9_gram259_left.bind (run row18909Orientation.signs 7 0x4321429664936392439192316390) = box18909_9_gram260_run0 :=
  box18909_9_gram260_run0_eq

def box18909_9_gram260 : Tree 12 := .close 7 0x4321429664936392439192316390
private theorem box18909_9_gram260_checked : box18909_9_gram260.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram259_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram260_run (by decide +kernel)

private def box18909_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram259_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619464936193925363926390213032102193925353914391905121303210))).map Grid.toRows)
private def box18909_9_gram261_run0 : Option (Grid 12) := box18909_9_gram261_run0Rows.map Grid.ofRows
private theorem box18909_9_gram261_run0_eq : (box18909_9_gram259_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619464936193925363926390213032102193925353914391905121303210)) = box18909_9_gram261_run0 := by decide +kernel

private theorem box18909_9_gram261_run : box18909_9_gram259_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619464936193925363926390213032102193925353914391905121303210) = box18909_9_gram261_run0 :=
  box18909_9_gram261_run0_eq

def box18909_9_gram261 : Tree 12 := .close 20 0x43212130321042962196619464936193925363926390213032102193925353914391905121303210
private theorem box18909_9_gram261_checked : box18909_9_gram261.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram259_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram261_run (by decide +kernel)

def box18909_9_gram259 : Tree 12 := .split 9 0x219392536052502121303210219392533210 1 9 (97293721387601) box18909_9_gram260 box18909_9_gram261
private theorem box18909_9_gram259_checked : box18909_9_gram259.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram258_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram259_run box18909_9_gram259_left_eq box18909_9_gram259_right_eq box18909_9_gram260_checked box18909_9_gram261_checked

private def box18909_9_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram258_right.bind (run row18909Orientation.signs 32 0x94329341924132419231423143212130321042966493219392536392923142316390213032102193925360529051923150212130321021939253539121303210))).map Grid.toRows)
private def box18909_9_gram262_run0 : Option (Grid 12) := box18909_9_gram262_run0Rows.map Grid.ofRows
private theorem box18909_9_gram262_run0_eq : (box18909_9_gram258_right.bind (run row18909Orientation.signs 32 0x94329341924132419231423143212130321042966493219392536392923142316390213032102193925360529051923150212130321021939253539121303210)) = box18909_9_gram262_run0 := by decide +kernel

private theorem box18909_9_gram262_run : box18909_9_gram258_right.bind (run row18909Orientation.signs 32 0x94329341924132419231423143212130321042966493219392536392923142316390213032102193925360529051923150212130321021939253539121303210) = box18909_9_gram262_run0 :=
  box18909_9_gram262_run0_eq

def box18909_9_gram262 : Tree 12 := .close 32 0x94329341924132419231423143212130321042966493219392536392923142316390213032102193925360529051923150212130321021939253539121303210
private theorem box18909_9_gram262_checked : box18909_9_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram258_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram262_run (by decide +kernel)

def box18909_9_gram258 : Tree 12 := .split 16 0x2193925321303210219392532130321021939253439132104395219392539031 5 9 (113945084254009) box18909_9_gram259 box18909_9_gram262
private theorem box18909_9_gram258_checked : box18909_9_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram250_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram258_run box18909_9_gram258_left_eq box18909_9_gram258_right_eq box18909_9_gram259_checked box18909_9_gram262_checked

def box18909_9_gram250 : Tree 12 := .split 2 0x54919051 3 9 (-46338011280155) box18909_9_gram251 box18909_9_gram258
private theorem box18909_9_gram250_checked : box18909_9_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram249_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram250_run box18909_9_gram250_left_eq box18909_9_gram250_right_eq box18909_9_gram251_checked box18909_9_gram258_checked

private def box18909_9_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram249_right.bind (run row18909Orientation.signs 19 0x9174759174915491435190517541917474915491917474914371984165947194917474915491))).map Grid.toRows)
private def box18909_9_gram263_run0 : Option (Grid 12) := box18909_9_gram263_run0Rows.map Grid.ofRows
private theorem box18909_9_gram263_run0_eq : (box18909_9_gram249_right.bind (run row18909Orientation.signs 19 0x9174759174915491435190517541917474915491917474914371984165947194917474915491)) = box18909_9_gram263_run0 := by decide +kernel

private theorem box18909_9_gram263_run : box18909_9_gram249_right.bind (run row18909Orientation.signs 19 0x9174759174915491435190517541917474915491917474914371984165947194917474915491) = box18909_9_gram263_run0 :=
  box18909_9_gram263_run0_eq

private def box18909_9_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram263_run0 0 0 3 9 (-46338011280155) false).map Grid.toRows)
private def box18909_9_gram263_left : Option (Grid 12) := box18909_9_gram263_leftRows.map Grid.ofRows
private theorem box18909_9_gram263_left_eq : splitChild? row18909Orientation.signs box18909_9_gram263_run0 0 0 3 9 (-46338011280155) false = box18909_9_gram263_left := by decide +kernel

private def box18909_9_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram263_run0 0 0 3 9 (-46338011280155) true).map Grid.toRows)
private def box18909_9_gram263_right : Option (Grid 12) := box18909_9_gram263_rightRows.map Grid.ofRows
private theorem box18909_9_gram263_right_eq : splitChild? row18909Orientation.signs box18909_9_gram263_run0 0 0 3 9 (-46338011280155) true = box18909_9_gram263_right := by decide +kernel

private def box18909_9_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram263_left.bind (run row18909Orientation.signs 11 0x21532130321021536052321050932153534143919031))).map Grid.toRows)
private def box18909_9_gram264_run0 : Option (Grid 12) := box18909_9_gram264_run0Rows.map Grid.ofRows
private theorem box18909_9_gram264_run0_eq : (box18909_9_gram263_left.bind (run row18909Orientation.signs 11 0x21532130321021536052321050932153534143919031)) = box18909_9_gram264_run0 := by decide +kernel

private theorem box18909_9_gram264_run : box18909_9_gram263_left.bind (run row18909Orientation.signs 11 0x21532130321021536052321050932153534143919031) = box18909_9_gram264_run0 :=
  box18909_9_gram264_run0_eq

private def box18909_9_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram264_run0 0 0 5 9 (113945084254009) false).map Grid.toRows)
private def box18909_9_gram264_left : Option (Grid 12) := box18909_9_gram264_leftRows.map Grid.ofRows
private theorem box18909_9_gram264_left_eq : splitChild? row18909Orientation.signs box18909_9_gram264_run0 0 0 5 9 (113945084254009) false = box18909_9_gram264_left := by decide +kernel

private def box18909_9_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram264_run0 0 0 5 9 (113945084254009) true).map Grid.toRows)
private def box18909_9_gram264_right : Option (Grid 12) := box18909_9_gram264_rightRows.map Grid.ofRows
private theorem box18909_9_gram264_right_eq : splitChild? row18909Orientation.signs box18909_9_gram264_run0 0 0 5 9 (113945084254009) true = box18909_9_gram264_right := by decide +kernel

private def box18909_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram264_left.bind (run row18909Orientation.signs 19 0x9165619464536152653263916390619464536052653250316390321063952153549153919051))).map Grid.toRows)
private def box18909_9_gram265_run0 : Option (Grid 12) := box18909_9_gram265_run0Rows.map Grid.ofRows
private theorem box18909_9_gram265_run0_eq : (box18909_9_gram264_left.bind (run row18909Orientation.signs 19 0x9165619464536152653263916390619464536052653250316390321063952153549153919051)) = box18909_9_gram265_run0 := by decide +kernel

private theorem box18909_9_gram265_run : box18909_9_gram264_left.bind (run row18909Orientation.signs 19 0x9165619464536152653263916390619464536052653250316390321063952153549153919051) = box18909_9_gram265_run0 :=
  box18909_9_gram265_run0_eq

def box18909_9_gram265 : Tree 12 := .close 19 0x9165619464536152653263916390619464536052653250316390321063952153549153919051
private theorem box18909_9_gram265_checked : box18909_9_gram265.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram264_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram265_run (by decide +kernel)

private def box18909_9_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram264_right.bind (run row18909Orientation.signs 32 0x5431542143212130321042962194926392535362423163216390213032104296619421949253605264916471926160515021213032104296619421949253615265326391647163902130321042966194609364539253215361526052653276a176916391423121303210a195619450936453215361526532a971534163906395a195a97575935491905121303210))).map Grid.toRows)
private def box18909_9_gram266_run0 : Option (Grid 12) := box18909_9_gram266_run0Rows.map Grid.ofRows
private theorem box18909_9_gram266_run0_eq : (box18909_9_gram264_right.bind (run row18909Orientation.signs 32 0x5431542143212130321042962194926392535362423163216390213032104296619421949253605264916471926160515021213032104296619421949253615265326391647163902130321042966194609364539253215361526052653276a176916391423121303210a195619450936453215361526532a971534163906395a195a97575935491905121303210)) = box18909_9_gram266_run0 := by decide +kernel

private def box18909_9_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram266_run0.bind (run row18909Orientation.signs 32 0x543154214321213032104296219492639253536242316321639021303210429661942194925360526491647192616051502121303210429661942194925361526532639164716390213032104296))).map Grid.toRows)
private def box18909_9_gram266_run32 : Option (Grid 12) := box18909_9_gram266_run32Rows.map Grid.ofRows
private theorem box18909_9_gram266_run32_eq : (box18909_9_gram266_run0.bind (run row18909Orientation.signs 32 0x543154214321213032104296219492639253536242316321639021303210429661942194925360526491647192616051502121303210429661942194925361526532639164716390213032104296)) = box18909_9_gram266_run32 := by decide +kernel

private def box18909_9_gram266_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram266_run32.bind (run row18909Orientation.signs 7 0x5431542143212130321042962194))).map Grid.toRows)
private def box18909_9_gram266_run64 : Option (Grid 12) := box18909_9_gram266_run64Rows.map Grid.ofRows
private theorem box18909_9_gram266_run64_eq : (box18909_9_gram266_run32.bind (run row18909Orientation.signs 7 0x5431542143212130321042962194)) = box18909_9_gram266_run64 := by decide +kernel

private theorem box18909_9_gram266_run : box18909_9_gram264_right.bind (run row18909Orientation.signs 71 0x5431542143212130321042962194926392535362423163216390213032104296619421949253605264916471926160515021213032104296619421949253615265326391647163902130321042966194609364539253215361526052653276a176916391423121303210a195619450936453215361526532a971534163906395a195a97575935491905121303210) = box18909_9_gram266_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x5431542143212130321042962194926392535362423163216390213032104296619421949253605264916471926160515021213032104296619421949253615265326391647163902130321042966194609364539253215361526052653276a176916391423121303210a195619450936453215361526532a971534163906395a195a97575935491905121303210 box18909_9_gram266_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x543154214321213032104296219492639253536242316321639021303210429661942194925360526491647192616051502121303210429661942194925361526532639164716390213032104296 box18909_9_gram266_run32_eq (box18909_9_gram266_run64_eq))

def box18909_9_gram266 : Tree 12 := .close 71 0x5431542143212130321042962194926392535362423163216390213032104296619421949253605264916471926160515021213032104296619421949253615265326391647163902130321042966194609364539253215361526052653276a176916391423121303210a195619450936453215361526532a971534163906395a195a97575935491905121303210
private theorem box18909_9_gram266_checked : box18909_9_gram266.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram264_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram266_run (by decide +kernel)

def box18909_9_gram264 : Tree 12 := .split 11 0x21532130321021536052321050932153534143919031 5 9 (113945084254009) box18909_9_gram265 box18909_9_gram266
private theorem box18909_9_gram264_checked : box18909_9_gram264.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram263_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram264_run box18909_9_gram264_left_eq box18909_9_gram264_right_eq box18909_9_gram265_checked box18909_9_gram266_checked

private def box18909_9_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram263_right.bind (run row18909Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box18909_9_gram267_run0 : Option (Grid 12) := box18909_9_gram267_run0Rows.map Grid.ofRows
private theorem box18909_9_gram267_run0_eq : (box18909_9_gram263_right.bind (run row18909Orientation.signs 2 0x40314391)) = box18909_9_gram267_run0 := by decide +kernel

private theorem box18909_9_gram267_run : box18909_9_gram263_right.bind (run row18909Orientation.signs 2 0x40314391) = box18909_9_gram267_run0 :=
  box18909_9_gram267_run0_eq

private def box18909_9_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram267_run0 0 0 5 9 (113945084254009) false).map Grid.toRows)
private def box18909_9_gram267_left : Option (Grid 12) := box18909_9_gram267_leftRows.map Grid.ofRows
private theorem box18909_9_gram267_left_eq : splitChild? row18909Orientation.signs box18909_9_gram267_run0 0 0 5 9 (113945084254009) false = box18909_9_gram267_left := by decide +kernel

private def box18909_9_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram267_run0 0 0 5 9 (113945084254009) true).map Grid.toRows)
private def box18909_9_gram267_right : Option (Grid 12) := box18909_9_gram267_rightRows.map Grid.ofRows
private theorem box18909_9_gram267_right_eq : splitChild? row18909Orientation.signs box18909_9_gram267_run0 0 0 5 9 (113945084254009) true = box18909_9_gram267_right := by decide +kernel

private def box18909_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram267_left.bind (run row18909Orientation.signs 27 0x924142319240213032104296219464536532639142316390329042966194609264988690984092536092905150413290925354919051))).map Grid.toRows)
private def box18909_9_gram268_run0 : Option (Grid 12) := box18909_9_gram268_run0Rows.map Grid.ofRows
private theorem box18909_9_gram268_run0_eq : (box18909_9_gram267_left.bind (run row18909Orientation.signs 27 0x924142319240213032104296219464536532639142316390329042966194609264988690984092536092905150413290925354919051)) = box18909_9_gram268_run0 := by decide +kernel

private theorem box18909_9_gram268_run : box18909_9_gram267_left.bind (run row18909Orientation.signs 27 0x924142319240213032104296219464536532639142316390329042966194609264988690984092536092905150413290925354919051) = box18909_9_gram268_run0 :=
  box18909_9_gram268_run0_eq

def box18909_9_gram268 : Tree 12 := .close 27 0x924142319240213032104296219464536532639142316390329042966194609264988690984092536092905150413290925354919051
private theorem box18909_9_gram268_checked : box18909_9_gram268.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram267_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram268_run (by decide +kernel)

private def box18909_9_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram267_right.bind (run row18909Orientation.signs 9 0x329092539051502121303290639592539051))).map Grid.toRows)
private def box18909_9_gram269_run0 : Option (Grid 12) := box18909_9_gram269_run0Rows.map Grid.ofRows
private theorem box18909_9_gram269_run0_eq : (box18909_9_gram267_right.bind (run row18909Orientation.signs 9 0x329092539051502121303290639592539051)) = box18909_9_gram269_run0 := by decide +kernel

private theorem box18909_9_gram269_run : box18909_9_gram267_right.bind (run row18909Orientation.signs 9 0x329092539051502121303290639592539051) = box18909_9_gram269_run0 :=
  box18909_9_gram269_run0_eq

private def box18909_9_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram269_run0 0 0 3 9 (-34827709071035) false).map Grid.toRows)
private def box18909_9_gram269_left : Option (Grid 12) := box18909_9_gram269_leftRows.map Grid.ofRows
private theorem box18909_9_gram269_left_eq : splitChild? row18909Orientation.signs box18909_9_gram269_run0 0 0 3 9 (-34827709071035) false = box18909_9_gram269_left := by decide +kernel

private def box18909_9_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram269_run0 0 0 3 9 (-34827709071035) true).map Grid.toRows)
private def box18909_9_gram269_right : Option (Grid 12) := box18909_9_gram269_rightRows.map Grid.ofRows
private theorem box18909_9_gram269_right_eq : splitChild? row18909Orientation.signs box18909_9_gram269_run0 0 0 3 9 (-34827709071035) true = box18909_9_gram269_right := by decide +kernel

private def box18909_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram269_left.bind (run row18909Orientation.signs 32 0x92412130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130))).map Grid.toRows)
private def box18909_9_gram270_run0 : Option (Grid 12) := box18909_9_gram270_run0Rows.map Grid.ofRows
private theorem box18909_9_gram270_run0_eq : (box18909_9_gram269_left.bind (run row18909Orientation.signs 32 0x92412130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130)) = box18909_9_gram270_run0 := by decide +kernel

private theorem box18909_9_gram270_run : box18909_9_gram269_left.bind (run row18909Orientation.signs 32 0x92412130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130) = box18909_9_gram270_run0 :=
  box18909_9_gram270_run0_eq

def box18909_9_gram270 : Tree 12 := .close 32 0x92412130321042962194645392536532639142316390329021304296619464539253605265325021639032902130639592532153605243919031502132902130
private theorem box18909_9_gram270_checked : box18909_9_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram269_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram270_run (by decide +kernel)

private def box18909_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram269_right.bind (run row18909Orientation.signs 31 0x4321213032104296219464536532639142316390329021304296619464539253605265325021639032902130321021939253605243919031502132902130))).map Grid.toRows)
private def box18909_9_gram271_run0 : Option (Grid 12) := box18909_9_gram271_run0Rows.map Grid.ofRows
private theorem box18909_9_gram271_run0_eq : (box18909_9_gram269_right.bind (run row18909Orientation.signs 31 0x4321213032104296219464536532639142316390329021304296619464539253605265325021639032902130321021939253605243919031502132902130)) = box18909_9_gram271_run0 := by decide +kernel

private theorem box18909_9_gram271_run : box18909_9_gram269_right.bind (run row18909Orientation.signs 31 0x4321213032104296219464536532639142316390329021304296619464539253605265325021639032902130321021939253605243919031502132902130) = box18909_9_gram271_run0 :=
  box18909_9_gram271_run0_eq

def box18909_9_gram271 : Tree 12 := .close 31 0x4321213032104296219464536532639142316390329021304296619464539253605265325021639032902130321021939253605243919031502132902130
private theorem box18909_9_gram271_checked : box18909_9_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram269_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram271_run (by decide +kernel)

def box18909_9_gram269 : Tree 12 := .split 9 0x329092539051502121303290639592539051 3 9 (-34827709071035) box18909_9_gram270 box18909_9_gram271
private theorem box18909_9_gram269_checked : box18909_9_gram269.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram267_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram269_run box18909_9_gram269_left_eq box18909_9_gram269_right_eq box18909_9_gram270_checked box18909_9_gram271_checked

def box18909_9_gram267 : Tree 12 := .split 2 0x40314391 5 9 (113945084254009) box18909_9_gram268 box18909_9_gram269
private theorem box18909_9_gram267_checked : box18909_9_gram267.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram263_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram267_run box18909_9_gram267_left_eq box18909_9_gram267_right_eq box18909_9_gram268_checked box18909_9_gram269_checked

def box18909_9_gram263 : Tree 12 := .split 19 0x9174759174915491435190517541917474915491917474914371984165947194917474915491 3 9 (-46338011280155) box18909_9_gram264 box18909_9_gram267
private theorem box18909_9_gram263_checked : box18909_9_gram263.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram249_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram263_run box18909_9_gram263_left_eq box18909_9_gram263_right_eq box18909_9_gram264_checked box18909_9_gram267_checked

def box18909_9_gram249 : Tree 12 := .split 0 0x0 1 9 (111150878002374) box18909_9_gram250 box18909_9_gram263
private theorem box18909_9_gram249_checked : box18909_9_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram235_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram249_run box18909_9_gram249_left_eq box18909_9_gram249_right_eq box18909_9_gram250_checked box18909_9_gram263_checked

def box18909_9_gram235 : Tree 12 := .split 0 0x0 5 9 (96981885010838) box18909_9_gram236 box18909_9_gram249
theorem box18909_9_gram235_checked : box18909_9_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram215_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram235_run box18909_9_gram235_left_eq box18909_9_gram235_right_eq box18909_9_gram236_checked box18909_9_gram249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
