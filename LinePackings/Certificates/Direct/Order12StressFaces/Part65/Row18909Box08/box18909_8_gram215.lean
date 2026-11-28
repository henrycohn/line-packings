module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_8_gram215_run : box18909_8_gram195_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram195_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram195_right

private def box18909_8_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram195_right 0 0 5 9 (95748910484305) false).map Grid.toRows)
private def box18909_8_gram215_left : Option (Grid 12) := box18909_8_gram215_leftRows.map Grid.ofRows
private theorem box18909_8_gram215_left_eq : splitChild? row18909Orientation.signs box18909_8_gram195_right 0 0 5 9 (95748910484305) false = box18909_8_gram215_left := by decide +kernel

private def box18909_8_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram195_right 0 0 5 9 (95748910484305) true).map Grid.toRows)
private def box18909_8_gram215_right : Option (Grid 12) := box18909_8_gram215_rightRows.map Grid.ofRows
private theorem box18909_8_gram215_right_eq : splitChild? row18909Orientation.signs box18909_8_gram195_right 0 0 5 9 (95748910484305) true = box18909_8_gram215_right := by decide +kernel

private theorem box18909_8_gram216_run : box18909_8_gram215_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram215_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram215_left

private def box18909_8_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram215_left 0 0 1 9 (110602478484299) false).map Grid.toRows)
private def box18909_8_gram216_left : Option (Grid 12) := box18909_8_gram216_leftRows.map Grid.ofRows
private theorem box18909_8_gram216_left_eq : splitChild? row18909Orientation.signs box18909_8_gram215_left 0 0 1 9 (110602478484299) false = box18909_8_gram216_left := by decide +kernel

private def box18909_8_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram215_left 0 0 1 9 (110602478484299) true).map Grid.toRows)
private def box18909_8_gram216_right : Option (Grid 12) := box18909_8_gram216_rightRows.map Grid.ofRows
private theorem box18909_8_gram216_right_eq : splitChild? row18909Orientation.signs box18909_8_gram215_left 0 0 1 9 (110602478484299) true = box18909_8_gram216_right := by decide +kernel

private def box18909_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram216_left.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_8_gram217_run0 : Option (Grid 12) := box18909_8_gram217_run0Rows.map Grid.ofRows
private theorem box18909_8_gram217_run0_eq : (box18909_8_gram216_left.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_8_gram217_run0 := by decide +kernel

private theorem box18909_8_gram217_run : box18909_8_gram216_left.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_8_gram217_run0 :=
  box18909_8_gram217_run0_eq

private def box18909_8_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram217_run0 0 0 3 9 (-45341255885944) false).map Grid.toRows)
private def box18909_8_gram217_left : Option (Grid 12) := box18909_8_gram217_leftRows.map Grid.ofRows
private theorem box18909_8_gram217_left_eq : splitChild? row18909Orientation.signs box18909_8_gram217_run0 0 0 3 9 (-45341255885944) false = box18909_8_gram217_left := by decide +kernel

private def box18909_8_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram217_run0 0 0 3 9 (-45341255885944) true).map Grid.toRows)
private def box18909_8_gram217_right : Option (Grid 12) := box18909_8_gram217_rightRows.map Grid.ofRows
private theorem box18909_8_gram217_right_eq : splitChild? row18909Orientation.signs box18909_8_gram217_run0 0 0 3 9 (-45341255885944) true = box18909_8_gram217_right := by decide +kernel

private theorem box18909_8_gram218_run : box18909_8_gram217_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram217_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram217_left

private def box18909_8_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram217_left 0 0 5 9 (78441528684424) false).map Grid.toRows)
private def box18909_8_gram218_left : Option (Grid 12) := box18909_8_gram218_leftRows.map Grid.ofRows
private theorem box18909_8_gram218_left_eq : splitChild? row18909Orientation.signs box18909_8_gram217_left 0 0 5 9 (78441528684424) false = box18909_8_gram218_left := by decide +kernel

private def box18909_8_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram217_left 0 0 5 9 (78441528684424) true).map Grid.toRows)
private def box18909_8_gram218_right : Option (Grid 12) := box18909_8_gram218_rightRows.map Grid.ofRows
private theorem box18909_8_gram218_right_eq : splitChild? row18909Orientation.signs box18909_8_gram217_left 0 0 5 9 (78441528684424) true = box18909_8_gram218_right := by decide +kernel

private def box18909_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram218_left.bind (run row18909Orientation.signs 19 0x3120219661956594619464536152653263916194659364936392639060924395925354915391))).map Grid.toRows)
private def box18909_8_gram219_run0 : Option (Grid 12) := box18909_8_gram219_run0Rows.map Grid.ofRows
private theorem box18909_8_gram219_run0_eq : (box18909_8_gram218_left.bind (run row18909Orientation.signs 19 0x3120219661956594619464536152653263916194659364936392639060924395925354915391)) = box18909_8_gram219_run0 := by decide +kernel

private theorem box18909_8_gram219_run : box18909_8_gram218_left.bind (run row18909Orientation.signs 19 0x3120219661956594619464536152653263916194659364936392639060924395925354915391) = box18909_8_gram219_run0 :=
  box18909_8_gram219_run0_eq

def box18909_8_gram219 : Tree 12 := .close 19 0x3120219661956594619464536152653263916194659364936392639060924395925354915391
private theorem box18909_8_gram219_checked : box18909_8_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram218_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram219_run (by decide +kernel)

private def box18909_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram218_right.bind (run row18909Orientation.signs 3 0x639060929253))).map Grid.toRows)
private def box18909_8_gram220_run0 : Option (Grid 12) := box18909_8_gram220_run0Rows.map Grid.ofRows
private theorem box18909_8_gram220_run0_eq : (box18909_8_gram218_right.bind (run row18909Orientation.signs 3 0x639060929253)) = box18909_8_gram220_run0 := by decide +kernel

private theorem box18909_8_gram220_run : box18909_8_gram218_right.bind (run row18909Orientation.signs 3 0x639060929253) = box18909_8_gram220_run0 :=
  box18909_8_gram220_run0_eq

private def box18909_8_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram220_run0 0 0 1 9 (96742784087540) false).map Grid.toRows)
private def box18909_8_gram220_left : Option (Grid 12) := box18909_8_gram220_leftRows.map Grid.ofRows
private theorem box18909_8_gram220_left_eq : splitChild? row18909Orientation.signs box18909_8_gram220_run0 0 0 1 9 (96742784087540) false = box18909_8_gram220_left := by decide +kernel

private def box18909_8_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram220_run0 0 0 1 9 (96742784087540) true).map Grid.toRows)
private def box18909_8_gram220_right : Option (Grid 12) := box18909_8_gram220_rightRows.map Grid.ofRows
private theorem box18909_8_gram220_right_eq : splitChild? row18909Orientation.signs box18909_8_gram220_run0 0 0 1 9 (96742784087540) true = box18909_8_gram220_right := by decide +kernel

private def box18909_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram220_left.bind (run row18909Orientation.signs 29 0x54325341324142314321213032104296219661946453925361526532639163903290619465936493609263909253609254915391439190519031))).map Grid.toRows)
private def box18909_8_gram221_run0 : Option (Grid 12) := box18909_8_gram221_run0Rows.map Grid.ofRows
private theorem box18909_8_gram221_run0_eq : (box18909_8_gram220_left.bind (run row18909Orientation.signs 29 0x54325341324142314321213032104296219661946453925361526532639163903290619465936493609263909253609254915391439190519031)) = box18909_8_gram221_run0 := by decide +kernel

private theorem box18909_8_gram221_run : box18909_8_gram220_left.bind (run row18909Orientation.signs 29 0x54325341324142314321213032104296219661946453925361526532639163903290619465936493609263909253609254915391439190519031) = box18909_8_gram221_run0 :=
  box18909_8_gram221_run0_eq

def box18909_8_gram221 : Tree 12 := .close 29 0x54325341324142314321213032104296219661946453925361526532639163903290619465936493609263909253609254915391439190519031
private theorem box18909_8_gram221_checked : box18909_8_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram220_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram221_run (by decide +kernel)

private def box18909_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram220_right.bind (run row18909Orientation.signs 24 0x542121305420321042962196619461936453639265324231503140316390329063956593925360925491539143919051))).map Grid.toRows)
private def box18909_8_gram222_run0 : Option (Grid 12) := box18909_8_gram222_run0Rows.map Grid.ofRows
private theorem box18909_8_gram222_run0_eq : (box18909_8_gram220_right.bind (run row18909Orientation.signs 24 0x542121305420321042962196619461936453639265324231503140316390329063956593925360925491539143919051)) = box18909_8_gram222_run0 := by decide +kernel

private theorem box18909_8_gram222_run : box18909_8_gram220_right.bind (run row18909Orientation.signs 24 0x542121305420321042962196619461936453639265324231503140316390329063956593925360925491539143919051) = box18909_8_gram222_run0 :=
  box18909_8_gram222_run0_eq

def box18909_8_gram222 : Tree 12 := .close 24 0x542121305420321042962196619461936453639265324231503140316390329063956593925360925491539143919051
private theorem box18909_8_gram222_checked : box18909_8_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram220_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram222_run (by decide +kernel)

def box18909_8_gram220 : Tree 12 := .split 3 0x639060929253 1 9 (96742784087540) box18909_8_gram221 box18909_8_gram222
private theorem box18909_8_gram220_checked : box18909_8_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram218_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram220_run box18909_8_gram220_left_eq box18909_8_gram220_right_eq box18909_8_gram221_checked box18909_8_gram222_checked

def box18909_8_gram218 : Tree 12 := .split 0 0x0 5 9 (78441528684424) box18909_8_gram219 box18909_8_gram220
private theorem box18909_8_gram218_checked : box18909_8_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram217_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram218_run box18909_8_gram218_left_eq box18909_8_gram218_right_eq box18909_8_gram219_checked box18909_8_gram220_checked

private def box18909_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram217_right.bind (run row18909Orientation.signs 4 0x6092423192534391))).map Grid.toRows)
private def box18909_8_gram223_run0 : Option (Grid 12) := box18909_8_gram223_run0Rows.map Grid.ofRows
private theorem box18909_8_gram223_run0_eq : (box18909_8_gram217_right.bind (run row18909Orientation.signs 4 0x6092423192534391)) = box18909_8_gram223_run0 := by decide +kernel

private theorem box18909_8_gram223_run : box18909_8_gram217_right.bind (run row18909Orientation.signs 4 0x6092423192534391) = box18909_8_gram223_run0 :=
  box18909_8_gram223_run0_eq

private def box18909_8_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram223_run0 0 0 5 9 (78441528684424) false).map Grid.toRows)
private def box18909_8_gram223_left : Option (Grid 12) := box18909_8_gram223_leftRows.map Grid.ofRows
private theorem box18909_8_gram223_left_eq : splitChild? row18909Orientation.signs box18909_8_gram223_run0 0 0 5 9 (78441528684424) false = box18909_8_gram223_left := by decide +kernel

private def box18909_8_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram223_run0 0 0 5 9 (78441528684424) true).map Grid.toRows)
private def box18909_8_gram223_right : Option (Grid 12) := box18909_8_gram223_rightRows.map Grid.ofRows
private theorem box18909_8_gram223_right_eq : splitChild? row18909Orientation.signs box18909_8_gram223_run0 0 0 5 9 (78441528684424) true = box18909_8_gram223_right := by decide +kernel

private def box18909_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram223_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653265916391321021966194649361936392639092539051))).map Grid.toRows)
private def box18909_8_gram224_run0 : Option (Grid 12) := box18909_8_gram224_run0Rows.map Grid.ofRows
private theorem box18909_8_gram224_run0_eq : (box18909_8_gram223_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653265916391321021966194649361936392639092539051)) = box18909_8_gram224_run0 := by decide +kernel

private theorem box18909_8_gram224_run : box18909_8_gram223_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653265916391321021966194649361936392639092539051) = box18909_8_gram224_run0 :=
  box18909_8_gram224_run0_eq

def box18909_8_gram224 : Tree 12 := .close 18 0x312021966195619464536152653265916391321021966194649361936392639092539051
private theorem box18909_8_gram224_checked : box18909_8_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram223_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram224_run (by decide +kernel)

private def box18909_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram223_right.bind (run row18909Orientation.signs 28 0x3062605263426042504265326432603263919341423140314321213032104296219464536532639142966194659364936392639060929253))).map Grid.toRows)
private def box18909_8_gram225_run0 : Option (Grid 12) := box18909_8_gram225_run0Rows.map Grid.ofRows
private theorem box18909_8_gram225_run0_eq : (box18909_8_gram223_right.bind (run row18909Orientation.signs 28 0x3062605263426042504265326432603263919341423140314321213032104296219464536532639142966194659364936392639060929253)) = box18909_8_gram225_run0 := by decide +kernel

private theorem box18909_8_gram225_run : box18909_8_gram223_right.bind (run row18909Orientation.signs 28 0x3062605263426042504265326432603263919341423140314321213032104296219464536532639142966194659364936392639060929253) = box18909_8_gram225_run0 :=
  box18909_8_gram225_run0_eq

def box18909_8_gram225 : Tree 12 := .close 28 0x3062605263426042504265326432603263919341423140314321213032104296219464536532639142966194659364936392639060929253
private theorem box18909_8_gram225_checked : box18909_8_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram223_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram225_run (by decide +kernel)

def box18909_8_gram223 : Tree 12 := .split 4 0x6092423192534391 5 9 (78441528684424) box18909_8_gram224 box18909_8_gram225
private theorem box18909_8_gram223_checked : box18909_8_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram217_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram223_run box18909_8_gram223_left_eq box18909_8_gram223_right_eq box18909_8_gram224_checked box18909_8_gram225_checked

def box18909_8_gram217 : Tree 12 := .split 3 0x435154919051 3 9 (-45341255885944) box18909_8_gram218 box18909_8_gram223
private theorem box18909_8_gram217_checked : box18909_8_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram216_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram217_run box18909_8_gram217_left_eq box18909_8_gram217_right_eq box18909_8_gram218_checked box18909_8_gram223_checked

private def box18909_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram216_right.bind (run row18909Orientation.signs 25 0x2153605250414031321091746593749154914351905163906194917421537491549153919174749191747491437190517194))).map Grid.toRows)
private def box18909_8_gram226_run0 : Option (Grid 12) := box18909_8_gram226_run0Rows.map Grid.ofRows
private theorem box18909_8_gram226_run0_eq : (box18909_8_gram216_right.bind (run row18909Orientation.signs 25 0x2153605250414031321091746593749154914351905163906194917421537491549153919174749191747491437190517194)) = box18909_8_gram226_run0 := by decide +kernel

private theorem box18909_8_gram226_run : box18909_8_gram216_right.bind (run row18909Orientation.signs 25 0x2153605250414031321091746593749154914351905163906194917421537491549153919174749191747491437190517194) = box18909_8_gram226_run0 :=
  box18909_8_gram226_run0_eq

private def box18909_8_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram226_run0 0 0 3 9 (-45341255885944) false).map Grid.toRows)
private def box18909_8_gram226_left : Option (Grid 12) := box18909_8_gram226_leftRows.map Grid.ofRows
private theorem box18909_8_gram226_left_eq : splitChild? row18909Orientation.signs box18909_8_gram226_run0 0 0 3 9 (-45341255885944) false = box18909_8_gram226_left := by decide +kernel

private def box18909_8_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram226_run0 0 0 3 9 (-45341255885944) true).map Grid.toRows)
private def box18909_8_gram226_right : Option (Grid 12) := box18909_8_gram226_rightRows.map Grid.ofRows
private theorem box18909_8_gram226_right_eq : splitChild? row18909Orientation.signs box18909_8_gram226_run0 0 0 3 9 (-45341255885944) true = box18909_8_gram226_right := by decide +kernel

private def box18909_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram226_left.bind (run row18909Orientation.signs 23 0x54204296645392536532935143515031403163903210659321535491639153914391905195319031639021303210))).map Grid.toRows)
private def box18909_8_gram227_run0 : Option (Grid 12) := box18909_8_gram227_run0Rows.map Grid.ofRows
private theorem box18909_8_gram227_run0_eq : (box18909_8_gram226_left.bind (run row18909Orientation.signs 23 0x54204296645392536532935143515031403163903210659321535491639153914391905195319031639021303210)) = box18909_8_gram227_run0 := by decide +kernel

private theorem box18909_8_gram227_run : box18909_8_gram226_left.bind (run row18909Orientation.signs 23 0x54204296645392536532935143515031403163903210659321535491639153914391905195319031639021303210) = box18909_8_gram227_run0 :=
  box18909_8_gram227_run0_eq

def box18909_8_gram227 : Tree 12 := .close 23 0x54204296645392536532935143515031403163903210659321535491639153914391905195319031639021303210
private theorem box18909_8_gram227_checked : box18909_8_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram226_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram227_run (by decide +kernel)

private def box18909_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram226_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619461939263645365326391619464936392639060929253539143919031))).map Grid.toRows)
private def box18909_8_gram228_run0 : Option (Grid 12) := box18909_8_gram228_run0Rows.map Grid.ofRows
private theorem box18909_8_gram228_run0_eq : (box18909_8_gram226_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619461939263645365326391619464936392639060929253539143919031)) = box18909_8_gram228_run0 := by decide +kernel

private theorem box18909_8_gram228_run : box18909_8_gram226_right.bind (run row18909Orientation.signs 20 0x43212130321042962196619461939263645365326391619464936392639060929253539143919031) = box18909_8_gram228_run0 :=
  box18909_8_gram228_run0_eq

def box18909_8_gram228 : Tree 12 := .close 20 0x43212130321042962196619461939263645365326391619464936392639060929253539143919031
private theorem box18909_8_gram228_checked : box18909_8_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram226_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram228_run (by decide +kernel)

def box18909_8_gram226 : Tree 12 := .split 25 0x2153605250414031321091746593749154914351905163906194917421537491549153919174749191747491437190517194 3 9 (-45341255885944) box18909_8_gram227 box18909_8_gram228
private theorem box18909_8_gram226_checked : box18909_8_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram216_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram226_run box18909_8_gram226_left_eq box18909_8_gram226_right_eq box18909_8_gram227_checked box18909_8_gram228_checked

def box18909_8_gram216 : Tree 12 := .split 0 0x0 1 9 (110602478484299) box18909_8_gram217 box18909_8_gram226
private theorem box18909_8_gram216_checked : box18909_8_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram215_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram216_run box18909_8_gram216_left_eq box18909_8_gram216_right_eq box18909_8_gram217_checked box18909_8_gram226_checked

private theorem box18909_8_gram229_run : box18909_8_gram215_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram215_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram215_right

private def box18909_8_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram215_right 0 0 1 9 (110982155991281) false).map Grid.toRows)
private def box18909_8_gram229_left : Option (Grid 12) := box18909_8_gram229_leftRows.map Grid.ofRows
private theorem box18909_8_gram229_left_eq : splitChild? row18909Orientation.signs box18909_8_gram215_right 0 0 1 9 (110982155991281) false = box18909_8_gram229_left := by decide +kernel

private def box18909_8_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram215_right 0 0 1 9 (110982155991281) true).map Grid.toRows)
private def box18909_8_gram229_right : Option (Grid 12) := box18909_8_gram229_rightRows.map Grid.ofRows
private theorem box18909_8_gram229_right_eq : splitChild? row18909Orientation.signs box18909_8_gram215_right 0 0 1 9 (110982155991281) true = box18909_8_gram229_right := by decide +kernel

private def box18909_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram229_left.bind (run row18909Orientation.signs 3 0x439554919051))).map Grid.toRows)
private def box18909_8_gram230_run0 : Option (Grid 12) := box18909_8_gram230_run0Rows.map Grid.ofRows
private theorem box18909_8_gram230_run0_eq : (box18909_8_gram229_left.bind (run row18909Orientation.signs 3 0x439554919051)) = box18909_8_gram230_run0 := by decide +kernel

private theorem box18909_8_gram230_run : box18909_8_gram229_left.bind (run row18909Orientation.signs 3 0x439554919051) = box18909_8_gram230_run0 :=
  box18909_8_gram230_run0_eq

private def box18909_8_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram230_run0 0 0 3 9 (-45341255885944) false).map Grid.toRows)
private def box18909_8_gram230_left : Option (Grid 12) := box18909_8_gram230_leftRows.map Grid.ofRows
private theorem box18909_8_gram230_left_eq : splitChild? row18909Orientation.signs box18909_8_gram230_run0 0 0 3 9 (-45341255885944) false = box18909_8_gram230_left := by decide +kernel

private def box18909_8_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram230_run0 0 0 3 9 (-45341255885944) true).map Grid.toRows)
private def box18909_8_gram230_right : Option (Grid 12) := box18909_8_gram230_rightRows.map Grid.ofRows
private theorem box18909_8_gram230_right_eq : splitChild? row18909Orientation.signs box18909_8_gram230_run0 0 0 3 9 (-45341255885944) true = box18909_8_gram230_right := by decide +kernel

private def box18909_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram230_left.bind (run row18909Orientation.signs 2 0x65936390))).map Grid.toRows)
private def box18909_8_gram231_run0 : Option (Grid 12) := box18909_8_gram231_run0Rows.map Grid.ofRows
private theorem box18909_8_gram231_run0_eq : (box18909_8_gram230_left.bind (run row18909Orientation.signs 2 0x65936390)) = box18909_8_gram231_run0 := by decide +kernel

private theorem box18909_8_gram231_run : box18909_8_gram230_left.bind (run row18909Orientation.signs 2 0x65936390) = box18909_8_gram231_run0 :=
  box18909_8_gram231_run0_eq

private def box18909_8_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram231_run0 0 0 5 9 (113056292284186) false).map Grid.toRows)
private def box18909_8_gram231_left : Option (Grid 12) := box18909_8_gram231_leftRows.map Grid.ofRows
private theorem box18909_8_gram231_left_eq : splitChild? row18909Orientation.signs box18909_8_gram231_run0 0 0 5 9 (113056292284186) false = box18909_8_gram231_left := by decide +kernel

private def box18909_8_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram231_run0 0 0 5 9 (113056292284186) true).map Grid.toRows)
private def box18909_8_gram231_right : Option (Grid 12) := box18909_8_gram231_rightRows.map Grid.ofRows
private theorem box18909_8_gram231_right_eq : splitChild? row18909Orientation.signs box18909_8_gram231_run0 0 0 5 9 (113056292284186) true = box18909_8_gram231_right := by decide +kernel

private def box18909_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram231_left.bind (run row18909Orientation.signs 2 0x63959051))).map Grid.toRows)
private def box18909_8_gram232_run0 : Option (Grid 12) := box18909_8_gram232_run0Rows.map Grid.ofRows
private theorem box18909_8_gram232_run0_eq : (box18909_8_gram231_left.bind (run row18909Orientation.signs 2 0x63959051)) = box18909_8_gram232_run0 := by decide +kernel

private theorem box18909_8_gram232_run : box18909_8_gram231_left.bind (run row18909Orientation.signs 2 0x63959051) = box18909_8_gram232_run0 :=
  box18909_8_gram232_run0_eq

private def box18909_8_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram232_run0 0 0 1 9 (96932622841031) false).map Grid.toRows)
private def box18909_8_gram232_left : Option (Grid 12) := box18909_8_gram232_leftRows.map Grid.ofRows
private theorem box18909_8_gram232_left_eq : splitChild? row18909Orientation.signs box18909_8_gram232_run0 0 0 1 9 (96932622841031) false = box18909_8_gram232_left := by decide +kernel

private def box18909_8_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram232_run0 0 0 1 9 (96932622841031) true).map Grid.toRows)
private def box18909_8_gram232_right : Option (Grid 12) := box18909_8_gram232_rightRows.map Grid.ofRows
private theorem box18909_8_gram232_right_eq : splitChild? row18909Orientation.signs box18909_8_gram232_run0 0 0 1 9 (96932622841031) true = box18909_8_gram232_right := by decide +kernel

private def box18909_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram232_left.bind (run row18909Orientation.signs 32 0x312021966195619492536532643263919261423121303210429621966194645392536152653263916390213032106194645360526532502163902130321021535491539143919031))).map Grid.toRows)
private def box18909_8_gram233_run0 : Option (Grid 12) := box18909_8_gram233_run0Rows.map Grid.ofRows
private theorem box18909_8_gram233_run0_eq : (box18909_8_gram232_left.bind (run row18909Orientation.signs 32 0x312021966195619492536532643263919261423121303210429621966194645392536152653263916390213032106194645360526532502163902130321021535491539143919031)) = box18909_8_gram233_run0 := by decide +kernel

private def box18909_8_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram233_run0.bind (run row18909Orientation.signs 4 0x3120219661956194))).map Grid.toRows)
private def box18909_8_gram233_run32 : Option (Grid 12) := box18909_8_gram233_run32Rows.map Grid.ofRows
private theorem box18909_8_gram233_run32_eq : (box18909_8_gram233_run0.bind (run row18909Orientation.signs 4 0x3120219661956194)) = box18909_8_gram233_run32 := by decide +kernel

private theorem box18909_8_gram233_run : box18909_8_gram232_left.bind (run row18909Orientation.signs 36 0x312021966195619492536532643263919261423121303210429621966194645392536152653263916390213032106194645360526532502163902130321021535491539143919031) = box18909_8_gram233_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x312021966195619492536532643263919261423121303210429621966194645392536152653263916390213032106194645360526532502163902130321021535491539143919031 box18909_8_gram233_run0_eq (box18909_8_gram233_run32_eq)

def box18909_8_gram233 : Tree 12 := .close 36 0x312021966195619492536532643263919261423121303210429621966194645392536152653263916390213032106194645360526532502163902130321021535491539143919031
private theorem box18909_8_gram233_checked : box18909_8_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram232_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram233_run (by decide +kernel)

private def box18909_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram232_right.bind (run row18909Orientation.signs 32 0x3120219661959165619464539253615265326391329092404296619464539253653263914231639032906194645392536052653253415041403163905491439190519031))).map Grid.toRows)
private def box18909_8_gram234_run0 : Option (Grid 12) := box18909_8_gram234_run0Rows.map Grid.ofRows
private theorem box18909_8_gram234_run0_eq : (box18909_8_gram232_right.bind (run row18909Orientation.signs 32 0x3120219661959165619464539253615265326391329092404296619464539253653263914231639032906194645392536052653253415041403163905491439190519031)) = box18909_8_gram234_run0 := by decide +kernel

private def box18909_8_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram234_run0.bind (run row18909Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box18909_8_gram234_run32 : Option (Grid 12) := box18909_8_gram234_run32Rows.map Grid.ofRows
private theorem box18909_8_gram234_run32_eq : (box18909_8_gram234_run0.bind (run row18909Orientation.signs 2 0x31202196)) = box18909_8_gram234_run32 := by decide +kernel

private theorem box18909_8_gram234_run : box18909_8_gram232_right.bind (run row18909Orientation.signs 34 0x3120219661959165619464539253615265326391329092404296619464539253653263914231639032906194645392536052653253415041403163905491439190519031) = box18909_8_gram234_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x3120219661959165619464539253615265326391329092404296619464539253653263914231639032906194645392536052653253415041403163905491439190519031 box18909_8_gram234_run0_eq (box18909_8_gram234_run32_eq)

def box18909_8_gram234 : Tree 12 := .close 34 0x3120219661959165619464539253615265326391329092404296619464539253653263914231639032906194645392536052653253415041403163905491439190519031
private theorem box18909_8_gram234_checked : box18909_8_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram232_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram234_run (by decide +kernel)

def box18909_8_gram232 : Tree 12 := .split 2 0x63959051 1 9 (96932622841031) box18909_8_gram233 box18909_8_gram234
private theorem box18909_8_gram232_checked : box18909_8_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram231_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram232_run box18909_8_gram232_left_eq box18909_8_gram232_right_eq box18909_8_gram233_checked box18909_8_gram234_checked

private def box18909_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram231_right.bind (run row18909Orientation.signs 2 0x63959253))).map Grid.toRows)
private def box18909_8_gram235_run0 : Option (Grid 12) := box18909_8_gram235_run0Rows.map Grid.ofRows
private theorem box18909_8_gram235_run0_eq : (box18909_8_gram231_right.bind (run row18909Orientation.signs 2 0x63959253)) = box18909_8_gram235_run0 := by decide +kernel

private theorem box18909_8_gram235_run : box18909_8_gram231_right.bind (run row18909Orientation.signs 2 0x63959253) = box18909_8_gram235_run0 :=
  box18909_8_gram235_run0_eq

private def box18909_8_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram235_run0 0 0 1 9 (96932622841031) false).map Grid.toRows)
private def box18909_8_gram235_left : Option (Grid 12) := box18909_8_gram235_leftRows.map Grid.ofRows
private theorem box18909_8_gram235_left_eq : splitChild? row18909Orientation.signs box18909_8_gram235_run0 0 0 1 9 (96932622841031) false = box18909_8_gram235_left := by decide +kernel

private def box18909_8_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram235_run0 0 0 1 9 (96932622841031) true).map Grid.toRows)
private def box18909_8_gram235_right : Option (Grid 12) := box18909_8_gram235_rightRows.map Grid.ofRows
private theorem box18909_8_gram235_right_eq : splitChild? row18909Orientation.signs box18909_8_gram235_run0 0 0 1 9 (96932622841031) true = box18909_8_gram235_right := by decide +kernel

private def box18909_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram235_left.bind (run row18909Orientation.signs 32 0x963263913291926192316321213032102196619492536152653264326391423121303210429661942193645392536532639021303210219392535491539143919031))).map Grid.toRows)
private def box18909_8_gram236_run0 : Option (Grid 12) := box18909_8_gram236_run0Rows.map Grid.ofRows
private theorem box18909_8_gram236_run0_eq : (box18909_8_gram235_left.bind (run row18909Orientation.signs 32 0x963263913291926192316321213032102196619492536152653264326391423121303210429661942193645392536532639021303210219392535491539143919031)) = box18909_8_gram236_run0 := by decide +kernel

private def box18909_8_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram236_run0.bind (run row18909Orientation.signs 1 0x9632))).map Grid.toRows)
private def box18909_8_gram236_run32 : Option (Grid 12) := box18909_8_gram236_run32Rows.map Grid.ofRows
private theorem box18909_8_gram236_run32_eq : (box18909_8_gram236_run0.bind (run row18909Orientation.signs 1 0x9632)) = box18909_8_gram236_run32 := by decide +kernel

private theorem box18909_8_gram236_run : box18909_8_gram235_left.bind (run row18909Orientation.signs 33 0x963263913291926192316321213032102196619492536152653264326391423121303210429661942193645392536532639021303210219392535491539143919031) = box18909_8_gram236_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x963263913291926192316321213032102196619492536152653264326391423121303210429661942193645392536532639021303210219392535491539143919031 box18909_8_gram236_run0_eq (box18909_8_gram236_run32_eq)

def box18909_8_gram236 : Tree 12 := .close 33 0x963263913291926192316321213032102196619492536152653264326391423121303210429661942193645392536532639021303210219392535491539143919031
private theorem box18909_8_gram236_checked : box18909_8_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram235_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram236_run (by decide +kernel)

private def box18909_8_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram235_right.bind (run row18909Orientation.signs 32 0x60525042659142316031403163215021213032104296219663956194615265326391926164513290213061946453925361526532639161946453653263903290549143919031))).map Grid.toRows)
private def box18909_8_gram237_run0 : Option (Grid 12) := box18909_8_gram237_run0Rows.map Grid.ofRows
private theorem box18909_8_gram237_run0_eq : (box18909_8_gram235_right.bind (run row18909Orientation.signs 32 0x60525042659142316031403163215021213032104296219663956194615265326391926164513290213061946453925361526532639161946453653263903290549143919031)) = box18909_8_gram237_run0 := by decide +kernel

private def box18909_8_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram237_run0.bind (run row18909Orientation.signs 3 0x605250426591))).map Grid.toRows)
private def box18909_8_gram237_run32 : Option (Grid 12) := box18909_8_gram237_run32Rows.map Grid.ofRows
private theorem box18909_8_gram237_run32_eq : (box18909_8_gram237_run0.bind (run row18909Orientation.signs 3 0x605250426591)) = box18909_8_gram237_run32 := by decide +kernel

private theorem box18909_8_gram237_run : box18909_8_gram235_right.bind (run row18909Orientation.signs 35 0x60525042659142316031403163215021213032104296219663956194615265326391926164513290213061946453925361526532639161946453653263903290549143919031) = box18909_8_gram237_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x60525042659142316031403163215021213032104296219663956194615265326391926164513290213061946453925361526532639161946453653263903290549143919031 box18909_8_gram237_run0_eq (box18909_8_gram237_run32_eq)

def box18909_8_gram237 : Tree 12 := .close 35 0x60525042659142316031403163215021213032104296219663956194615265326391926164513290213061946453925361526532639161946453653263903290549143919031
private theorem box18909_8_gram237_checked : box18909_8_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram235_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram237_run (by decide +kernel)

def box18909_8_gram235 : Tree 12 := .split 2 0x63959253 1 9 (96932622841031) box18909_8_gram236 box18909_8_gram237
private theorem box18909_8_gram235_checked : box18909_8_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram231_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram235_run box18909_8_gram235_left_eq box18909_8_gram235_right_eq box18909_8_gram236_checked box18909_8_gram237_checked

def box18909_8_gram231 : Tree 12 := .split 2 0x65936390 5 9 (113056292284186) box18909_8_gram232 box18909_8_gram235
private theorem box18909_8_gram231_checked : box18909_8_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram230_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram231_run box18909_8_gram231_left_eq box18909_8_gram231_right_eq box18909_8_gram232_checked box18909_8_gram235_checked

private def box18909_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram230_right.bind (run row18909Orientation.signs 31 0x2193925392312130321065932193925321303210219392532130321021939253213032102193925321303210219392539230213032102193925343919031))).map Grid.toRows)
private def box18909_8_gram238_run0 : Option (Grid 12) := box18909_8_gram238_run0Rows.map Grid.ofRows
private theorem box18909_8_gram238_run0_eq : (box18909_8_gram230_right.bind (run row18909Orientation.signs 31 0x2193925392312130321065932193925321303210219392532130321021939253213032102193925321303210219392539230213032102193925343919031)) = box18909_8_gram238_run0 := by decide +kernel

private theorem box18909_8_gram238_run : box18909_8_gram230_right.bind (run row18909Orientation.signs 31 0x2193925392312130321065932193925321303210219392532130321021939253213032102193925321303210219392539230213032102193925343919031) = box18909_8_gram238_run0 :=
  box18909_8_gram238_run0_eq

private def box18909_8_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram238_run0 0 0 5 9 (113056292284186) false).map Grid.toRows)
private def box18909_8_gram238_left : Option (Grid 12) := box18909_8_gram238_leftRows.map Grid.ofRows
private theorem box18909_8_gram238_left_eq : splitChild? row18909Orientation.signs box18909_8_gram238_run0 0 0 5 9 (113056292284186) false = box18909_8_gram238_left := by decide +kernel

private def box18909_8_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram238_run0 0 0 5 9 (113056292284186) true).map Grid.toRows)
private def box18909_8_gram238_right : Option (Grid 12) := box18909_8_gram238_rightRows.map Grid.ofRows
private theorem box18909_8_gram238_right_eq : splitChild? row18909Orientation.signs box18909_8_gram238_run0 0 0 5 9 (113056292284186) true = box18909_8_gram238_right := by decide +kernel

private def box18909_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram238_left.bind (run row18909Orientation.signs 32 0x42314321213032104296219464539253639265326391423121303210429661946493219392536392639021303210219392536052549153919051502121303210))).map Grid.toRows)
private def box18909_8_gram239_run0 : Option (Grid 12) := box18909_8_gram239_run0Rows.map Grid.ofRows
private theorem box18909_8_gram239_run0_eq : (box18909_8_gram238_left.bind (run row18909Orientation.signs 32 0x42314321213032104296219464539253639265326391423121303210429661946493219392536392639021303210219392536052549153919051502121303210)) = box18909_8_gram239_run0 := by decide +kernel

private theorem box18909_8_gram239_run : box18909_8_gram238_left.bind (run row18909Orientation.signs 32 0x42314321213032104296219464539253639265326391423121303210429661946493219392536392639021303210219392536052549153919051502121303210) = box18909_8_gram239_run0 :=
  box18909_8_gram239_run0_eq

def box18909_8_gram239 : Tree 12 := .close 32 0x42314321213032104296219464539253639265326391423121303210429661946493219392536392639021303210219392536052549153919051502121303210
private theorem box18909_8_gram239_checked : box18909_8_gram239.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram238_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram239_run (by decide +kernel)

private def box18909_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram238_right.bind (run row18909Orientation.signs 20 0x93414321213032104296649321939253639292314231639021303210219392536052539190515021))).map Grid.toRows)
private def box18909_8_gram240_run0 : Option (Grid 12) := box18909_8_gram240_run0Rows.map Grid.ofRows
private theorem box18909_8_gram240_run0_eq : (box18909_8_gram238_right.bind (run row18909Orientation.signs 20 0x93414321213032104296649321939253639292314231639021303210219392536052539190515021)) = box18909_8_gram240_run0 := by decide +kernel

private theorem box18909_8_gram240_run : box18909_8_gram238_right.bind (run row18909Orientation.signs 20 0x93414321213032104296649321939253639292314231639021303210219392536052539190515021) = box18909_8_gram240_run0 :=
  box18909_8_gram240_run0_eq

def box18909_8_gram240 : Tree 12 := .close 20 0x93414321213032104296649321939253639292314231639021303210219392536052539190515021
private theorem box18909_8_gram240_checked : box18909_8_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram238_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram240_run (by decide +kernel)

def box18909_8_gram238 : Tree 12 := .split 31 0x2193925392312130321065932193925321303210219392532130321021939253213032102193925321303210219392539230213032102193925343919031 5 9 (113056292284186) box18909_8_gram239 box18909_8_gram240
private theorem box18909_8_gram238_checked : box18909_8_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram230_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram238_run box18909_8_gram238_left_eq box18909_8_gram238_right_eq box18909_8_gram239_checked box18909_8_gram240_checked

def box18909_8_gram230 : Tree 12 := .split 3 0x439554919051 3 9 (-45341255885944) box18909_8_gram231 box18909_8_gram238
private theorem box18909_8_gram230_checked : box18909_8_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram229_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram230_run box18909_8_gram230_left_eq box18909_8_gram230_right_eq box18909_8_gram231_checked box18909_8_gram238_checked

private def box18909_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram229_right.bind (run row18909Orientation.signs 13 0x9174749191747491917474914351905191747491549143717194))).map Grid.toRows)
private def box18909_8_gram241_run0 : Option (Grid 12) := box18909_8_gram241_run0Rows.map Grid.ofRows
private theorem box18909_8_gram241_run0_eq : (box18909_8_gram229_right.bind (run row18909Orientation.signs 13 0x9174749191747491917474914351905191747491549143717194)) = box18909_8_gram241_run0 := by decide +kernel

private theorem box18909_8_gram241_run : box18909_8_gram229_right.bind (run row18909Orientation.signs 13 0x9174749191747491917474914351905191747491549143717194) = box18909_8_gram241_run0 :=
  box18909_8_gram241_run0_eq

private def box18909_8_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram241_run0 0 0 3 9 (-45341255885944) false).map Grid.toRows)
private def box18909_8_gram241_left : Option (Grid 12) := box18909_8_gram241_leftRows.map Grid.ofRows
private theorem box18909_8_gram241_left_eq : splitChild? row18909Orientation.signs box18909_8_gram241_run0 0 0 3 9 (-45341255885944) false = box18909_8_gram241_left := by decide +kernel

private def box18909_8_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram241_run0 0 0 3 9 (-45341255885944) true).map Grid.toRows)
private def box18909_8_gram241_right : Option (Grid 12) := box18909_8_gram241_rightRows.map Grid.ofRows
private theorem box18909_8_gram241_right_eq : splitChild? row18909Orientation.signs box18909_8_gram241_run0 0 0 3 9 (-45341255885944) true = box18909_8_gram241_right := by decide +kernel

private def box18909_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram241_left.bind (run row18909Orientation.signs 4 0x6593439190316390))).map Grid.toRows)
private def box18909_8_gram242_run0 : Option (Grid 12) := box18909_8_gram242_run0Rows.map Grid.ofRows
private theorem box18909_8_gram242_run0_eq : (box18909_8_gram241_left.bind (run row18909Orientation.signs 4 0x6593439190316390)) = box18909_8_gram242_run0 := by decide +kernel

private theorem box18909_8_gram242_run : box18909_8_gram241_left.bind (run row18909Orientation.signs 4 0x6593439190316390) = box18909_8_gram242_run0 :=
  box18909_8_gram242_run0_eq

private def box18909_8_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram242_run0 0 0 5 9 (113056292284186) false).map Grid.toRows)
private def box18909_8_gram242_left : Option (Grid 12) := box18909_8_gram242_leftRows.map Grid.ofRows
private theorem box18909_8_gram242_left_eq : splitChild? row18909Orientation.signs box18909_8_gram242_run0 0 0 5 9 (113056292284186) false = box18909_8_gram242_left := by decide +kernel

private def box18909_8_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram242_run0 0 0 5 9 (113056292284186) true).map Grid.toRows)
private def box18909_8_gram242_right : Option (Grid 12) := box18909_8_gram242_rightRows.map Grid.ofRows
private theorem box18909_8_gram242_right_eq : splitChild? row18909Orientation.signs box18909_8_gram242_run0 0 0 5 9 (113056292284186) true = box18909_8_gram242_right := by decide +kernel

private def box18909_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram242_left.bind (run row18909Orientation.signs 19 0x6195916561946453615265326391639061946453605265329051503163906395549153919051))).map Grid.toRows)
private def box18909_8_gram243_run0 : Option (Grid 12) := box18909_8_gram243_run0Rows.map Grid.ofRows
private theorem box18909_8_gram243_run0_eq : (box18909_8_gram242_left.bind (run row18909Orientation.signs 19 0x6195916561946453615265326391639061946453605265329051503163906395549153919051)) = box18909_8_gram243_run0 := by decide +kernel

private theorem box18909_8_gram243_run : box18909_8_gram242_left.bind (run row18909Orientation.signs 19 0x6195916561946453615265326391639061946453605265329051503163906395549153919051) = box18909_8_gram243_run0 :=
  box18909_8_gram243_run0_eq

def box18909_8_gram243 : Tree 12 := .close 19 0x6195916561946453615265326391639061946453605265329051503163906395549153919051
private theorem box18909_8_gram243_checked : box18909_8_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram242_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram243_run (by decide +kernel)

private def box18909_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram242_right.bind (run row18909Orientation.signs 32 0x219692639253536261526532632163902130321061942194609492536052649164719261502121303210429661942194609392536152653276a176916391647142313210429661946453925321536152653276a16391a1956194645361526532a971534163906395a19554919051))).map Grid.toRows)
private def box18909_8_gram244_run0 : Option (Grid 12) := box18909_8_gram244_run0Rows.map Grid.ofRows
private theorem box18909_8_gram244_run0_eq : (box18909_8_gram242_right.bind (run row18909Orientation.signs 32 0x219692639253536261526532632163902130321061942194609492536052649164719261502121303210429661942194609392536152653276a176916391647142313210429661946453925321536152653276a16391a1956194645361526532a971534163906395a19554919051)) = box18909_8_gram244_run0 := by decide +kernel

private def box18909_8_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram244_run0.bind (run row18909Orientation.signs 23 0x21969263925353626152653263216390213032106194219460949253605264916471926150212130321042966194))).map Grid.toRows)
private def box18909_8_gram244_run32 : Option (Grid 12) := box18909_8_gram244_run32Rows.map Grid.ofRows
private theorem box18909_8_gram244_run32_eq : (box18909_8_gram244_run0.bind (run row18909Orientation.signs 23 0x21969263925353626152653263216390213032106194219460949253605264916471926150212130321042966194)) = box18909_8_gram244_run32 := by decide +kernel

private theorem box18909_8_gram244_run : box18909_8_gram242_right.bind (run row18909Orientation.signs 55 0x219692639253536261526532632163902130321061942194609492536052649164719261502121303210429661942194609392536152653276a176916391647142313210429661946453925321536152653276a16391a1956194645361526532a971534163906395a19554919051) = box18909_8_gram244_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x219692639253536261526532632163902130321061942194609492536052649164719261502121303210429661942194609392536152653276a176916391647142313210429661946453925321536152653276a16391a1956194645361526532a971534163906395a19554919051 box18909_8_gram244_run0_eq (box18909_8_gram244_run32_eq)

def box18909_8_gram244 : Tree 12 := .close 55 0x219692639253536261526532632163902130321061942194609492536052649164719261502121303210429661942194609392536152653276a176916391647142313210429661946453925321536152653276a16391a1956194645361526532a971534163906395a19554919051
private theorem box18909_8_gram244_checked : box18909_8_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram242_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram244_run (by decide +kernel)

def box18909_8_gram242 : Tree 12 := .split 4 0x6593439190316390 5 9 (113056292284186) box18909_8_gram243 box18909_8_gram244
private theorem box18909_8_gram242_checked : box18909_8_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram241_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram242_run box18909_8_gram242_left_eq box18909_8_gram242_right_eq box18909_8_gram243_checked box18909_8_gram244_checked

private def box18909_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram241_right.bind (run row18909Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box18909_8_gram245_run0 : Option (Grid 12) := box18909_8_gram245_run0Rows.map Grid.ofRows
private theorem box18909_8_gram245_run0_eq : (box18909_8_gram241_right.bind (run row18909Orientation.signs 3 0x403143919031)) = box18909_8_gram245_run0 := by decide +kernel

private theorem box18909_8_gram245_run : box18909_8_gram241_right.bind (run row18909Orientation.signs 3 0x403143919031) = box18909_8_gram245_run0 :=
  box18909_8_gram245_run0_eq

private def box18909_8_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram245_run0 0 0 5 9 (113056292284186) false).map Grid.toRows)
private def box18909_8_gram245_left : Option (Grid 12) := box18909_8_gram245_leftRows.map Grid.ofRows
private theorem box18909_8_gram245_left_eq : splitChild? row18909Orientation.signs box18909_8_gram245_run0 0 0 5 9 (113056292284186) false = box18909_8_gram245_left := by decide +kernel

private def box18909_8_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram245_run0 0 0 5 9 (113056292284186) true).map Grid.toRows)
private def box18909_8_gram245_right : Option (Grid 12) := box18909_8_gram245_rightRows.map Grid.ofRows
private theorem box18909_8_gram245_right_eq : splitChild? row18909Orientation.signs box18909_8_gram245_run0 0 0 5 9 (113056292284186) true = box18909_8_gram245_right := by decide +kernel

private def box18909_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram245_left.bind (run row18909Orientation.signs 32 0x4296645392536392653263714231329092402130429661946453639263914231639032906194659364936193925360926390329092536092905150413290925354919051))).map Grid.toRows)
private def box18909_8_gram246_run0 : Option (Grid 12) := box18909_8_gram246_run0Rows.map Grid.ofRows
private theorem box18909_8_gram246_run0_eq : (box18909_8_gram245_left.bind (run row18909Orientation.signs 32 0x4296645392536392653263714231329092402130429661946453639263914231639032906194659364936193925360926390329092536092905150413290925354919051)) = box18909_8_gram246_run0 := by decide +kernel

private def box18909_8_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram246_run0.bind (run row18909Orientation.signs 2 0x42966453))).map Grid.toRows)
private def box18909_8_gram246_run32 : Option (Grid 12) := box18909_8_gram246_run32Rows.map Grid.ofRows
private theorem box18909_8_gram246_run32_eq : (box18909_8_gram246_run0.bind (run row18909Orientation.signs 2 0x42966453)) = box18909_8_gram246_run32 := by decide +kernel

private theorem box18909_8_gram246_run : box18909_8_gram245_left.bind (run row18909Orientation.signs 34 0x4296645392536392653263714231329092402130429661946453639263914231639032906194659364936193925360926390329092536092905150413290925354919051) = box18909_8_gram246_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x4296645392536392653263714231329092402130429661946453639263914231639032906194659364936193925360926390329092536092905150413290925354919051 box18909_8_gram246_run0_eq (box18909_8_gram246_run32_eq)

def box18909_8_gram246 : Tree 12 := .close 34 0x4296645392536392653263714231329092402130429661946453639263914231639032906194659364936193925360926390329092536092905150413290925354919051
private theorem box18909_8_gram246_checked : box18909_8_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram245_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram246_run (by decide +kernel)

private def box18909_8_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram245_right.bind (run row18909Orientation.signs 18 0x329092532153605290515021213032909253215390515021213032906395925354919051))).map Grid.toRows)
private def box18909_8_gram247_run0 : Option (Grid 12) := box18909_8_gram247_run0Rows.map Grid.ofRows
private theorem box18909_8_gram247_run0_eq : (box18909_8_gram245_right.bind (run row18909Orientation.signs 18 0x329092532153605290515021213032909253215390515021213032906395925354919051)) = box18909_8_gram247_run0 := by decide +kernel

private theorem box18909_8_gram247_run : box18909_8_gram245_right.bind (run row18909Orientation.signs 18 0x329092532153605290515021213032909253215390515021213032906395925354919051) = box18909_8_gram247_run0 :=
  box18909_8_gram247_run0_eq

private def box18909_8_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram247_run0 0 0 3 9 (-33786145142018) false).map Grid.toRows)
private def box18909_8_gram247_left : Option (Grid 12) := box18909_8_gram247_leftRows.map Grid.ofRows
private theorem box18909_8_gram247_left_eq : splitChild? row18909Orientation.signs box18909_8_gram247_run0 0 0 3 9 (-33786145142018) false = box18909_8_gram247_left := by decide +kernel

private def box18909_8_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram247_run0 0 0 3 9 (-33786145142018) true).map Grid.toRows)
private def box18909_8_gram247_right : Option (Grid 12) := box18909_8_gram247_rightRows.map Grid.ofRows
private theorem box18909_8_gram247_right_eq : splitChild? row18909Orientation.signs box18909_8_gram247_run0 0 0 3 9 (-33786145142018) true = box18909_8_gram247_right := by decide +kernel

private def box18909_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram247_left.bind (run row18909Orientation.signs 20 0x92412130321042962194645365326391429661946453925365326390329063956593439142319031))).map Grid.toRows)
private def box18909_8_gram248_run0 : Option (Grid 12) := box18909_8_gram248_run0Rows.map Grid.ofRows
private theorem box18909_8_gram248_run0_eq : (box18909_8_gram247_left.bind (run row18909Orientation.signs 20 0x92412130321042962194645365326391429661946453925365326390329063956593439142319031)) = box18909_8_gram248_run0 := by decide +kernel

private theorem box18909_8_gram248_run : box18909_8_gram247_left.bind (run row18909Orientation.signs 20 0x92412130321042962194645365326391429661946453925365326390329063956593439142319031) = box18909_8_gram248_run0 :=
  box18909_8_gram248_run0_eq

def box18909_8_gram248 : Tree 12 := .close 20 0x92412130321042962194645365326391429661946453925365326390329063956593439142319031
private theorem box18909_8_gram248_checked : box18909_8_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram247_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram248_run (by decide +kernel)

private def box18909_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram247_right.bind (run row18909Orientation.signs 32 0x4321213032104296219464539253653263914231639032902130429661946453925360529051502163903290213032106593219392536052439190315021639032902130))).map Grid.toRows)
private def box18909_8_gram249_run0 : Option (Grid 12) := box18909_8_gram249_run0Rows.map Grid.ofRows
private theorem box18909_8_gram249_run0_eq : (box18909_8_gram247_right.bind (run row18909Orientation.signs 32 0x4321213032104296219464539253653263914231639032902130429661946453925360529051502163903290213032106593219392536052439190315021639032902130)) = box18909_8_gram249_run0 := by decide +kernel

private def box18909_8_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram249_run0.bind (run row18909Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box18909_8_gram249_run32 : Option (Grid 12) := box18909_8_gram249_run32Rows.map Grid.ofRows
private theorem box18909_8_gram249_run32_eq : (box18909_8_gram249_run0.bind (run row18909Orientation.signs 2 0x43212130)) = box18909_8_gram249_run32 := by decide +kernel

private theorem box18909_8_gram249_run : box18909_8_gram247_right.bind (run row18909Orientation.signs 34 0x4321213032104296219464539253653263914231639032902130429661946453925360529051502163903290213032106593219392536052439190315021639032902130) = box18909_8_gram249_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x4321213032104296219464539253653263914231639032902130429661946453925360529051502163903290213032106593219392536052439190315021639032902130 box18909_8_gram249_run0_eq (box18909_8_gram249_run32_eq)

def box18909_8_gram249 : Tree 12 := .close 34 0x4321213032104296219464539253653263914231639032902130429661946453925360529051502163903290213032106593219392536052439190315021639032902130
private theorem box18909_8_gram249_checked : box18909_8_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram247_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram249_run (by decide +kernel)

def box18909_8_gram247 : Tree 12 := .split 18 0x329092532153605290515021213032909253215390515021213032906395925354919051 3 9 (-33786145142018) box18909_8_gram248 box18909_8_gram249
private theorem box18909_8_gram247_checked : box18909_8_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram245_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram247_run box18909_8_gram247_left_eq box18909_8_gram247_right_eq box18909_8_gram248_checked box18909_8_gram249_checked

def box18909_8_gram245 : Tree 12 := .split 3 0x403143919031 5 9 (113056292284186) box18909_8_gram246 box18909_8_gram247
private theorem box18909_8_gram245_checked : box18909_8_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram241_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram245_run box18909_8_gram245_left_eq box18909_8_gram245_right_eq box18909_8_gram246_checked box18909_8_gram247_checked

def box18909_8_gram241 : Tree 12 := .split 13 0x9174749191747491917474914351905191747491549143717194 3 9 (-45341255885944) box18909_8_gram242 box18909_8_gram245
private theorem box18909_8_gram241_checked : box18909_8_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram229_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram241_run box18909_8_gram241_left_eq box18909_8_gram241_right_eq box18909_8_gram242_checked box18909_8_gram245_checked

def box18909_8_gram229 : Tree 12 := .split 0 0x0 1 9 (110982155991281) box18909_8_gram230 box18909_8_gram241
private theorem box18909_8_gram229_checked : box18909_8_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram215_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram229_run box18909_8_gram229_left_eq box18909_8_gram229_right_eq box18909_8_gram230_checked box18909_8_gram241_checked

def box18909_8_gram215 : Tree 12 := .split 0 0x0 5 9 (95748910484305) box18909_8_gram216 box18909_8_gram229
theorem box18909_8_gram215_checked : box18909_8_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram195_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram215_run box18909_8_gram215_left_eq box18909_8_gram215_right_eq box18909_8_gram216_checked box18909_8_gram229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
