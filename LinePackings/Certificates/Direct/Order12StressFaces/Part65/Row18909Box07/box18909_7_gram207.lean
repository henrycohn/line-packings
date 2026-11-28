module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_7_gram207_run : box18909_7_gram189_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram189_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram189_right

private def box18909_7_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram189_right 0 0 5 9 (94538186366529) false).map Grid.toRows)
private def box18909_7_gram207_left : Option (Grid 12) := box18909_7_gram207_leftRows.map Grid.ofRows
private theorem box18909_7_gram207_left_eq : splitChild? row18909Orientation.signs box18909_7_gram189_right 0 0 5 9 (94538186366529) false = box18909_7_gram207_left := by decide +kernel

private def box18909_7_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram189_right 0 0 5 9 (94538186366529) true).map Grid.toRows)
private def box18909_7_gram207_right : Option (Grid 12) := box18909_7_gram207_rightRows.map Grid.ofRows
private theorem box18909_7_gram207_right_eq : splitChild? row18909Orientation.signs box18909_7_gram189_right 0 0 5 9 (94538186366529) true = box18909_7_gram207_right := by decide +kernel

private def box18909_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram207_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_7_gram208_run0 : Option (Grid 12) := box18909_7_gram208_run0Rows.map Grid.ofRows
private theorem box18909_7_gram208_run0_eq : (box18909_7_gram207_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_7_gram208_run0 := by decide +kernel

private theorem box18909_7_gram208_run : box18909_7_gram207_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_7_gram208_run0 :=
  box18909_7_gram208_run0_eq

private def box18909_7_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram208_run0 0 0 1 9 (110466613497210) false).map Grid.toRows)
private def box18909_7_gram208_left : Option (Grid 12) := box18909_7_gram208_leftRows.map Grid.ofRows
private theorem box18909_7_gram208_left_eq : splitChild? row18909Orientation.signs box18909_7_gram208_run0 0 0 1 9 (110466613497210) false = box18909_7_gram208_left := by decide +kernel

private def box18909_7_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram208_run0 0 0 1 9 (110466613497210) true).map Grid.toRows)
private def box18909_7_gram208_right : Option (Grid 12) := box18909_7_gram208_rightRows.map Grid.ofRows
private theorem box18909_7_gram208_right_eq : splitChild? row18909Orientation.signs box18909_7_gram208_run0 0 0 1 9 (110466613497210) true = box18909_7_gram208_right := by decide +kernel

private def box18909_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram208_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_7_gram209_run0 : Option (Grid 12) := box18909_7_gram209_run0Rows.map Grid.ofRows
private theorem box18909_7_gram209_run0_eq : (box18909_7_gram208_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_7_gram209_run0 := by decide +kernel

private theorem box18909_7_gram209_run : box18909_7_gram208_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_7_gram209_run0 :=
  box18909_7_gram209_run0_eq

private def box18909_7_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram209_run0 0 0 3 9 (-44346197587930) false).map Grid.toRows)
private def box18909_7_gram209_left : Option (Grid 12) := box18909_7_gram209_leftRows.map Grid.ofRows
private theorem box18909_7_gram209_left_eq : splitChild? row18909Orientation.signs box18909_7_gram209_run0 0 0 3 9 (-44346197587930) false = box18909_7_gram209_left := by decide +kernel

private def box18909_7_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram209_run0 0 0 3 9 (-44346197587930) true).map Grid.toRows)
private def box18909_7_gram209_right : Option (Grid 12) := box18909_7_gram209_rightRows.map Grid.ofRows
private theorem box18909_7_gram209_right_eq : splitChild? row18909Orientation.signs box18909_7_gram209_run0 0 0 3 9 (-44346197587930) true = box18909_7_gram209_right := by decide +kernel

private theorem box18909_7_gram210_run : box18909_7_gram209_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram209_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram209_left

private def box18909_7_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram209_left 0 0 5 9 (76890303601881) false).map Grid.toRows)
private def box18909_7_gram210_left : Option (Grid 12) := box18909_7_gram210_leftRows.map Grid.ofRows
private theorem box18909_7_gram210_left_eq : splitChild? row18909Orientation.signs box18909_7_gram209_left 0 0 5 9 (76890303601881) false = box18909_7_gram210_left := by decide +kernel

private def box18909_7_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram209_left 0 0 5 9 (76890303601881) true).map Grid.toRows)
private def box18909_7_gram210_right : Option (Grid 12) := box18909_7_gram210_rightRows.map Grid.ofRows
private theorem box18909_7_gram210_right_eq : splitChild? row18909Orientation.signs box18909_7_gram209_left 0 0 5 9 (76890303601881) true = box18909_7_gram210_right := by decide +kernel

private def box18909_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram210_left.bind (run row18909Orientation.signs 18 0x916565946194645361526532659163916194649361936392639060924395925354915391))).map Grid.toRows)
private def box18909_7_gram211_run0 : Option (Grid 12) := box18909_7_gram211_run0Rows.map Grid.ofRows
private theorem box18909_7_gram211_run0_eq : (box18909_7_gram210_left.bind (run row18909Orientation.signs 18 0x916565946194645361526532659163916194649361936392639060924395925354915391)) = box18909_7_gram211_run0 := by decide +kernel

private theorem box18909_7_gram211_run : box18909_7_gram210_left.bind (run row18909Orientation.signs 18 0x916565946194645361526532659163916194649361936392639060924395925354915391) = box18909_7_gram211_run0 :=
  box18909_7_gram211_run0_eq

def box18909_7_gram211 : Tree 12 := .close 18 0x916565946194645361526532659163916194649361936392639060924395925354915391
private theorem box18909_7_gram211_checked : box18909_7_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram210_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram211_run (by decide +kernel)

private def box18909_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram210_right.bind (run row18909Orientation.signs 4 0x6390609292539051))).map Grid.toRows)
private def box18909_7_gram212_run0 : Option (Grid 12) := box18909_7_gram212_run0Rows.map Grid.ofRows
private theorem box18909_7_gram212_run0_eq : (box18909_7_gram210_right.bind (run row18909Orientation.signs 4 0x6390609292539051)) = box18909_7_gram212_run0 := by decide +kernel

private theorem box18909_7_gram212_run : box18909_7_gram210_right.bind (run row18909Orientation.signs 4 0x6390609292539051) = box18909_7_gram212_run0 :=
  box18909_7_gram212_run0_eq

private def box18909_7_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram212_run0 0 0 1 9 (96396131072202) false).map Grid.toRows)
private def box18909_7_gram212_left : Option (Grid 12) := box18909_7_gram212_leftRows.map Grid.ofRows
private theorem box18909_7_gram212_left_eq : splitChild? row18909Orientation.signs box18909_7_gram212_run0 0 0 1 9 (96396131072202) false = box18909_7_gram212_left := by decide +kernel

private def box18909_7_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram212_run0 0 0 1 9 (96396131072202) true).map Grid.toRows)
private def box18909_7_gram212_right : Option (Grid 12) := box18909_7_gram212_rightRows.map Grid.ofRows
private theorem box18909_7_gram212_right_eq : splitChild? row18909Orientation.signs box18909_7_gram212_run0 0 0 1 9 (96396131072202) true = box18909_7_gram212_right := by decide +kernel

private def box18909_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram212_left.bind (run row18909Orientation.signs 32 0x21966195916565946194926364539253615265326391213032102196619464539253615265326391639032902130321061946593649392532153609254915391439190519031))).map Grid.toRows)
private def box18909_7_gram213_run0 : Option (Grid 12) := box18909_7_gram213_run0Rows.map Grid.ofRows
private theorem box18909_7_gram213_run0_eq : (box18909_7_gram212_left.bind (run row18909Orientation.signs 32 0x21966195916565946194926364539253615265326391213032102196619464539253615265326391639032902130321061946593649392532153609254915391439190519031)) = box18909_7_gram213_run0 := by decide +kernel

private def box18909_7_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram213_run0.bind (run row18909Orientation.signs 3 0x219661959165))).map Grid.toRows)
private def box18909_7_gram213_run32 : Option (Grid 12) := box18909_7_gram213_run32Rows.map Grid.ofRows
private theorem box18909_7_gram213_run32_eq : (box18909_7_gram213_run0.bind (run row18909Orientation.signs 3 0x219661959165)) = box18909_7_gram213_run32 := by decide +kernel

private theorem box18909_7_gram213_run : box18909_7_gram212_left.bind (run row18909Orientation.signs 35 0x21966195916565946194926364539253615265326391213032102196619464539253615265326391639032902130321061946593649392532153609254915391439190519031) = box18909_7_gram213_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x21966195916565946194926364539253615265326391213032102196619464539253615265326391639032902130321061946593649392532153609254915391439190519031 box18909_7_gram213_run0_eq (box18909_7_gram213_run32_eq)

def box18909_7_gram213 : Tree 12 := .close 35 0x21966195916565946194926364539253615265326391213032102196619464539253615265326391639032902130321061946593649392532153609254915391439190519031
private theorem box18909_7_gram213_checked : box18909_7_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram212_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram213_run (by decide +kernel)

private def box18909_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram212_right.bind (run row18909Orientation.signs 18 0x924142319240213032104296219661946493619363924231403163909253539143919051))).map Grid.toRows)
private def box18909_7_gram214_run0 : Option (Grid 12) := box18909_7_gram214_run0Rows.map Grid.ofRows
private theorem box18909_7_gram214_run0_eq : (box18909_7_gram212_right.bind (run row18909Orientation.signs 18 0x924142319240213032104296219661946493619363924231403163909253539143919051)) = box18909_7_gram214_run0 := by decide +kernel

private theorem box18909_7_gram214_run : box18909_7_gram212_right.bind (run row18909Orientation.signs 18 0x924142319240213032104296219661946493619363924231403163909253539143919051) = box18909_7_gram214_run0 :=
  box18909_7_gram214_run0_eq

def box18909_7_gram214 : Tree 12 := .close 18 0x924142319240213032104296219661946493619363924231403163909253539143919051
private theorem box18909_7_gram214_checked : box18909_7_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram212_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram214_run (by decide +kernel)

def box18909_7_gram212 : Tree 12 := .split 4 0x6390609292539051 1 9 (96396131072202) box18909_7_gram213 box18909_7_gram214
private theorem box18909_7_gram212_checked : box18909_7_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram210_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram212_run box18909_7_gram212_left_eq box18909_7_gram212_right_eq box18909_7_gram213_checked box18909_7_gram214_checked

def box18909_7_gram210 : Tree 12 := .split 0 0x0 5 9 (76890303601881) box18909_7_gram211 box18909_7_gram212
private theorem box18909_7_gram210_checked : box18909_7_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram209_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram210_run box18909_7_gram210_left_eq box18909_7_gram210_right_eq box18909_7_gram211_checked box18909_7_gram212_checked

private def box18909_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram209_right.bind (run row18909Orientation.signs 4 0x6092925343919031))).map Grid.toRows)
private def box18909_7_gram215_run0 : Option (Grid 12) := box18909_7_gram215_run0Rows.map Grid.ofRows
private theorem box18909_7_gram215_run0_eq : (box18909_7_gram209_right.bind (run row18909Orientation.signs 4 0x6092925343919031)) = box18909_7_gram215_run0 := by decide +kernel

private theorem box18909_7_gram215_run : box18909_7_gram209_right.bind (run row18909Orientation.signs 4 0x6092925343919031) = box18909_7_gram215_run0 :=
  box18909_7_gram215_run0_eq

private def box18909_7_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram215_run0 0 0 5 9 (76890303601881) false).map Grid.toRows)
private def box18909_7_gram215_left : Option (Grid 12) := box18909_7_gram215_leftRows.map Grid.ofRows
private theorem box18909_7_gram215_left_eq : splitChild? row18909Orientation.signs box18909_7_gram215_run0 0 0 5 9 (76890303601881) false = box18909_7_gram215_left := by decide +kernel

private def box18909_7_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram215_run0 0 0 5 9 (76890303601881) true).map Grid.toRows)
private def box18909_7_gram215_right : Option (Grid 12) := box18909_7_gram215_rightRows.map Grid.ofRows
private theorem box18909_7_gram215_right_eq : splitChild? row18909Orientation.signs box18909_7_gram215_run0 0 0 5 9 (76890303601881) true = box18909_7_gram215_right := by decide +kernel

private def box18909_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram215_left.bind (run row18909Orientation.signs 16 0x9165619464536152653265916391321021966194649361936392639092535491))).map Grid.toRows)
private def box18909_7_gram216_run0 : Option (Grid 12) := box18909_7_gram216_run0Rows.map Grid.ofRows
private theorem box18909_7_gram216_run0_eq : (box18909_7_gram215_left.bind (run row18909Orientation.signs 16 0x9165619464536152653265916391321021966194649361936392639092535491)) = box18909_7_gram216_run0 := by decide +kernel

private theorem box18909_7_gram216_run : box18909_7_gram215_left.bind (run row18909Orientation.signs 16 0x9165619464536152653265916391321021966194649361936392639092535491) = box18909_7_gram216_run0 :=
  box18909_7_gram216_run0_eq

def box18909_7_gram216 : Tree 12 := .close 16 0x9165619464536152653265916391321021966194649361936392639092535491
private theorem box18909_7_gram216_checked : box18909_7_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram215_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram216_run (by decide +kernel)

private def box18909_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram215_right.bind (run row18909Orientation.signs 18 0x432121303210429621949253423121303210429621966194649361936392639092539051))).map Grid.toRows)
private def box18909_7_gram217_run0 : Option (Grid 12) := box18909_7_gram217_run0Rows.map Grid.ofRows
private theorem box18909_7_gram217_run0_eq : (box18909_7_gram215_right.bind (run row18909Orientation.signs 18 0x432121303210429621949253423121303210429621966194649361936392639092539051)) = box18909_7_gram217_run0 := by decide +kernel

private theorem box18909_7_gram217_run : box18909_7_gram215_right.bind (run row18909Orientation.signs 18 0x432121303210429621949253423121303210429621966194649361936392639092539051) = box18909_7_gram217_run0 :=
  box18909_7_gram217_run0_eq

def box18909_7_gram217 : Tree 12 := .close 18 0x432121303210429621949253423121303210429621966194649361936392639092539051
private theorem box18909_7_gram217_checked : box18909_7_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram215_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram217_run (by decide +kernel)

def box18909_7_gram215 : Tree 12 := .split 4 0x6092925343919031 5 9 (76890303601881) box18909_7_gram216 box18909_7_gram217
private theorem box18909_7_gram215_checked : box18909_7_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram209_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram215_run box18909_7_gram215_left_eq box18909_7_gram215_right_eq box18909_7_gram216_checked box18909_7_gram217_checked

def box18909_7_gram209 : Tree 12 := .split 1 0x9051 3 9 (-44346197587930) box18909_7_gram210 box18909_7_gram215
private theorem box18909_7_gram209_checked : box18909_7_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram208_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram209_run box18909_7_gram209_left_eq box18909_7_gram209_right_eq box18909_7_gram210_checked box18909_7_gram215_checked

private def box18909_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram208_right.bind (run row18909Orientation.signs 21 0x215360526593905150414031639054915391435190516194917474915491917474919174749143717194))).map Grid.toRows)
private def box18909_7_gram218_run0 : Option (Grid 12) := box18909_7_gram218_run0Rows.map Grid.ofRows
private theorem box18909_7_gram218_run0_eq : (box18909_7_gram208_right.bind (run row18909Orientation.signs 21 0x215360526593905150414031639054915391435190516194917474915491917474919174749143717194)) = box18909_7_gram218_run0 := by decide +kernel

private theorem box18909_7_gram218_run : box18909_7_gram208_right.bind (run row18909Orientation.signs 21 0x215360526593905150414031639054915391435190516194917474915491917474919174749143717194) = box18909_7_gram218_run0 :=
  box18909_7_gram218_run0_eq

private def box18909_7_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram218_run0 0 0 3 9 (-44346197587930) false).map Grid.toRows)
private def box18909_7_gram218_left : Option (Grid 12) := box18909_7_gram218_leftRows.map Grid.ofRows
private theorem box18909_7_gram218_left_eq : splitChild? row18909Orientation.signs box18909_7_gram218_run0 0 0 3 9 (-44346197587930) false = box18909_7_gram218_left := by decide +kernel

private def box18909_7_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram218_run0 0 0 3 9 (-44346197587930) true).map Grid.toRows)
private def box18909_7_gram218_right : Option (Grid 12) := box18909_7_gram218_rightRows.map Grid.ofRows
private theorem box18909_7_gram218_right_eq : splitChild? row18909Orientation.signs box18909_7_gram218_run0 0 0 3 9 (-44346197587930) true = box18909_7_gram218_right := by decide +kernel

private def box18909_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram218_left.bind (run row18909Orientation.signs 32 0x3210329621966194635461936453639265326391543163903210619464539253215360925391935143516390213032106593925321535491639153914391905195319031639021303210))).map Grid.toRows)
private def box18909_7_gram219_run0 : Option (Grid 12) := box18909_7_gram219_run0Rows.map Grid.ofRows
private theorem box18909_7_gram219_run0_eq : (box18909_7_gram218_left.bind (run row18909Orientation.signs 32 0x3210329621966194635461936453639265326391543163903210619464539253215360925391935143516390213032106593925321535491639153914391905195319031639021303210)) = box18909_7_gram219_run0 := by decide +kernel

private def box18909_7_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram219_run0.bind (run row18909Orientation.signs 5 0x32103296219661946354))).map Grid.toRows)
private def box18909_7_gram219_run32 : Option (Grid 12) := box18909_7_gram219_run32Rows.map Grid.ofRows
private theorem box18909_7_gram219_run32_eq : (box18909_7_gram219_run0.bind (run row18909Orientation.signs 5 0x32103296219661946354)) = box18909_7_gram219_run32 := by decide +kernel

private theorem box18909_7_gram219_run : box18909_7_gram218_left.bind (run row18909Orientation.signs 37 0x3210329621966194635461936453639265326391543163903210619464539253215360925391935143516390213032106593925321535491639153914391905195319031639021303210) = box18909_7_gram219_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x3210329621966194635461936453639265326391543163903210619464539253215360925391935143516390213032106593925321535491639153914391905195319031639021303210 box18909_7_gram219_run0_eq (box18909_7_gram219_run32_eq)

def box18909_7_gram219 : Tree 12 := .close 37 0x3210329621966194635461936453639265326391543163903210619464539253215360925391935143516390213032106593925321535491639153914391905195319031639021303210
private theorem box18909_7_gram219_checked : box18909_7_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram218_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram219_run (by decide +kernel)

private def box18909_7_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram218_right.bind (run row18909Orientation.signs 14 0x42969263645365326391619464936392423163906092925353914391))).map Grid.toRows)
private def box18909_7_gram220_run0 : Option (Grid 12) := box18909_7_gram220_run0Rows.map Grid.ofRows
private theorem box18909_7_gram220_run0_eq : (box18909_7_gram218_right.bind (run row18909Orientation.signs 14 0x42969263645365326391619464936392423163906092925353914391)) = box18909_7_gram220_run0 := by decide +kernel

private theorem box18909_7_gram220_run : box18909_7_gram218_right.bind (run row18909Orientation.signs 14 0x42969263645365326391619464936392423163906092925353914391) = box18909_7_gram220_run0 :=
  box18909_7_gram220_run0_eq

def box18909_7_gram220 : Tree 12 := .close 14 0x42969263645365326391619464936392423163906092925353914391
private theorem box18909_7_gram220_checked : box18909_7_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram218_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram220_run (by decide +kernel)

def box18909_7_gram218 : Tree 12 := .split 21 0x215360526593905150414031639054915391435190516194917474915491917474919174749143717194 3 9 (-44346197587930) box18909_7_gram219 box18909_7_gram220
private theorem box18909_7_gram218_checked : box18909_7_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram208_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram218_run box18909_7_gram218_left_eq box18909_7_gram218_right_eq box18909_7_gram219_checked box18909_7_gram220_checked

def box18909_7_gram208 : Tree 12 := .split 2 0x43955491 1 9 (110466613497210) box18909_7_gram209 box18909_7_gram218
private theorem box18909_7_gram208_checked : box18909_7_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram207_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram208_run box18909_7_gram208_left_eq box18909_7_gram208_right_eq box18909_7_gram209_checked box18909_7_gram218_checked

private theorem box18909_7_gram221_run : box18909_7_gram207_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram207_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram207_right

private def box18909_7_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram207_right 0 0 1 9 (110805025951411) false).map Grid.toRows)
private def box18909_7_gram221_left : Option (Grid 12) := box18909_7_gram221_leftRows.map Grid.ofRows
private theorem box18909_7_gram221_left_eq : splitChild? row18909Orientation.signs box18909_7_gram207_right 0 0 1 9 (110805025951411) false = box18909_7_gram221_left := by decide +kernel

private def box18909_7_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram207_right 0 0 1 9 (110805025951411) true).map Grid.toRows)
private def box18909_7_gram221_right : Option (Grid 12) := box18909_7_gram221_rightRows.map Grid.ofRows
private theorem box18909_7_gram221_right_eq : splitChild? row18909Orientation.signs box18909_7_gram207_right 0 0 1 9 (110805025951411) true = box18909_7_gram221_right := by decide +kernel

private def box18909_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram221_left.bind (run row18909Orientation.signs 3 0x439554919051))).map Grid.toRows)
private def box18909_7_gram222_run0 : Option (Grid 12) := box18909_7_gram222_run0Rows.map Grid.ofRows
private theorem box18909_7_gram222_run0_eq : (box18909_7_gram221_left.bind (run row18909Orientation.signs 3 0x439554919051)) = box18909_7_gram222_run0 := by decide +kernel

private theorem box18909_7_gram222_run : box18909_7_gram221_left.bind (run row18909Orientation.signs 3 0x439554919051) = box18909_7_gram222_run0 :=
  box18909_7_gram222_run0_eq

private def box18909_7_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram222_run0 0 0 3 9 (-44346197587930) false).map Grid.toRows)
private def box18909_7_gram222_left : Option (Grid 12) := box18909_7_gram222_leftRows.map Grid.ofRows
private theorem box18909_7_gram222_left_eq : splitChild? row18909Orientation.signs box18909_7_gram222_run0 0 0 3 9 (-44346197587930) false = box18909_7_gram222_left := by decide +kernel

private def box18909_7_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram222_run0 0 0 3 9 (-44346197587930) true).map Grid.toRows)
private def box18909_7_gram222_right : Option (Grid 12) := box18909_7_gram222_rightRows.map Grid.ofRows
private theorem box18909_7_gram222_right_eq : splitChild? row18909Orientation.signs box18909_7_gram222_run0 0 0 3 9 (-44346197587930) true = box18909_7_gram222_right := by decide +kernel

private def box18909_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram222_left.bind (run row18909Orientation.signs 3 0x659390316390))).map Grid.toRows)
private def box18909_7_gram223_run0 : Option (Grid 12) := box18909_7_gram223_run0Rows.map Grid.ofRows
private theorem box18909_7_gram223_run0_eq : (box18909_7_gram222_left.bind (run row18909Orientation.signs 3 0x659390316390)) = box18909_7_gram223_run0 := by decide +kernel

private theorem box18909_7_gram223_run : box18909_7_gram222_left.bind (run row18909Orientation.signs 3 0x659390316390) = box18909_7_gram223_run0 :=
  box18909_7_gram223_run0_eq

private def box18909_7_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram223_run0 0 0 5 9 (112186069131177) false).map Grid.toRows)
private def box18909_7_gram223_left : Option (Grid 12) := box18909_7_gram223_leftRows.map Grid.ofRows
private theorem box18909_7_gram223_left_eq : splitChild? row18909Orientation.signs box18909_7_gram223_run0 0 0 5 9 (112186069131177) false = box18909_7_gram223_left := by decide +kernel

private def box18909_7_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram223_run0 0 0 5 9 (112186069131177) true).map Grid.toRows)
private def box18909_7_gram223_right : Option (Grid 12) := box18909_7_gram223_rightRows.map Grid.ofRows
private theorem box18909_7_gram223_right_eq : splitChild? row18909Orientation.signs box18909_7_gram223_run0 0 0 5 9 (112186069131177) true = box18909_7_gram223_right := by decide +kernel

private def box18909_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram223_left.bind (run row18909Orientation.signs 2 0x63959051))).map Grid.toRows)
private def box18909_7_gram224_run0 : Option (Grid 12) := box18909_7_gram224_run0Rows.map Grid.ofRows
private theorem box18909_7_gram224_run0_eq : (box18909_7_gram223_left.bind (run row18909Orientation.signs 2 0x63959051)) = box18909_7_gram224_run0 := by decide +kernel

private theorem box18909_7_gram224_run : box18909_7_gram223_left.bind (run row18909Orientation.signs 2 0x63959051) = box18909_7_gram224_run0 :=
  box18909_7_gram224_run0_eq

private def box18909_7_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram224_run0 0 0 1 9 (96565337299302) false).map Grid.toRows)
private def box18909_7_gram224_left : Option (Grid 12) := box18909_7_gram224_leftRows.map Grid.ofRows
private theorem box18909_7_gram224_left_eq : splitChild? row18909Orientation.signs box18909_7_gram224_run0 0 0 1 9 (96565337299302) false = box18909_7_gram224_left := by decide +kernel

private def box18909_7_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram224_run0 0 0 1 9 (96565337299302) true).map Grid.toRows)
private def box18909_7_gram224_right : Option (Grid 12) := box18909_7_gram224_rightRows.map Grid.ofRows
private theorem box18909_7_gram224_right_eq : splitChild? row18909Orientation.signs box18909_7_gram224_run0 0 0 1 9 (96565337299302) true = box18909_7_gram224_right := by decide +kernel

private def box18909_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram224_left.bind (run row18909Orientation.signs 32 0x9062604264326391905160514231403143215021213032104296219661946453615265326391639021303210619464539253215360526532502163902130321021535491539143919031))).map Grid.toRows)
private def box18909_7_gram225_run0 : Option (Grid 12) := box18909_7_gram225_run0Rows.map Grid.ofRows
private theorem box18909_7_gram225_run0_eq : (box18909_7_gram224_left.bind (run row18909Orientation.signs 32 0x9062604264326391905160514231403143215021213032104296219661946453615265326391639021303210619464539253215360526532502163902130321021535491539143919031)) = box18909_7_gram225_run0 := by decide +kernel

private def box18909_7_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram225_run0.bind (run row18909Orientation.signs 5 0x90626042643263919051))).map Grid.toRows)
private def box18909_7_gram225_run32 : Option (Grid 12) := box18909_7_gram225_run32Rows.map Grid.ofRows
private theorem box18909_7_gram225_run32_eq : (box18909_7_gram225_run0.bind (run row18909Orientation.signs 5 0x90626042643263919051)) = box18909_7_gram225_run32 := by decide +kernel

private theorem box18909_7_gram225_run : box18909_7_gram224_left.bind (run row18909Orientation.signs 37 0x9062604264326391905160514231403143215021213032104296219661946453615265326391639021303210619464539253215360526532502163902130321021535491539143919031) = box18909_7_gram225_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x9062604264326391905160514231403143215021213032104296219661946453615265326391639021303210619464539253215360526532502163902130321021535491539143919031 box18909_7_gram225_run0_eq (box18909_7_gram225_run32_eq)

def box18909_7_gram225 : Tree 12 := .close 37 0x9062604264326391905160514231403143215021213032104296219661946453615265326391639021303210619464539253215360526532502163902130321021535491539143919031
private theorem box18909_7_gram225_checked : box18909_7_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram224_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram225_run (by decide +kernel)

private def box18909_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram224_right.bind (run row18909Orientation.signs 32 0x5431542143212130321042962196619464539253615265326391423132106194645321536532639163906194645360526532534150414031639032106395215354915391439190519031))).map Grid.toRows)
private def box18909_7_gram226_run0 : Option (Grid 12) := box18909_7_gram226_run0Rows.map Grid.ofRows
private theorem box18909_7_gram226_run0_eq : (box18909_7_gram224_right.bind (run row18909Orientation.signs 32 0x5431542143212130321042962196619464539253615265326391423132106194645321536532639163906194645360526532534150414031639032106395215354915391439190519031)) = box18909_7_gram226_run0 := by decide +kernel

private def box18909_7_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram226_run0.bind (run row18909Orientation.signs 5 0x54315421432121303210))).map Grid.toRows)
private def box18909_7_gram226_run32 : Option (Grid 12) := box18909_7_gram226_run32Rows.map Grid.ofRows
private theorem box18909_7_gram226_run32_eq : (box18909_7_gram226_run0.bind (run row18909Orientation.signs 5 0x54315421432121303210)) = box18909_7_gram226_run32 := by decide +kernel

private theorem box18909_7_gram226_run : box18909_7_gram224_right.bind (run row18909Orientation.signs 37 0x5431542143212130321042962196619464539253615265326391423132106194645321536532639163906194645360526532534150414031639032106395215354915391439190519031) = box18909_7_gram226_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x5431542143212130321042962196619464539253615265326391423132106194645321536532639163906194645360526532534150414031639032106395215354915391439190519031 box18909_7_gram226_run0_eq (box18909_7_gram226_run32_eq)

def box18909_7_gram226 : Tree 12 := .close 37 0x5431542143212130321042962196619464539253615265326391423132106194645321536532639163906194645360526532534150414031639032106395215354915391439190519031
private theorem box18909_7_gram226_checked : box18909_7_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram224_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram226_run (by decide +kernel)

def box18909_7_gram224 : Tree 12 := .split 2 0x63959051 1 9 (96565337299302) box18909_7_gram225 box18909_7_gram226
private theorem box18909_7_gram224_checked : box18909_7_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram223_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram224_run box18909_7_gram224_left_eq box18909_7_gram224_right_eq box18909_7_gram225_checked box18909_7_gram226_checked

private def box18909_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram223_right.bind (run row18909Orientation.signs 5 0x65326390639592539051))).map Grid.toRows)
private def box18909_7_gram227_run0 : Option (Grid 12) := box18909_7_gram227_run0Rows.map Grid.ofRows
private theorem box18909_7_gram227_run0_eq : (box18909_7_gram223_right.bind (run row18909Orientation.signs 5 0x65326390639592539051)) = box18909_7_gram227_run0 := by decide +kernel

private theorem box18909_7_gram227_run : box18909_7_gram223_right.bind (run row18909Orientation.signs 5 0x65326390639592539051) = box18909_7_gram227_run0 :=
  box18909_7_gram227_run0_eq

private def box18909_7_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram227_run0 0 0 1 9 (96565337299302) false).map Grid.toRows)
private def box18909_7_gram227_left : Option (Grid 12) := box18909_7_gram227_leftRows.map Grid.ofRows
private theorem box18909_7_gram227_left_eq : splitChild? row18909Orientation.signs box18909_7_gram227_run0 0 0 1 9 (96565337299302) false = box18909_7_gram227_left := by decide +kernel

private def box18909_7_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram227_run0 0 0 1 9 (96565337299302) true).map Grid.toRows)
private def box18909_7_gram227_right : Option (Grid 12) := box18909_7_gram227_rightRows.map Grid.ofRows
private theorem box18909_7_gram227_right_eq : splitChild? row18909Orientation.signs box18909_7_gram227_run0 0 0 1 9 (96565337299302) true = box18909_7_gram227_right := by decide +kernel

private def box18909_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram227_left.bind (run row18909Orientation.signs 28 0x4321213032104296219661949253615265326432639142312130321042966194219364536532639092302130321021935491539143919031))).map Grid.toRows)
private def box18909_7_gram228_run0 : Option (Grid 12) := box18909_7_gram228_run0Rows.map Grid.ofRows
private theorem box18909_7_gram228_run0_eq : (box18909_7_gram227_left.bind (run row18909Orientation.signs 28 0x4321213032104296219661949253615265326432639142312130321042966194219364536532639092302130321021935491539143919031)) = box18909_7_gram228_run0 := by decide +kernel

private theorem box18909_7_gram228_run : box18909_7_gram227_left.bind (run row18909Orientation.signs 28 0x4321213032104296219661949253615265326432639142312130321042966194219364536532639092302130321021935491539143919031) = box18909_7_gram228_run0 :=
  box18909_7_gram228_run0_eq

def box18909_7_gram228 : Tree 12 := .close 28 0x4321213032104296219661949253615265326432639142312130321042966194219364536532639092302130321021935491539143919031
private theorem box18909_7_gram228_checked : box18909_7_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram227_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram228_run (by decide +kernel)

private def box18909_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram227_right.bind (run row18909Orientation.signs 32 0x2165219465939263925353626152653265916391423163212130321042962196619464539253615265326391213061946453653263916390329061946453549143919031))).map Grid.toRows)
private def box18909_7_gram229_run0 : Option (Grid 12) := box18909_7_gram229_run0Rows.map Grid.ofRows
private theorem box18909_7_gram229_run0_eq : (box18909_7_gram227_right.bind (run row18909Orientation.signs 32 0x2165219465939263925353626152653265916391423163212130321042962196619464539253615265326391213061946453653263916390329061946453549143919031)) = box18909_7_gram229_run0 := by decide +kernel

private def box18909_7_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram229_run0.bind (run row18909Orientation.signs 2 0x21652194))).map Grid.toRows)
private def box18909_7_gram229_run32 : Option (Grid 12) := box18909_7_gram229_run32Rows.map Grid.ofRows
private theorem box18909_7_gram229_run32_eq : (box18909_7_gram229_run0.bind (run row18909Orientation.signs 2 0x21652194)) = box18909_7_gram229_run32 := by decide +kernel

private theorem box18909_7_gram229_run : box18909_7_gram227_right.bind (run row18909Orientation.signs 34 0x2165219465939263925353626152653265916391423163212130321042962196619464539253615265326391213061946453653263916390329061946453549143919031) = box18909_7_gram229_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x2165219465939263925353626152653265916391423163212130321042962196619464539253615265326391213061946453653263916390329061946453549143919031 box18909_7_gram229_run0_eq (box18909_7_gram229_run32_eq)

def box18909_7_gram229 : Tree 12 := .close 34 0x2165219465939263925353626152653265916391423163212130321042962196619464539253615265326391213061946453653263916390329061946453549143919031
private theorem box18909_7_gram229_checked : box18909_7_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram227_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram229_run (by decide +kernel)

def box18909_7_gram227 : Tree 12 := .split 5 0x65326390639592539051 1 9 (96565337299302) box18909_7_gram228 box18909_7_gram229
private theorem box18909_7_gram227_checked : box18909_7_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram223_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram227_run box18909_7_gram227_left_eq box18909_7_gram227_right_eq box18909_7_gram228_checked box18909_7_gram229_checked

def box18909_7_gram223 : Tree 12 := .split 3 0x659390316390 5 9 (112186069131177) box18909_7_gram224 box18909_7_gram227
private theorem box18909_7_gram223_checked : box18909_7_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram222_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram223_run box18909_7_gram223_left_eq box18909_7_gram223_right_eq box18909_7_gram224_checked box18909_7_gram227_checked

private def box18909_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram222_right.bind (run row18909Orientation.signs 28 0x2193925321303210219392539231213032102193925321303210219392532130321021939253213032102193925332102193925343919031))).map Grid.toRows)
private def box18909_7_gram230_run0 : Option (Grid 12) := box18909_7_gram230_run0Rows.map Grid.ofRows
private theorem box18909_7_gram230_run0_eq : (box18909_7_gram222_right.bind (run row18909Orientation.signs 28 0x2193925321303210219392539231213032102193925321303210219392532130321021939253213032102193925332102193925343919031)) = box18909_7_gram230_run0 := by decide +kernel

private theorem box18909_7_gram230_run : box18909_7_gram222_right.bind (run row18909Orientation.signs 28 0x2193925321303210219392539231213032102193925321303210219392532130321021939253213032102193925332102193925343919031) = box18909_7_gram230_run0 :=
  box18909_7_gram230_run0_eq

private def box18909_7_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram230_run0 0 0 5 9 (112186069131177) false).map Grid.toRows)
private def box18909_7_gram230_left : Option (Grid 12) := box18909_7_gram230_leftRows.map Grid.ofRows
private theorem box18909_7_gram230_left_eq : splitChild? row18909Orientation.signs box18909_7_gram230_run0 0 0 5 9 (112186069131177) false = box18909_7_gram230_left := by decide +kernel

private def box18909_7_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram230_run0 0 0 5 9 (112186069131177) true).map Grid.toRows)
private def box18909_7_gram230_right : Option (Grid 12) := box18909_7_gram230_rightRows.map Grid.ofRows
private theorem box18909_7_gram230_right_eq : splitChild? row18909Orientation.signs box18909_7_gram230_run0 0 0 5 9 (112186069131177) true = box18909_7_gram230_right := by decide +kernel

private def box18909_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram230_left.bind (run row18909Orientation.signs 30 0x219661959165619461526532643263913241423121303210429621966194649361939253639263902130321021939253605253919051502121303210))).map Grid.toRows)
private def box18909_7_gram231_run0 : Option (Grid 12) := box18909_7_gram231_run0Rows.map Grid.ofRows
private theorem box18909_7_gram231_run0_eq : (box18909_7_gram230_left.bind (run row18909Orientation.signs 30 0x219661959165619461526532643263913241423121303210429621966194649361939253639263902130321021939253605253919051502121303210)) = box18909_7_gram231_run0 := by decide +kernel

private theorem box18909_7_gram231_run : box18909_7_gram230_left.bind (run row18909Orientation.signs 30 0x219661959165619461526532643263913241423121303210429621966194649361939253639263902130321021939253605253919051502121303210) = box18909_7_gram231_run0 :=
  box18909_7_gram231_run0_eq

def box18909_7_gram231 : Tree 12 := .close 30 0x219661959165619461526532643263913241423121303210429621966194649361939253639263902130321021939253605253919051502121303210
private theorem box18909_7_gram231_checked : box18909_7_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram230_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram231_run (by decide +kernel)

private def box18909_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram230_right.bind (run row18909Orientation.signs 14 0x42966493925363929231423163902130321021939253605253915021))).map Grid.toRows)
private def box18909_7_gram232_run0 : Option (Grid 12) := box18909_7_gram232_run0Rows.map Grid.ofRows
private theorem box18909_7_gram232_run0_eq : (box18909_7_gram230_right.bind (run row18909Orientation.signs 14 0x42966493925363929231423163902130321021939253605253915021)) = box18909_7_gram232_run0 := by decide +kernel

private theorem box18909_7_gram232_run : box18909_7_gram230_right.bind (run row18909Orientation.signs 14 0x42966493925363929231423163902130321021939253605253915021) = box18909_7_gram232_run0 :=
  box18909_7_gram232_run0_eq

def box18909_7_gram232 : Tree 12 := .close 14 0x42966493925363929231423163902130321021939253605253915021
private theorem box18909_7_gram232_checked : box18909_7_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram230_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram232_run (by decide +kernel)

def box18909_7_gram230 : Tree 12 := .split 28 0x2193925321303210219392539231213032102193925321303210219392532130321021939253213032102193925332102193925343919031 5 9 (112186069131177) box18909_7_gram231 box18909_7_gram232
private theorem box18909_7_gram230_checked : box18909_7_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram222_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram230_run box18909_7_gram230_left_eq box18909_7_gram230_right_eq box18909_7_gram231_checked box18909_7_gram232_checked

def box18909_7_gram222 : Tree 12 := .split 3 0x439554919051 3 9 (-44346197587930) box18909_7_gram223 box18909_7_gram230
private theorem box18909_7_gram222_checked : box18909_7_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram221_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram222_run box18909_7_gram222_left_eq box18909_7_gram222_right_eq box18909_7_gram223_checked box18909_7_gram230_checked

private def box18909_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram221_right.bind (run row18909Orientation.signs 12 0x917474919051423191747491435191747491549143717194))).map Grid.toRows)
private def box18909_7_gram233_run0 : Option (Grid 12) := box18909_7_gram233_run0Rows.map Grid.ofRows
private theorem box18909_7_gram233_run0_eq : (box18909_7_gram221_right.bind (run row18909Orientation.signs 12 0x917474919051423191747491435191747491549143717194)) = box18909_7_gram233_run0 := by decide +kernel

private theorem box18909_7_gram233_run : box18909_7_gram221_right.bind (run row18909Orientation.signs 12 0x917474919051423191747491435191747491549143717194) = box18909_7_gram233_run0 :=
  box18909_7_gram233_run0_eq

private def box18909_7_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram233_run0 0 0 3 9 (-44346197587930) false).map Grid.toRows)
private def box18909_7_gram233_left : Option (Grid 12) := box18909_7_gram233_leftRows.map Grid.ofRows
private theorem box18909_7_gram233_left_eq : splitChild? row18909Orientation.signs box18909_7_gram233_run0 0 0 3 9 (-44346197587930) false = box18909_7_gram233_left := by decide +kernel

private def box18909_7_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram233_run0 0 0 3 9 (-44346197587930) true).map Grid.toRows)
private def box18909_7_gram233_right : Option (Grid 12) := box18909_7_gram233_rightRows.map Grid.ofRows
private theorem box18909_7_gram233_right_eq : splitChild? row18909Orientation.signs box18909_7_gram233_run0 0 0 3 9 (-44346197587930) true = box18909_7_gram233_right := by decide +kernel

private def box18909_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram233_left.bind (run row18909Orientation.signs 4 0x6593439190316390))).map Grid.toRows)
private def box18909_7_gram234_run0 : Option (Grid 12) := box18909_7_gram234_run0Rows.map Grid.ofRows
private theorem box18909_7_gram234_run0_eq : (box18909_7_gram233_left.bind (run row18909Orientation.signs 4 0x6593439190316390)) = box18909_7_gram234_run0 := by decide +kernel

private theorem box18909_7_gram234_run : box18909_7_gram233_left.bind (run row18909Orientation.signs 4 0x6593439190316390) = box18909_7_gram234_run0 :=
  box18909_7_gram234_run0_eq

private def box18909_7_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram234_run0 0 0 5 9 (112186069131177) false).map Grid.toRows)
private def box18909_7_gram234_left : Option (Grid 12) := box18909_7_gram234_leftRows.map Grid.ofRows
private theorem box18909_7_gram234_left_eq : splitChild? row18909Orientation.signs box18909_7_gram234_run0 0 0 5 9 (112186069131177) false = box18909_7_gram234_left := by decide +kernel

private def box18909_7_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram234_run0 0 0 5 9 (112186069131177) true).map Grid.toRows)
private def box18909_7_gram234_right : Option (Grid 12) := box18909_7_gram234_rightRows.map Grid.ofRows
private theorem box18909_7_gram234_right_eq : splitChild? row18909Orientation.signs box18909_7_gram234_run0 0 0 5 9 (112186069131177) true = box18909_7_gram234_right := by decide +kernel

private def box18909_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram234_left.bind (run row18909Orientation.signs 26 0x61959165619464536152653263916390213032106194645321536052653243519051503163902130321063952153549153919051))).map Grid.toRows)
private def box18909_7_gram235_run0 : Option (Grid 12) := box18909_7_gram235_run0Rows.map Grid.ofRows
private theorem box18909_7_gram235_run0_eq : (box18909_7_gram234_left.bind (run row18909Orientation.signs 26 0x61959165619464536152653263916390213032106194645321536052653243519051503163902130321063952153549153919051)) = box18909_7_gram235_run0 := by decide +kernel

private theorem box18909_7_gram235_run : box18909_7_gram234_left.bind (run row18909Orientation.signs 26 0x61959165619464536152653263916390213032106194645321536052653243519051503163902130321063952153549153919051) = box18909_7_gram235_run0 :=
  box18909_7_gram235_run0_eq

def box18909_7_gram235 : Tree 12 := .close 26 0x61959165619464536152653263916390213032106194645321536052653243519051503163902130321063952153549153919051
private theorem box18909_7_gram235_checked : box18909_7_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram234_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram235_run (by decide +kernel)

private def box18909_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram234_right.bind (run row18909Orientation.signs 32 0x924142312130321042962194925364719261213032104296619421946152653276916391647142966194645361526532639161946453653263906395925354919051))).map Grid.toRows)
private def box18909_7_gram236_run0 : Option (Grid 12) := box18909_7_gram236_run0Rows.map Grid.ofRows
private theorem box18909_7_gram236_run0_eq : (box18909_7_gram234_right.bind (run row18909Orientation.signs 32 0x924142312130321042962194925364719261213032104296619421946152653276916391647142966194645361526532639161946453653263906395925354919051)) = box18909_7_gram236_run0 := by decide +kernel

private def box18909_7_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram236_run0.bind (run row18909Orientation.signs 1 0x9241))).map Grid.toRows)
private def box18909_7_gram236_run32 : Option (Grid 12) := box18909_7_gram236_run32Rows.map Grid.ofRows
private theorem box18909_7_gram236_run32_eq : (box18909_7_gram236_run0.bind (run row18909Orientation.signs 1 0x9241)) = box18909_7_gram236_run32 := by decide +kernel

private theorem box18909_7_gram236_run : box18909_7_gram234_right.bind (run row18909Orientation.signs 33 0x924142312130321042962194925364719261213032104296619421946152653276916391647142966194645361526532639161946453653263906395925354919051) = box18909_7_gram236_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x924142312130321042962194925364719261213032104296619421946152653276916391647142966194645361526532639161946453653263906395925354919051 box18909_7_gram236_run0_eq (box18909_7_gram236_run32_eq)

def box18909_7_gram236 : Tree 12 := .close 33 0x924142312130321042962194925364719261213032104296619421946152653276916391647142966194645361526532639161946453653263906395925354919051
private theorem box18909_7_gram236_checked : box18909_7_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram234_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram236_run (by decide +kernel)

def box18909_7_gram234 : Tree 12 := .split 4 0x6593439190316390 5 9 (112186069131177) box18909_7_gram235 box18909_7_gram236
private theorem box18909_7_gram234_checked : box18909_7_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram233_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram234_run box18909_7_gram234_left_eq box18909_7_gram234_right_eq box18909_7_gram235_checked box18909_7_gram236_checked

private def box18909_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram233_right.bind (run row18909Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box18909_7_gram237_run0 : Option (Grid 12) := box18909_7_gram237_run0Rows.map Grid.ofRows
private theorem box18909_7_gram237_run0_eq : (box18909_7_gram233_right.bind (run row18909Orientation.signs 3 0x403143919031)) = box18909_7_gram237_run0 := by decide +kernel

private theorem box18909_7_gram237_run : box18909_7_gram233_right.bind (run row18909Orientation.signs 3 0x403143919031) = box18909_7_gram237_run0 :=
  box18909_7_gram237_run0_eq

private def box18909_7_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram237_run0 0 0 5 9 (112186069131177) false).map Grid.toRows)
private def box18909_7_gram237_left : Option (Grid 12) := box18909_7_gram237_leftRows.map Grid.ofRows
private theorem box18909_7_gram237_left_eq : splitChild? row18909Orientation.signs box18909_7_gram237_run0 0 0 5 9 (112186069131177) false = box18909_7_gram237_left := by decide +kernel

private def box18909_7_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram237_run0 0 0 5 9 (112186069131177) true).map Grid.toRows)
private def box18909_7_gram237_right : Option (Grid 12) := box18909_7_gram237_rightRows.map Grid.ofRows
private theorem box18909_7_gram237_right_eq : splitChild? row18909Orientation.signs box18909_7_gram237_run0 0 0 5 9 (112186069131177) true = box18909_7_gram237_right := by decide +kernel

private def box18909_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram237_left.bind (run row18909Orientation.signs 21 0x429664539253653263914231329092402130429661946493639242316390329060929051504192535491))).map Grid.toRows)
private def box18909_7_gram238_run0 : Option (Grid 12) := box18909_7_gram238_run0Rows.map Grid.ofRows
private theorem box18909_7_gram238_run0_eq : (box18909_7_gram237_left.bind (run row18909Orientation.signs 21 0x429664539253653263914231329092402130429661946493639242316390329060929051504192535491)) = box18909_7_gram238_run0 := by decide +kernel

private theorem box18909_7_gram238_run : box18909_7_gram237_left.bind (run row18909Orientation.signs 21 0x429664539253653263914231329092402130429661946493639242316390329060929051504192535491) = box18909_7_gram238_run0 :=
  box18909_7_gram238_run0_eq

def box18909_7_gram238 : Tree 12 := .close 21 0x429664539253653263914231329092402130429661946493639242316390329060929051504192535491
private theorem box18909_7_gram238_checked : box18909_7_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram237_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram238_run (by decide +kernel)

private def box18909_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram237_right.bind (run row18909Orientation.signs 16 0x9051502121309253215332909253605290515021213032906395925354919051))).map Grid.toRows)
private def box18909_7_gram239_run0 : Option (Grid 12) := box18909_7_gram239_run0Rows.map Grid.ofRows
private theorem box18909_7_gram239_run0_eq : (box18909_7_gram237_right.bind (run row18909Orientation.signs 16 0x9051502121309253215332909253605290515021213032906395925354919051)) = box18909_7_gram239_run0 := by decide +kernel

private theorem box18909_7_gram239_run : box18909_7_gram237_right.bind (run row18909Orientation.signs 16 0x9051502121309253215332909253605290515021213032906395925354919051) = box18909_7_gram239_run0 :=
  box18909_7_gram239_run0_eq

private def box18909_7_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram239_run0 0 0 3 9 (-32746399530355) false).map Grid.toRows)
private def box18909_7_gram239_left : Option (Grid 12) := box18909_7_gram239_leftRows.map Grid.ofRows
private theorem box18909_7_gram239_left_eq : splitChild? row18909Orientation.signs box18909_7_gram239_run0 0 0 3 9 (-32746399530355) false = box18909_7_gram239_left := by decide +kernel

private def box18909_7_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram239_run0 0 0 3 9 (-32746399530355) true).map Grid.toRows)
private def box18909_7_gram239_right : Option (Grid 12) := box18909_7_gram239_rightRows.map Grid.ofRows
private theorem box18909_7_gram239_right_eq : splitChild? row18909Orientation.signs box18909_7_gram239_run0 0 0 3 9 (-32746399530355) true = box18909_7_gram239_right := by decide +kernel

private def box18909_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram239_left.bind (run row18909Orientation.signs 22 0x9241213032104296219464536532639142966194645392536532639032906395659392536052439142319031))).map Grid.toRows)
private def box18909_7_gram240_run0 : Option (Grid 12) := box18909_7_gram240_run0Rows.map Grid.ofRows
private theorem box18909_7_gram240_run0_eq : (box18909_7_gram239_left.bind (run row18909Orientation.signs 22 0x9241213032104296219464536532639142966194645392536532639032906395659392536052439142319031)) = box18909_7_gram240_run0 := by decide +kernel

private theorem box18909_7_gram240_run : box18909_7_gram239_left.bind (run row18909Orientation.signs 22 0x9241213032104296219464536532639142966194645392536532639032906395659392536052439142319031) = box18909_7_gram240_run0 :=
  box18909_7_gram240_run0_eq

def box18909_7_gram240 : Tree 12 := .close 22 0x9241213032104296219464536532639142966194645392536532639032906395659392536052439142319031
private theorem box18909_7_gram240_checked : box18909_7_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram239_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram240_run (by decide +kernel)

private def box18909_7_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram239_right.bind (run row18909Orientation.signs 27 0x429664536392653263914231639032902130619464539253609290515021639032902130321065932193925360524391903163903290))).map Grid.toRows)
private def box18909_7_gram241_run0 : Option (Grid 12) := box18909_7_gram241_run0Rows.map Grid.ofRows
private theorem box18909_7_gram241_run0_eq : (box18909_7_gram239_right.bind (run row18909Orientation.signs 27 0x429664536392653263914231639032902130619464539253609290515021639032902130321065932193925360524391903163903290)) = box18909_7_gram241_run0 := by decide +kernel

private theorem box18909_7_gram241_run : box18909_7_gram239_right.bind (run row18909Orientation.signs 27 0x429664536392653263914231639032902130619464539253609290515021639032902130321065932193925360524391903163903290) = box18909_7_gram241_run0 :=
  box18909_7_gram241_run0_eq

def box18909_7_gram241 : Tree 12 := .close 27 0x429664536392653263914231639032902130619464539253609290515021639032902130321065932193925360524391903163903290
private theorem box18909_7_gram241_checked : box18909_7_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram239_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram241_run (by decide +kernel)

def box18909_7_gram239 : Tree 12 := .split 16 0x9051502121309253215332909253605290515021213032906395925354919051 3 9 (-32746399530355) box18909_7_gram240 box18909_7_gram241
private theorem box18909_7_gram239_checked : box18909_7_gram239.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram237_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram239_run box18909_7_gram239_left_eq box18909_7_gram239_right_eq box18909_7_gram240_checked box18909_7_gram241_checked

def box18909_7_gram237 : Tree 12 := .split 3 0x403143919031 5 9 (112186069131177) box18909_7_gram238 box18909_7_gram239
private theorem box18909_7_gram237_checked : box18909_7_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram233_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram237_run box18909_7_gram237_left_eq box18909_7_gram237_right_eq box18909_7_gram238_checked box18909_7_gram239_checked

def box18909_7_gram233 : Tree 12 := .split 12 0x917474919051423191747491435191747491549143717194 3 9 (-44346197587930) box18909_7_gram234 box18909_7_gram237
private theorem box18909_7_gram233_checked : box18909_7_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram221_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram233_run box18909_7_gram233_left_eq box18909_7_gram233_right_eq box18909_7_gram234_checked box18909_7_gram237_checked

def box18909_7_gram221 : Tree 12 := .split 0 0x0 1 9 (110805025951411) box18909_7_gram222 box18909_7_gram233
private theorem box18909_7_gram221_checked : box18909_7_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram207_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram221_run box18909_7_gram221_left_eq box18909_7_gram221_right_eq box18909_7_gram222_checked box18909_7_gram233_checked

def box18909_7_gram207 : Tree 12 := .split 0 0x0 5 9 (94538186366529) box18909_7_gram208 box18909_7_gram221
theorem box18909_7_gram207_checked : box18909_7_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram189_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram207_run box18909_7_gram207_left_eq box18909_7_gram207_right_eq box18909_7_gram208_checked box18909_7_gram221_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
