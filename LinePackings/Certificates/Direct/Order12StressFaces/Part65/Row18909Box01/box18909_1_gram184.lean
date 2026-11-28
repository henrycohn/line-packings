module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_1_gram184_run : box18909_1_gram168_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram168_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram168_right

private def box18909_1_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram168_right 0 0 5 9 (163170111533919) false).map Grid.toRows)
private def box18909_1_gram184_left : Option (Grid 12) := box18909_1_gram184_leftRows.map Grid.ofRows
private theorem box18909_1_gram184_left_eq : splitChild? row18909Orientation.signs box18909_1_gram168_right 0 0 5 9 (163170111533919) false = box18909_1_gram184_left := by decide +kernel

private def box18909_1_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram168_right 0 0 5 9 (163170111533919) true).map Grid.toRows)
private def box18909_1_gram184_right : Option (Grid 12) := box18909_1_gram184_rightRows.map Grid.ofRows
private theorem box18909_1_gram184_right_eq : splitChild? row18909Orientation.signs box18909_1_gram168_right 0 0 5 9 (163170111533919) true = box18909_1_gram184_right := by decide +kernel

private def box18909_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram184_left.bind (run row18909Orientation.signs 2 0x42515491))).map Grid.toRows)
private def box18909_1_gram185_run0 : Option (Grid 12) := box18909_1_gram185_run0Rows.map Grid.ofRows
private theorem box18909_1_gram185_run0_eq : (box18909_1_gram184_left.bind (run row18909Orientation.signs 2 0x42515491)) = box18909_1_gram185_run0 := by decide +kernel

private theorem box18909_1_gram185_run : box18909_1_gram184_left.bind (run row18909Orientation.signs 2 0x42515491) = box18909_1_gram185_run0 :=
  box18909_1_gram185_run0_eq

private def box18909_1_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram185_run0 0 0 1 9 (109096918923943) false).map Grid.toRows)
private def box18909_1_gram185_left : Option (Grid 12) := box18909_1_gram185_leftRows.map Grid.ofRows
private theorem box18909_1_gram185_left_eq : splitChild? row18909Orientation.signs box18909_1_gram185_run0 0 0 1 9 (109096918923943) false = box18909_1_gram185_left := by decide +kernel

private def box18909_1_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram185_run0 0 0 1 9 (109096918923943) true).map Grid.toRows)
private def box18909_1_gram185_right : Option (Grid 12) := box18909_1_gram185_rightRows.map Grid.ofRows
private theorem box18909_1_gram185_right_eq : splitChild? row18909Orientation.signs box18909_1_gram185_run0 0 0 1 9 (109096918923943) true = box18909_1_gram185_right := by decide +kernel

private def box18909_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram185_left.bind (run row18909Orientation.signs 27 0x213032104392605290519231502121303210219392533210429665932193925321303210219392532130321021939253423143955491))).map Grid.toRows)
private def box18909_1_gram186_run0 : Option (Grid 12) := box18909_1_gram186_run0Rows.map Grid.ofRows
private theorem box18909_1_gram186_run0_eq : (box18909_1_gram185_left.bind (run row18909Orientation.signs 27 0x213032104392605290519231502121303210219392533210429665932193925321303210219392532130321021939253423143955491)) = box18909_1_gram186_run0 := by decide +kernel

private theorem box18909_1_gram186_run : box18909_1_gram185_left.bind (run row18909Orientation.signs 27 0x213032104392605290519231502121303210219392533210429665932193925321303210219392532130321021939253423143955491) = box18909_1_gram186_run0 :=
  box18909_1_gram186_run0_eq

private def box18909_1_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram186_run0 0 0 3 9 (-38411486819983) false).map Grid.toRows)
private def box18909_1_gram186_left : Option (Grid 12) := box18909_1_gram186_leftRows.map Grid.ofRows
private theorem box18909_1_gram186_left_eq : splitChild? row18909Orientation.signs box18909_1_gram186_run0 0 0 3 9 (-38411486819983) false = box18909_1_gram186_left := by decide +kernel

private def box18909_1_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram186_run0 0 0 3 9 (-38411486819983) true).map Grid.toRows)
private def box18909_1_gram186_right : Option (Grid 12) := box18909_1_gram186_rightRows.map Grid.ofRows
private theorem box18909_1_gram186_right_eq : splitChild? row18909Orientation.signs box18909_1_gram186_run0 0 0 3 9 (-38411486819983) true = box18909_1_gram186_right := by decide +kernel

private def box18909_1_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram186_left.bind (run row18909Orientation.signs 32 0x429692436432639192314231432121303210429661942193925364319231213032106194219392536492615265329231423163902130321042966395219392536092605243919051903150213210))).map Grid.toRows)
private def box18909_1_gram187_run0 : Option (Grid 12) := box18909_1_gram187_run0Rows.map Grid.ofRows
private theorem box18909_1_gram187_run0_eq : (box18909_1_gram186_left.bind (run row18909Orientation.signs 32 0x429692436432639192314231432121303210429661942193925364319231213032106194219392536492615265329231423163902130321042966395219392536092605243919051903150213210)) = box18909_1_gram187_run0 := by decide +kernel

private def box18909_1_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram187_run0.bind (run row18909Orientation.signs 7 0x4296924364326391923142314321))).map Grid.toRows)
private def box18909_1_gram187_run32 : Option (Grid 12) := box18909_1_gram187_run32Rows.map Grid.ofRows
private theorem box18909_1_gram187_run32_eq : (box18909_1_gram187_run0.bind (run row18909Orientation.signs 7 0x4296924364326391923142314321)) = box18909_1_gram187_run32 := by decide +kernel

private theorem box18909_1_gram187_run : box18909_1_gram186_left.bind (run row18909Orientation.signs 39 0x429692436432639192314231432121303210429661942193925364319231213032106194219392536492615265329231423163902130321042966395219392536092605243919051903150213210) = box18909_1_gram187_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x429692436432639192314231432121303210429661942193925364319231213032106194219392536492615265329231423163902130321042966395219392536092605243919051903150213210 box18909_1_gram187_run0_eq (box18909_1_gram187_run32_eq)

def box18909_1_gram187 : Tree 12 := .close 39 0x429692436432639192314231432121303210429661942193925364319231213032106194219392536492615265329231423163902130321042966395219392536092605243919051903150213210
private theorem box18909_1_gram187_checked : box18909_1_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram186_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram187_run (by decide +kernel)

private def box18909_1_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram186_right.bind (run row18909Orientation.signs 11 0x21966194649361936392439232919231639021303210))).map Grid.toRows)
private def box18909_1_gram188_run0 : Option (Grid 12) := box18909_1_gram188_run0Rows.map Grid.ofRows
private theorem box18909_1_gram188_run0_eq : (box18909_1_gram186_right.bind (run row18909Orientation.signs 11 0x21966194649361936392439232919231639021303210)) = box18909_1_gram188_run0 := by decide +kernel

private theorem box18909_1_gram188_run : box18909_1_gram186_right.bind (run row18909Orientation.signs 11 0x21966194649361936392439232919231639021303210) = box18909_1_gram188_run0 :=
  box18909_1_gram188_run0_eq

def box18909_1_gram188 : Tree 12 := .close 11 0x21966194649361936392439232919231639021303210
private theorem box18909_1_gram188_checked : box18909_1_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram186_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram188_run (by decide +kernel)

def box18909_1_gram186 : Tree 12 := .split 27 0x213032104392605290519231502121303210219392533210429665932193925321303210219392532130321021939253423143955491 3 9 (-38411486819983) box18909_1_gram187 box18909_1_gram188
private theorem box18909_1_gram186_checked : box18909_1_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram185_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram186_run box18909_1_gram186_left_eq box18909_1_gram186_right_eq box18909_1_gram187_checked box18909_1_gram188_checked

private def box18909_1_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram185_right.bind (run row18909Orientation.signs 11 0x91747491917474914371435190517194917474915491))).map Grid.toRows)
private def box18909_1_gram189_run0 : Option (Grid 12) := box18909_1_gram189_run0Rows.map Grid.ofRows
private theorem box18909_1_gram189_run0_eq : (box18909_1_gram185_right.bind (run row18909Orientation.signs 11 0x91747491917474914371435190517194917474915491)) = box18909_1_gram189_run0 := by decide +kernel

private theorem box18909_1_gram189_run : box18909_1_gram185_right.bind (run row18909Orientation.signs 11 0x91747491917474914371435190517194917474915491) = box18909_1_gram189_run0 :=
  box18909_1_gram189_run0_eq

private def box18909_1_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram189_run0 0 0 3 9 (-38411486819983) false).map Grid.toRows)
private def box18909_1_gram189_left : Option (Grid 12) := box18909_1_gram189_leftRows.map Grid.ofRows
private theorem box18909_1_gram189_left_eq : splitChild? row18909Orientation.signs box18909_1_gram189_run0 0 0 3 9 (-38411486819983) false = box18909_1_gram189_left := by decide +kernel

private def box18909_1_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram189_run0 0 0 3 9 (-38411486819983) true).map Grid.toRows)
private def box18909_1_gram189_right : Option (Grid 12) := box18909_1_gram189_rightRows.map Grid.ofRows
private theorem box18909_1_gram189_right_eq : splitChild? row18909Orientation.signs box18909_1_gram189_run0 0 0 3 9 (-38411486819983) true = box18909_1_gram189_right := by decide +kernel

private def box18909_1_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram189_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1956593))).map Grid.toRows)
private def box18909_1_gram190_run0 : Option (Grid 12) := box18909_1_gram190_run0Rows.map Grid.ofRows
private theorem box18909_1_gram190_run0_eq : (box18909_1_gram189_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1956593)) = box18909_1_gram190_run0 := by decide +kernel

private theorem box18909_1_gram190_run : box18909_1_gram189_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1956593) = box18909_1_gram190_run0 :=
  box18909_1_gram190_run0_eq

private def box18909_1_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram190_run0 0 0 5 9 (144838463071467) false).map Grid.toRows)
private def box18909_1_gram190_left : Option (Grid 12) := box18909_1_gram190_leftRows.map Grid.ofRows
private theorem box18909_1_gram190_left_eq : splitChild? row18909Orientation.signs box18909_1_gram190_run0 0 0 5 9 (144838463071467) false = box18909_1_gram190_left := by decide +kernel

private def box18909_1_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram190_run0 0 0 5 9 (144838463071467) true).map Grid.toRows)
private def box18909_1_gram190_right : Option (Grid 12) := box18909_1_gram190_rightRows.map Grid.ofRows
private theorem box18909_1_gram190_right_eq : splitChild? row18909Orientation.signs box18909_1_gram190_run0 0 0 5 9 (144838463071467) true = box18909_1_gram190_right := by decide +kernel

private def box18909_1_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram190_left.bind (run row18909Orientation.signs 10 0xa195a97165326390729063957293709392539051))).map Grid.toRows)
private def box18909_1_gram191_run0 : Option (Grid 12) := box18909_1_gram191_run0Rows.map Grid.ofRows
private theorem box18909_1_gram191_run0_eq : (box18909_1_gram190_left.bind (run row18909Orientation.signs 10 0xa195a97165326390729063957293709392539051)) = box18909_1_gram191_run0 := by decide +kernel

private theorem box18909_1_gram191_run : box18909_1_gram190_left.bind (run row18909Orientation.signs 10 0xa195a97165326390729063957293709392539051) = box18909_1_gram191_run0 :=
  box18909_1_gram191_run0_eq

private def box18909_1_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram191_run0 0 0 1 9 (122086106181295) false).map Grid.toRows)
private def box18909_1_gram191_left : Option (Grid 12) := box18909_1_gram191_leftRows.map Grid.ofRows
private theorem box18909_1_gram191_left_eq : splitChild? row18909Orientation.signs box18909_1_gram191_run0 0 0 1 9 (122086106181295) false = box18909_1_gram191_left := by decide +kernel

private def box18909_1_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram191_run0 0 0 1 9 (122086106181295) true).map Grid.toRows)
private def box18909_1_gram191_right : Option (Grid 12) := box18909_1_gram191_rightRows.map Grid.ofRows
private theorem box18909_1_gram191_right_eq : splitChild? row18909Orientation.signs box18909_1_gram191_run0 0 0 1 9 (122086106181295) true = box18909_1_gram191_right := by decide +kernel

private def box18909_1_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram191_left.bind (run row18909Orientation.signs 22 0x5042504142314031432121303210429621946453925365326391423163903290429661946453549143919031))).map Grid.toRows)
private def box18909_1_gram192_run0 : Option (Grid 12) := box18909_1_gram192_run0Rows.map Grid.ofRows
private theorem box18909_1_gram192_run0_eq : (box18909_1_gram191_left.bind (run row18909Orientation.signs 22 0x5042504142314031432121303210429621946453925365326391423163903290429661946453549143919031)) = box18909_1_gram192_run0 := by decide +kernel

private theorem box18909_1_gram192_run : box18909_1_gram191_left.bind (run row18909Orientation.signs 22 0x5042504142314031432121303210429621946453925365326391423163903290429661946453549143919031) = box18909_1_gram192_run0 :=
  box18909_1_gram192_run0_eq

def box18909_1_gram192 : Tree 12 := .close 22 0x5042504142314031432121303210429621946453925365326391423163903290429661946453549143919031
private theorem box18909_1_gram192_checked : box18909_1_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram191_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram192_run (by decide +kernel)

private def box18909_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram191_right.bind (run row18909Orientation.signs 32 0x542121303210429692a52194645392536532549163914391a971a2714271534172404296a19571946194917470936453425372a1749154914391a971a2519031))).map Grid.toRows)
private def box18909_1_gram193_run0 : Option (Grid 12) := box18909_1_gram193_run0Rows.map Grid.ofRows
private theorem box18909_1_gram193_run0_eq : (box18909_1_gram191_right.bind (run row18909Orientation.signs 32 0x542121303210429692a52194645392536532549163914391a971a2714271534172404296a19571946194917470936453425372a1749154914391a971a2519031)) = box18909_1_gram193_run0 := by decide +kernel

private theorem box18909_1_gram193_run : box18909_1_gram191_right.bind (run row18909Orientation.signs 32 0x542121303210429692a52194645392536532549163914391a971a2714271534172404296a19571946194917470936453425372a1749154914391a971a2519031) = box18909_1_gram193_run0 :=
  box18909_1_gram193_run0_eq

def box18909_1_gram193 : Tree 12 := .close 32 0x542121303210429692a52194645392536532549163914391a971a2714271534172404296a19571946194917470936453425372a1749154914391a971a2519031
private theorem box18909_1_gram193_checked : box18909_1_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram191_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram193_run (by decide +kernel)

def box18909_1_gram191 : Tree 12 := .split 10 0xa195a97165326390729063957293709392539051 1 9 (122086106181295) box18909_1_gram192 box18909_1_gram193
private theorem box18909_1_gram191_checked : box18909_1_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram190_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram191_run box18909_1_gram191_left_eq box18909_1_gram191_right_eq box18909_1_gram192_checked box18909_1_gram193_checked

private def box18909_1_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram190_right.bind (run row18909Orientation.signs 32 0xa480a071a19570a1a4917291a971a195a052a2937093a971a951a840a397a395a195a093a971a471a9517251a051a3974296a3956395a195759392537591a9519051))).map Grid.toRows)
private def box18909_1_gram194_run0 : Option (Grid 12) := box18909_1_gram194_run0Rows.map Grid.ofRows
private theorem box18909_1_gram194_run0_eq : (box18909_1_gram190_right.bind (run row18909Orientation.signs 32 0xa480a071a19570a1a4917291a971a195a052a2937093a971a951a840a397a395a195a093a971a471a9517251a051a3974296a3956395a195759392537591a9519051)) = box18909_1_gram194_run0 := by decide +kernel

private def box18909_1_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram194_run0.bind (run row18909Orientation.signs 1 0xa480))).map Grid.toRows)
private def box18909_1_gram194_run32 : Option (Grid 12) := box18909_1_gram194_run32Rows.map Grid.ofRows
private theorem box18909_1_gram194_run32_eq : (box18909_1_gram194_run0.bind (run row18909Orientation.signs 1 0xa480)) = box18909_1_gram194_run32 := by decide +kernel

private theorem box18909_1_gram194_run : box18909_1_gram190_right.bind (run row18909Orientation.signs 33 0xa480a071a19570a1a4917291a971a195a052a2937093a971a951a840a397a395a195a093a971a471a9517251a051a3974296a3956395a195759392537591a9519051) = box18909_1_gram194_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0xa480a071a19570a1a4917291a971a195a052a2937093a971a951a840a397a395a195a093a971a471a9517251a051a3974296a3956395a195759392537591a9519051 box18909_1_gram194_run0_eq (box18909_1_gram194_run32_eq)

private def box18909_1_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram194_run32 0 0 1 9 (122086106181295) false).map Grid.toRows)
private def box18909_1_gram194_left : Option (Grid 12) := box18909_1_gram194_leftRows.map Grid.ofRows
private theorem box18909_1_gram194_left_eq : splitChild? row18909Orientation.signs box18909_1_gram194_run32 0 0 1 9 (122086106181295) false = box18909_1_gram194_left := by decide +kernel

private def box18909_1_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram194_run32 0 0 1 9 (122086106181295) true).map Grid.toRows)
private def box18909_1_gram194_right : Option (Grid 12) := box18909_1_gram194_rightRows.map Grid.ofRows
private theorem box18909_1_gram194_right_eq : splitChild? row18909Orientation.signs box18909_1_gram194_run32 0 0 1 9 (122086106181295) true = box18909_1_gram194_right := by decide +kernel

private def box18909_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram194_left.bind (run row18909Orientation.signs 32 0xb084b4a3b062605243a160a1a691a491a971b271b761a341403176215021a4802130a397a195619472932193b183925381436152a052653264a143a172a1a691a491a971a271a951a031403163903290a48064a9b3a8b1a7a397a19561947293219364926152a052653272a1a3914391a29172914291a9714271a95190316390a840))).map Grid.toRows)
private def box18909_1_gram195_run0 : Option (Grid 12) := box18909_1_gram195_run0Rows.map Grid.ofRows
private theorem box18909_1_gram195_run0_eq : (box18909_1_gram194_left.bind (run row18909Orientation.signs 32 0xb084b4a3b062605243a160a1a691a491a971b271b761a341403176215021a4802130a397a195619472932193b183925381436152a052653264a143a172a1a691a491a971a271a951a031403163903290a48064a9b3a8b1a7a397a19561947293219364926152a052653272a1a3914391a29172914291a9714271a95190316390a840)) = box18909_1_gram195_run0 := by decide +kernel

private def box18909_1_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram195_run0.bind (run row18909Orientation.signs 32 0xb084b4a3b062605243a160a1a691a491a971b271b761a341403176215021a4802130a397a195619472932193b183925381436152a052653264a143a172a1a691a491))).map Grid.toRows)
private def box18909_1_gram195_run32 : Option (Grid 12) := box18909_1_gram195_run32Rows.map Grid.ofRows
private theorem box18909_1_gram195_run32_eq : (box18909_1_gram195_run0.bind (run row18909Orientation.signs 32 0xb084b4a3b062605243a160a1a691a491a971b271b761a341403176215021a4802130a397a195619472932193b183925381436152a052653264a143a172a1a691a491)) = box18909_1_gram195_run32 := by decide +kernel

private def box18909_1_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram195_run32.bind (run row18909Orientation.signs 1 0xb084))).map Grid.toRows)
private def box18909_1_gram195_run64 : Option (Grid 12) := box18909_1_gram195_run64Rows.map Grid.ofRows
private theorem box18909_1_gram195_run64_eq : (box18909_1_gram195_run32.bind (run row18909Orientation.signs 1 0xb084)) = box18909_1_gram195_run64 := by decide +kernel

private theorem box18909_1_gram195_run : box18909_1_gram194_left.bind (run row18909Orientation.signs 65 0xb084b4a3b062605243a160a1a691a491a971b271b761a341403176215021a4802130a397a195619472932193b183925381436152a052653264a143a172a1a691a491a971a271a951a031403163903290a48064a9b3a8b1a7a397a19561947293219364926152a052653272a1a3914391a29172914291a9714271a95190316390a840) = box18909_1_gram195_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0xb084b4a3b062605243a160a1a691a491a971b271b761a341403176215021a4802130a397a195619472932193b183925381436152a052653264a143a172a1a691a491a971a271a951a031403163903290a48064a9b3a8b1a7a397a19561947293219364926152a052653272a1a3914391a29172914291a9714271a95190316390a840 box18909_1_gram195_run0_eq (run_from_eq row18909Orientation.signs 32 1 0xb084b4a3b062605243a160a1a691a491a971b271b761a341403176215021a4802130a397a195619472932193b183925381436152a052653264a143a172a1a691a491 box18909_1_gram195_run32_eq (box18909_1_gram195_run64_eq))

def box18909_1_gram195 : Tree 12 := .close 65 0xb084b4a3b062605243a160a1a691a491a971b271b761a341403176215021a4802130a397a195619472932193b183925381436152a052653264a143a172a1a691a491a971a271a951a031403163903290a48064a9b3a8b1a7a397a19561947293219364926152a052653272a1a3914391a29172914291a9714271a95190316390a840
private theorem box18909_1_gram195_checked : box18909_1_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram194_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram195_run (by decide +kernel)

private def box18909_1_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram194_right.bind (run row18909Orientation.signs 32 0xb0848093b073b472b0626052b7a172a190a170a160a1a6917491a971b271a2714271b76176215021984021303210b1a74296a1956194a084917421747293b183645392536152a052653272a1a491749154914391a2917291a971a9514031639021303210b3a8a397a395a19581947194219491747491439142914271a95190519031a840))).map Grid.toRows)
private def box18909_1_gram196_run0 : Option (Grid 12) := box18909_1_gram196_run0Rows.map Grid.ofRows
private theorem box18909_1_gram196_run0_eq : (box18909_1_gram194_right.bind (run row18909Orientation.signs 32 0xb0848093b073b472b0626052b7a172a190a170a160a1a6917491a971b271a2714271b76176215021984021303210b1a74296a1956194a084917421747293b183645392536152a052653272a1a491749154914391a2917291a971a9514031639021303210b3a8a397a395a19581947194219491747491439142914271a95190519031a840)) = box18909_1_gram196_run0 := by decide +kernel

private def box18909_1_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram196_run0.bind (run row18909Orientation.signs 32 0xb0848093b073b472b0626052b7a172a190a170a160a1a6917491a971b271a2714271b76176215021984021303210b1a74296a1956194a084917421747293b18364539253))).map Grid.toRows)
private def box18909_1_gram196_run32 : Option (Grid 12) := box18909_1_gram196_run32Rows.map Grid.ofRows
private theorem box18909_1_gram196_run32_eq : (box18909_1_gram196_run0.bind (run row18909Orientation.signs 32 0xb0848093b073b472b0626052b7a172a190a170a160a1a6917491a971b271a2714271b76176215021984021303210b1a74296a1956194a084917421747293b18364539253)) = box18909_1_gram196_run32 := by decide +kernel

private def box18909_1_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram196_run32.bind (run row18909Orientation.signs 2 0xb0848093))).map Grid.toRows)
private def box18909_1_gram196_run64 : Option (Grid 12) := box18909_1_gram196_run64Rows.map Grid.ofRows
private theorem box18909_1_gram196_run64_eq : (box18909_1_gram196_run32.bind (run row18909Orientation.signs 2 0xb0848093)) = box18909_1_gram196_run64 := by decide +kernel

private theorem box18909_1_gram196_run : box18909_1_gram194_right.bind (run row18909Orientation.signs 66 0xb0848093b073b472b0626052b7a172a190a170a160a1a6917491a971b271a2714271b76176215021984021303210b1a74296a1956194a084917421747293b183645392536152a052653272a1a491749154914391a2917291a971a9514031639021303210b3a8a397a395a19581947194219491747491439142914271a95190519031a840) = box18909_1_gram196_run64 :=
  run_from_eq row18909Orientation.signs 32 34 0xb0848093b073b472b0626052b7a172a190a170a160a1a6917491a971b271a2714271b76176215021984021303210b1a74296a1956194a084917421747293b183645392536152a052653272a1a491749154914391a2917291a971a9514031639021303210b3a8a397a395a19581947194219491747491439142914271a95190519031a840 box18909_1_gram196_run0_eq (run_from_eq row18909Orientation.signs 32 2 0xb0848093b073b472b0626052b7a172a190a170a160a1a6917491a971b271a2714271b76176215021984021303210b1a74296a1956194a084917421747293b18364539253 box18909_1_gram196_run32_eq (box18909_1_gram196_run64_eq))

def box18909_1_gram196 : Tree 12 := .close 66 0xb0848093b073b472b0626052b7a172a190a170a160a1a6917491a971b271a2714271b76176215021984021303210b1a74296a1956194a084917421747293b183645392536152a052653272a1a491749154914391a2917291a971a9514031639021303210b3a8a397a395a19581947194219491747491439142914271a95190519031a840
private theorem box18909_1_gram196_checked : box18909_1_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram194_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram196_run (by decide +kernel)

def box18909_1_gram194 : Tree 12 := .split 33 0xa480a071a19570a1a4917291a971a195a052a2937093a971a951a840a397a395a195a093a971a471a9517251a051a3974296a3956395a195759392537591a9519051 1 9 (122086106181295) box18909_1_gram195 box18909_1_gram196
private theorem box18909_1_gram194_checked : box18909_1_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram190_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram194_run box18909_1_gram194_left_eq box18909_1_gram194_right_eq box18909_1_gram195_checked box18909_1_gram196_checked

def box18909_1_gram190 : Tree 12 := .split 6 0xa195a971a195a971a1956593 5 9 (144838463071467) box18909_1_gram191 box18909_1_gram194
private theorem box18909_1_gram190_checked : box18909_1_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram189_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram190_run box18909_1_gram190_left_eq box18909_1_gram190_right_eq box18909_1_gram191_checked box18909_1_gram194_checked

private def box18909_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram189_right.bind (run row18909Orientation.signs 18 0x429621939253605250212130321021939253213032102193925332102193925343919031))).map Grid.toRows)
private def box18909_1_gram197_run0 : Option (Grid 12) := box18909_1_gram197_run0Rows.map Grid.ofRows
private theorem box18909_1_gram197_run0_eq : (box18909_1_gram189_right.bind (run row18909Orientation.signs 18 0x429621939253605250212130321021939253213032102193925332102193925343919031)) = box18909_1_gram197_run0 := by decide +kernel

private theorem box18909_1_gram197_run : box18909_1_gram189_right.bind (run row18909Orientation.signs 18 0x429621939253605250212130321021939253213032102193925332102193925343919031) = box18909_1_gram197_run0 :=
  box18909_1_gram197_run0_eq

private def box18909_1_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram197_run0 0 0 5 9 (144838463071467) false).map Grid.toRows)
private def box18909_1_gram197_left : Option (Grid 12) := box18909_1_gram197_leftRows.map Grid.ofRows
private theorem box18909_1_gram197_left_eq : splitChild? row18909Orientation.signs box18909_1_gram197_run0 0 0 5 9 (144838463071467) false = box18909_1_gram197_left := by decide +kernel

private def box18909_1_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram197_run0 0 0 5 9 (144838463071467) true).map Grid.toRows)
private def box18909_1_gram197_right : Option (Grid 12) := box18909_1_gram197_rightRows.map Grid.ofRows
private theorem box18909_1_gram197_right_eq : splitChild? row18909Orientation.signs box18909_1_gram197_run0 0 0 5 9 (144838463071467) true = box18909_1_gram197_right := by decide +kernel

private def box18909_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram197_left.bind (run row18909Orientation.signs 24 0x934143212130321042962194925364924231213032104296219492536492213032104296219392536492423121303210))).map Grid.toRows)
private def box18909_1_gram198_run0 : Option (Grid 12) := box18909_1_gram198_run0Rows.map Grid.ofRows
private theorem box18909_1_gram198_run0_eq : (box18909_1_gram197_left.bind (run row18909Orientation.signs 24 0x934143212130321042962194925364924231213032104296219492536492213032104296219392536492423121303210)) = box18909_1_gram198_run0 := by decide +kernel

private theorem box18909_1_gram198_run : box18909_1_gram197_left.bind (run row18909Orientation.signs 24 0x934143212130321042962194925364924231213032104296219492536492213032104296219392536492423121303210) = box18909_1_gram198_run0 :=
  box18909_1_gram198_run0_eq

def box18909_1_gram198 : Tree 12 := .close 24 0x934143212130321042962194925364924231213032104296219492536492213032104296219392536492423121303210
private theorem box18909_1_gram198_checked : box18909_1_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram197_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram198_run (by decide +kernel)

private def box18909_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram197_right.bind (run row18909Orientation.signs 32 0x632121306310321061946094219392536152605265326391645190516051502163902130321061946593219392536492615260529051423150216390213032104296659321939253605254915021639021303210))).map Grid.toRows)
private def box18909_1_gram199_run0 : Option (Grid 12) := box18909_1_gram199_run0Rows.map Grid.ofRows
private theorem box18909_1_gram199_run0_eq : (box18909_1_gram197_right.bind (run row18909Orientation.signs 32 0x632121306310321061946094219392536152605265326391645190516051502163902130321061946593219392536492615260529051423150216390213032104296659321939253605254915021639021303210)) = box18909_1_gram199_run0 := by decide +kernel

private def box18909_1_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram199_run0.bind (run row18909Orientation.signs 10 0x6321213063103210619460942193925361526052))).map Grid.toRows)
private def box18909_1_gram199_run32 : Option (Grid 12) := box18909_1_gram199_run32Rows.map Grid.ofRows
private theorem box18909_1_gram199_run32_eq : (box18909_1_gram199_run0.bind (run row18909Orientation.signs 10 0x6321213063103210619460942193925361526052)) = box18909_1_gram199_run32 := by decide +kernel

private theorem box18909_1_gram199_run : box18909_1_gram197_right.bind (run row18909Orientation.signs 42 0x632121306310321061946094219392536152605265326391645190516051502163902130321061946593219392536492615260529051423150216390213032104296659321939253605254915021639021303210) = box18909_1_gram199_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x632121306310321061946094219392536152605265326391645190516051502163902130321061946593219392536492615260529051423150216390213032104296659321939253605254915021639021303210 box18909_1_gram199_run0_eq (box18909_1_gram199_run32_eq)

def box18909_1_gram199 : Tree 12 := .close 42 0x632121306310321061946094219392536152605265326391645190516051502163902130321061946593219392536492615260529051423150216390213032104296659321939253605254915021639021303210
private theorem box18909_1_gram199_checked : box18909_1_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram197_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram199_run (by decide +kernel)

def box18909_1_gram197 : Tree 12 := .split 18 0x429621939253605250212130321021939253213032102193925332102193925343919031 5 9 (144838463071467) box18909_1_gram198 box18909_1_gram199
private theorem box18909_1_gram197_checked : box18909_1_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram189_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram197_run box18909_1_gram197_left_eq box18909_1_gram197_right_eq box18909_1_gram198_checked box18909_1_gram199_checked

def box18909_1_gram189 : Tree 12 := .split 11 0x91747491917474914371435190517194917474915491 3 9 (-38411486819983) box18909_1_gram190 box18909_1_gram197
private theorem box18909_1_gram189_checked : box18909_1_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram185_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram189_run box18909_1_gram189_left_eq box18909_1_gram189_right_eq box18909_1_gram190_checked box18909_1_gram197_checked

def box18909_1_gram185 : Tree 12 := .split 2 0x42515491 1 9 (109096918923943) box18909_1_gram186 box18909_1_gram189
private theorem box18909_1_gram185_checked : box18909_1_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram184_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram185_run box18909_1_gram185_left_eq box18909_1_gram185_right_eq box18909_1_gram186_checked box18909_1_gram189_checked

private def box18909_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram184_right.bind (run row18909Orientation.signs 4 0x6152659242969253))).map Grid.toRows)
private def box18909_1_gram200_run0 : Option (Grid 12) := box18909_1_gram200_run0Rows.map Grid.ofRows
private theorem box18909_1_gram200_run0_eq : (box18909_1_gram184_right.bind (run row18909Orientation.signs 4 0x6152659242969253)) = box18909_1_gram200_run0 := by decide +kernel

private theorem box18909_1_gram200_run : box18909_1_gram184_right.bind (run row18909Orientation.signs 4 0x6152659242969253) = box18909_1_gram200_run0 :=
  box18909_1_gram200_run0_eq

private def box18909_1_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram200_run0 0 0 1 9 (109096918923943) false).map Grid.toRows)
private def box18909_1_gram200_left : Option (Grid 12) := box18909_1_gram200_leftRows.map Grid.ofRows
private theorem box18909_1_gram200_left_eq : splitChild? row18909Orientation.signs box18909_1_gram200_run0 0 0 1 9 (109096918923943) false = box18909_1_gram200_left := by decide +kernel

private def box18909_1_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram200_run0 0 0 1 9 (109096918923943) true).map Grid.toRows)
private def box18909_1_gram200_right : Option (Grid 12) := box18909_1_gram200_rightRows.map Grid.ofRows
private theorem box18909_1_gram200_right_eq : splitChild? row18909Orientation.signs box18909_1_gram200_run0 0 0 1 9 (109096918923943) true = box18909_1_gram200_right := by decide +kernel

private def box18909_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram200_left.bind (run row18909Orientation.signs 10 0x9532329192519231932121303210219392533291))).map Grid.toRows)
private def box18909_1_gram201_run0 : Option (Grid 12) := box18909_1_gram201_run0Rows.map Grid.ofRows
private theorem box18909_1_gram201_run0_eq : (box18909_1_gram200_left.bind (run row18909Orientation.signs 10 0x9532329192519231932121303210219392533291)) = box18909_1_gram201_run0 := by decide +kernel

private theorem box18909_1_gram201_run : box18909_1_gram200_left.bind (run row18909Orientation.signs 10 0x9532329192519231932121303210219392533291) = box18909_1_gram201_run0 :=
  box18909_1_gram201_run0_eq

def box18909_1_gram201 : Tree 12 := .close 10 0x9532329192519231932121303210219392533291
private theorem box18909_1_gram201_checked : box18909_1_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram200_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram201_run (by decide +kernel)

private def box18909_1_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram200_right.bind (run row18909Orientation.signs 32 0x2153536263212130321021535362632121306320612032106194219464516051502121303210429661949253605254916451502121303210619421949174649274915491429142517194917474915491))).map Grid.toRows)
private def box18909_1_gram202_run0 : Option (Grid 12) := box18909_1_gram202_run0Rows.map Grid.ofRows
private theorem box18909_1_gram202_run0_eq : (box18909_1_gram200_right.bind (run row18909Orientation.signs 32 0x2153536263212130321021535362632121306320612032106194219464516051502121303210429661949253605254916451502121303210619421949174649274915491429142517194917474915491)) = box18909_1_gram202_run0 := by decide +kernel

private def box18909_1_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram202_run0.bind (run row18909Orientation.signs 8 0x21535362632121303210215353626321))).map Grid.toRows)
private def box18909_1_gram202_run32 : Option (Grid 12) := box18909_1_gram202_run32Rows.map Grid.ofRows
private theorem box18909_1_gram202_run32_eq : (box18909_1_gram202_run0.bind (run row18909Orientation.signs 8 0x21535362632121303210215353626321)) = box18909_1_gram202_run32 := by decide +kernel

private theorem box18909_1_gram202_run : box18909_1_gram200_right.bind (run row18909Orientation.signs 40 0x2153536263212130321021535362632121306320612032106194219464516051502121303210429661949253605254916451502121303210619421949174649274915491429142517194917474915491) = box18909_1_gram202_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x2153536263212130321021535362632121306320612032106194219464516051502121303210429661949253605254916451502121303210619421949174649274915491429142517194917474915491 box18909_1_gram202_run0_eq (box18909_1_gram202_run32_eq)

def box18909_1_gram202 : Tree 12 := .close 40 0x2153536263212130321021535362632121306320612032106194219464516051502121303210429661949253605254916451502121303210619421949174649274915491429142517194917474915491
private theorem box18909_1_gram202_checked : box18909_1_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram200_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram202_run (by decide +kernel)

def box18909_1_gram200 : Tree 12 := .split 4 0x6152659242969253 1 9 (109096918923943) box18909_1_gram201 box18909_1_gram202
private theorem box18909_1_gram200_checked : box18909_1_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram184_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram200_run box18909_1_gram200_left_eq box18909_1_gram200_right_eq box18909_1_gram201_checked box18909_1_gram202_checked

def box18909_1_gram184 : Tree 12 := .split 0 0x0 5 9 (163170111533919) box18909_1_gram185 box18909_1_gram200
theorem box18909_1_gram184_checked : box18909_1_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram168_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram184_run box18909_1_gram184_left_eq box18909_1_gram184_right_eq box18909_1_gram185_checked box18909_1_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
