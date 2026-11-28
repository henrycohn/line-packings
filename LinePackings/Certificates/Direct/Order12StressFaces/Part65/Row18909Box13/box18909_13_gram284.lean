module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_13_gram284_run : box18909_13_gram283_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram283_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram283_left

private def box18909_13_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram283_left 0 0 1 9 (111090013765070) false).map Grid.toRows)
private def box18909_13_gram284_left : Option (Grid 12) := box18909_13_gram284_leftRows.map Grid.ofRows
private theorem box18909_13_gram284_left_eq : splitChild? row18909Orientation.signs box18909_13_gram283_left 0 0 1 9 (111090013765070) false = box18909_13_gram284_left := by decide +kernel

private def box18909_13_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram283_left 0 0 1 9 (111090013765070) true).map Grid.toRows)
private def box18909_13_gram284_right : Option (Grid 12) := box18909_13_gram284_rightRows.map Grid.ofRows
private theorem box18909_13_gram284_right_eq : splitChild? row18909Orientation.signs box18909_13_gram283_left 0 0 1 9 (111090013765070) true = box18909_13_gram284_right := by decide +kernel

private def box18909_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram284_left.bind (run row18909Orientation.signs 4 0x4351619454919051))).map Grid.toRows)
private def box18909_13_gram285_run0 : Option (Grid 12) := box18909_13_gram285_run0Rows.map Grid.ofRows
private theorem box18909_13_gram285_run0_eq : (box18909_13_gram284_left.bind (run row18909Orientation.signs 4 0x4351619454919051)) = box18909_13_gram285_run0 := by decide +kernel

private theorem box18909_13_gram285_run : box18909_13_gram284_left.bind (run row18909Orientation.signs 4 0x4351619454919051) = box18909_13_gram285_run0 :=
  box18909_13_gram285_run0_eq

private def box18909_13_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram285_run0 0 0 3 9 (-50342003818984) false).map Grid.toRows)
private def box18909_13_gram285_left : Option (Grid 12) := box18909_13_gram285_leftRows.map Grid.ofRows
private theorem box18909_13_gram285_left_eq : splitChild? row18909Orientation.signs box18909_13_gram285_run0 0 0 3 9 (-50342003818984) false = box18909_13_gram285_left := by decide +kernel

private def box18909_13_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram285_run0 0 0 3 9 (-50342003818984) true).map Grid.toRows)
private def box18909_13_gram285_right : Option (Grid 12) := box18909_13_gram285_rightRows.map Grid.ofRows
private theorem box18909_13_gram285_right_eq : splitChild? row18909Orientation.signs box18909_13_gram285_run0 0 0 3 9 (-50342003818984) true = box18909_13_gram285_right := by decide +kernel

private def box18909_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram285_left.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_13_gram286_run0 : Option (Grid 12) := box18909_13_gram286_run0Rows.map Grid.ofRows
private theorem box18909_13_gram286_run0_eq : (box18909_13_gram285_left.bind (run row18909Orientation.signs 1 0x6390)) = box18909_13_gram286_run0 := by decide +kernel

private theorem box18909_13_gram286_run : box18909_13_gram285_left.bind (run row18909Orientation.signs 1 0x6390) = box18909_13_gram286_run0 :=
  box18909_13_gram286_run0_eq

private def box18909_13_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram286_run0 0 0 5 9 (85414504669205) false).map Grid.toRows)
private def box18909_13_gram286_left : Option (Grid 12) := box18909_13_gram286_leftRows.map Grid.ofRows
private theorem box18909_13_gram286_left_eq : splitChild? row18909Orientation.signs box18909_13_gram286_run0 0 0 5 9 (85414504669205) false = box18909_13_gram286_left := by decide +kernel

private def box18909_13_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram286_run0 0 0 5 9 (85414504669205) true).map Grid.toRows)
private def box18909_13_gram286_right : Option (Grid 12) := box18909_13_gram286_rightRows.map Grid.ofRows
private theorem box18909_13_gram286_right_eq : splitChild? row18909Orientation.signs box18909_13_gram286_run0 0 0 5 9 (85414504669205) true = box18909_13_gram286_right := by decide +kernel

private def box18909_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram286_left.bind (run row18909Orientation.signs 12 0x659363902130321021536092925332105093215353919051))).map Grid.toRows)
private def box18909_13_gram287_run0 : Option (Grid 12) := box18909_13_gram287_run0Rows.map Grid.ofRows
private theorem box18909_13_gram287_run0_eq : (box18909_13_gram286_left.bind (run row18909Orientation.signs 12 0x659363902130321021536092925332105093215353919051)) = box18909_13_gram287_run0 := by decide +kernel

private theorem box18909_13_gram287_run : box18909_13_gram286_left.bind (run row18909Orientation.signs 12 0x659363902130321021536092925332105093215353919051) = box18909_13_gram287_run0 :=
  box18909_13_gram287_run0_eq

private def box18909_13_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram287_run0 0 0 1 9 (98348840980548) false).map Grid.toRows)
private def box18909_13_gram287_left : Option (Grid 12) := box18909_13_gram287_leftRows.map Grid.ofRows
private theorem box18909_13_gram287_left_eq : splitChild? row18909Orientation.signs box18909_13_gram287_run0 0 0 1 9 (98348840980548) false = box18909_13_gram287_left := by decide +kernel

private def box18909_13_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram287_run0 0 0 1 9 (98348840980548) true).map Grid.toRows)
private def box18909_13_gram287_right : Option (Grid 12) := box18909_13_gram287_rightRows.map Grid.ofRows
private theorem box18909_13_gram287_right_eq : splitChild? row18909Orientation.signs box18909_13_gram287_run0 0 0 1 9 (98348840980548) true = box18909_13_gram287_right := by decide +kernel

private def box18909_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram287_left.bind (run row18909Orientation.signs 21 0x312021966195659461946453925363926152653263916390329061946493925360925491539143919051))).map Grid.toRows)
private def box18909_13_gram288_run0 : Option (Grid 12) := box18909_13_gram288_run0Rows.map Grid.ofRows
private theorem box18909_13_gram288_run0_eq : (box18909_13_gram287_left.bind (run row18909Orientation.signs 21 0x312021966195659461946453925363926152653263916390329061946493925360925491539143919051)) = box18909_13_gram288_run0 := by decide +kernel

private theorem box18909_13_gram288_run : box18909_13_gram287_left.bind (run row18909Orientation.signs 21 0x312021966195659461946453925363926152653263916390329061946493925360925491539143919051) = box18909_13_gram288_run0 :=
  box18909_13_gram288_run0_eq

def box18909_13_gram288 : Tree 12 := .close 21 0x312021966195659461946453925363926152653263916390329061946493925360925491539143919051
private theorem box18909_13_gram288_checked : box18909_13_gram288.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram287_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram288_run (by decide +kernel)

private def box18909_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram287_right.bind (run row18909Orientation.signs 13 0x5042503140314296645392534253653254916391539143913210))).map Grid.toRows)
private def box18909_13_gram289_run0 : Option (Grid 12) := box18909_13_gram289_run0Rows.map Grid.ofRows
private theorem box18909_13_gram289_run0_eq : (box18909_13_gram287_right.bind (run row18909Orientation.signs 13 0x5042503140314296645392534253653254916391539143913210)) = box18909_13_gram289_run0 := by decide +kernel

private theorem box18909_13_gram289_run : box18909_13_gram287_right.bind (run row18909Orientation.signs 13 0x5042503140314296645392534253653254916391539143913210) = box18909_13_gram289_run0 :=
  box18909_13_gram289_run0_eq

def box18909_13_gram289 : Tree 12 := .close 13 0x5042503140314296645392534253653254916391539143913210
private theorem box18909_13_gram289_checked : box18909_13_gram289.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram287_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram289_run (by decide +kernel)

def box18909_13_gram287 : Tree 12 := .split 12 0x659363902130321021536092925332105093215353919051 1 9 (98348840980548) box18909_13_gram288 box18909_13_gram289
private theorem box18909_13_gram287_checked : box18909_13_gram287.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram286_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram287_run box18909_13_gram287_left_eq box18909_13_gram287_right_eq box18909_13_gram288_checked box18909_13_gram289_checked

private def box18909_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram286_right.bind (run row18909Orientation.signs 2 0x63956593))).map Grid.toRows)
private def box18909_13_gram290_run0 : Option (Grid 12) := box18909_13_gram290_run0Rows.map Grid.ofRows
private theorem box18909_13_gram290_run0_eq : (box18909_13_gram286_right.bind (run row18909Orientation.signs 2 0x63956593)) = box18909_13_gram290_run0 := by decide +kernel

private theorem box18909_13_gram290_run : box18909_13_gram286_right.bind (run row18909Orientation.signs 2 0x63956593) = box18909_13_gram290_run0 :=
  box18909_13_gram290_run0_eq

private def box18909_13_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram290_run0 0 0 1 9 (98348840980548) false).map Grid.toRows)
private def box18909_13_gram290_left : Option (Grid 12) := box18909_13_gram290_leftRows.map Grid.ofRows
private theorem box18909_13_gram290_left_eq : splitChild? row18909Orientation.signs box18909_13_gram290_run0 0 0 1 9 (98348840980548) false = box18909_13_gram290_left := by decide +kernel

private def box18909_13_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram290_run0 0 0 1 9 (98348840980548) true).map Grid.toRows)
private def box18909_13_gram290_right : Option (Grid 12) := box18909_13_gram290_rightRows.map Grid.ofRows
private theorem box18909_13_gram290_right_eq : splitChild? row18909Orientation.signs box18909_13_gram290_run0 0 0 1 9 (98348840980548) true = box18909_13_gram290_right := by decide +kernel

private def box18909_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram290_left.bind (run row18909Orientation.signs 32 0x60525042659142316031403163215021213032104296219663956195619464539253615265326391639032902130619464539253605265326391905150316390329061946453925360526532905153415021639032902130321063959253215354915391439190519031))).map Grid.toRows)
private def box18909_13_gram291_run0 : Option (Grid 12) := box18909_13_gram291_run0Rows.map Grid.ofRows
private theorem box18909_13_gram291_run0_eq : (box18909_13_gram290_left.bind (run row18909Orientation.signs 32 0x60525042659142316031403163215021213032104296219663956195619464539253615265326391639032902130619464539253605265326391905150316390329061946453925360526532905153415021639032902130321063959253215354915391439190519031)) = box18909_13_gram291_run0 := by decide +kernel

private def box18909_13_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram291_run0.bind (run row18909Orientation.signs 21 0x605250426591423160314031632150212130321042962196639561956194645392536152653263916390))).map Grid.toRows)
private def box18909_13_gram291_run32 : Option (Grid 12) := box18909_13_gram291_run32Rows.map Grid.ofRows
private theorem box18909_13_gram291_run32_eq : (box18909_13_gram291_run0.bind (run row18909Orientation.signs 21 0x605250426591423160314031632150212130321042962196639561956194645392536152653263916390)) = box18909_13_gram291_run32 := by decide +kernel

private theorem box18909_13_gram291_run : box18909_13_gram290_left.bind (run row18909Orientation.signs 53 0x60525042659142316031403163215021213032104296219663956195619464539253615265326391639032902130619464539253605265326391905150316390329061946453925360526532905153415021639032902130321063959253215354915391439190519031) = box18909_13_gram291_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x60525042659142316031403163215021213032104296219663956195619464539253615265326391639032902130619464539253605265326391905150316390329061946453925360526532905153415021639032902130321063959253215354915391439190519031 box18909_13_gram291_run0_eq (box18909_13_gram291_run32_eq)

def box18909_13_gram291 : Tree 12 := .close 53 0x60525042659142316031403163215021213032104296219663956195619464539253615265326391639032902130619464539253605265326391905150316390329061946453925360526532905153415021639032902130321063959253215354915391439190519031
private theorem box18909_13_gram291_checked : box18909_13_gram291.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram290_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram291_run (by decide +kernel)

private def box18909_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram290_right.bind (run row18909Orientation.signs 32 0x216565946194219492636453925363926152653263916390329092402130429661946453925342536052653263919051503140316390329061946453925365325491539143919051))).map Grid.toRows)
private def box18909_13_gram292_run0 : Option (Grid 12) := box18909_13_gram292_run0Rows.map Grid.ofRows
private theorem box18909_13_gram292_run0_eq : (box18909_13_gram290_right.bind (run row18909Orientation.signs 32 0x216565946194219492636453925363926152653263916390329092402130429661946453925342536052653263919051503140316390329061946453925365325491539143919051)) = box18909_13_gram292_run0 := by decide +kernel

private def box18909_13_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram292_run0.bind (run row18909Orientation.signs 4 0x2165659461942194))).map Grid.toRows)
private def box18909_13_gram292_run32 : Option (Grid 12) := box18909_13_gram292_run32Rows.map Grid.ofRows
private theorem box18909_13_gram292_run32_eq : (box18909_13_gram292_run0.bind (run row18909Orientation.signs 4 0x2165659461942194)) = box18909_13_gram292_run32 := by decide +kernel

private theorem box18909_13_gram292_run : box18909_13_gram290_right.bind (run row18909Orientation.signs 36 0x216565946194219492636453925363926152653263916390329092402130429661946453925342536052653263919051503140316390329061946453925365325491539143919051) = box18909_13_gram292_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x216565946194219492636453925363926152653263916390329092402130429661946453925342536052653263919051503140316390329061946453925365325491539143919051 box18909_13_gram292_run0_eq (box18909_13_gram292_run32_eq)

def box18909_13_gram292 : Tree 12 := .close 36 0x216565946194219492636453925363926152653263916390329092402130429661946453925342536052653263919051503140316390329061946453925365325491539143919051
private theorem box18909_13_gram292_checked : box18909_13_gram292.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram290_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram292_run (by decide +kernel)

def box18909_13_gram290 : Tree 12 := .split 2 0x63956593 1 9 (98348840980548) box18909_13_gram291 box18909_13_gram292
private theorem box18909_13_gram290_checked : box18909_13_gram290.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram286_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram290_run box18909_13_gram290_left_eq box18909_13_gram290_right_eq box18909_13_gram291_checked box18909_13_gram292_checked

def box18909_13_gram286 : Tree 12 := .split 1 0x6390 5 9 (85414504669205) box18909_13_gram287 box18909_13_gram290
private theorem box18909_13_gram286_checked : box18909_13_gram286.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram285_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram286_run box18909_13_gram286_left_eq box18909_13_gram286_right_eq box18909_13_gram287_checked box18909_13_gram290_checked

private def box18909_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram285_right.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_13_gram293_run0 : Option (Grid 12) := box18909_13_gram293_run0Rows.map Grid.ofRows
private theorem box18909_13_gram293_run0_eq : (box18909_13_gram285_right.bind (run row18909Orientation.signs 1 0x4391)) = box18909_13_gram293_run0 := by decide +kernel

private theorem box18909_13_gram293_run : box18909_13_gram285_right.bind (run row18909Orientation.signs 1 0x4391) = box18909_13_gram293_run0 :=
  box18909_13_gram293_run0_eq

private def box18909_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram293_run0 0 0 5 9 (85414504669205) false).map Grid.toRows)
private def box18909_13_gram293_left : Option (Grid 12) := box18909_13_gram293_leftRows.map Grid.ofRows
private theorem box18909_13_gram293_left_eq : splitChild? row18909Orientation.signs box18909_13_gram293_run0 0 0 5 9 (85414504669205) false = box18909_13_gram293_left := by decide +kernel

private def box18909_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram293_run0 0 0 5 9 (85414504669205) true).map Grid.toRows)
private def box18909_13_gram293_right : Option (Grid 12) := box18909_13_gram293_rightRows.map Grid.ofRows
private theorem box18909_13_gram293_right_eq : splitChild? row18909Orientation.signs box18909_13_gram293_run0 0 0 5 9 (85414504669205) true = box18909_13_gram293_right := by decide +kernel

private def box18909_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram293_left.bind (run row18909Orientation.signs 9 0x619465936493619363926390609292539051))).map Grid.toRows)
private def box18909_13_gram294_run0 : Option (Grid 12) := box18909_13_gram294_run0Rows.map Grid.ofRows
private theorem box18909_13_gram294_run0_eq : (box18909_13_gram293_left.bind (run row18909Orientation.signs 9 0x619465936493619363926390609292539051)) = box18909_13_gram294_run0 := by decide +kernel

private theorem box18909_13_gram294_run : box18909_13_gram293_left.bind (run row18909Orientation.signs 9 0x619465936493619363926390609292539051) = box18909_13_gram294_run0 :=
  box18909_13_gram294_run0_eq

private def box18909_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram294_run0 0 0 1 9 (98348840980548) false).map Grid.toRows)
private def box18909_13_gram294_left : Option (Grid 12) := box18909_13_gram294_leftRows.map Grid.ofRows
private theorem box18909_13_gram294_left_eq : splitChild? row18909Orientation.signs box18909_13_gram294_run0 0 0 1 9 (98348840980548) false = box18909_13_gram294_left := by decide +kernel

private def box18909_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram294_run0 0 0 1 9 (98348840980548) true).map Grid.toRows)
private def box18909_13_gram294_right : Option (Grid 12) := box18909_13_gram294_rightRows.map Grid.ofRows
private theorem box18909_13_gram294_right_eq : splitChild? row18909Orientation.signs box18909_13_gram294_run0 0 0 1 9 (98348840980548) true = box18909_13_gram294_right := by decide +kernel

private def box18909_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram294_left.bind (run row18909Orientation.signs 19 0x2196619565946194926364539253653263912130321021966194645365325491639153914391))).map Grid.toRows)
private def box18909_13_gram295_run0 : Option (Grid 12) := box18909_13_gram295_run0Rows.map Grid.ofRows
private theorem box18909_13_gram295_run0_eq : (box18909_13_gram294_left.bind (run row18909Orientation.signs 19 0x2196619565946194926364539253653263912130321021966194645365325491639153914391)) = box18909_13_gram295_run0 := by decide +kernel

private theorem box18909_13_gram295_run : box18909_13_gram294_left.bind (run row18909Orientation.signs 19 0x2196619565946194926364539253653263912130321021966194645365325491639153914391) = box18909_13_gram295_run0 :=
  box18909_13_gram295_run0_eq

def box18909_13_gram295 : Tree 12 := .close 19 0x2196619565946194926364539253653263912130321021966194645365325491639153914391
private theorem box18909_13_gram295_checked : box18909_13_gram295.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram294_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram295_run (by decide +kernel)

private def box18909_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram294_right.bind (run row18909Orientation.signs 14 0x43212130321042962196619461936453925365325491639153914391))).map Grid.toRows)
private def box18909_13_gram296_run0 : Option (Grid 12) := box18909_13_gram296_run0Rows.map Grid.ofRows
private theorem box18909_13_gram296_run0_eq : (box18909_13_gram294_right.bind (run row18909Orientation.signs 14 0x43212130321042962196619461936453925365325491639153914391)) = box18909_13_gram296_run0 := by decide +kernel

private theorem box18909_13_gram296_run : box18909_13_gram294_right.bind (run row18909Orientation.signs 14 0x43212130321042962196619461936453925365325491639153914391) = box18909_13_gram296_run0 :=
  box18909_13_gram296_run0_eq

def box18909_13_gram296 : Tree 12 := .close 14 0x43212130321042962196619461936453925365325491639153914391
private theorem box18909_13_gram296_checked : box18909_13_gram296.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram294_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram296_run (by decide +kernel)

def box18909_13_gram294 : Tree 12 := .split 9 0x619465936493619363926390609292539051 1 9 (98348840980548) box18909_13_gram295 box18909_13_gram296
private theorem box18909_13_gram294_checked : box18909_13_gram294.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram293_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram294_run box18909_13_gram294_left_eq box18909_13_gram294_right_eq box18909_13_gram295_checked box18909_13_gram296_checked

private def box18909_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram293_right.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_13_gram297_run0 : Option (Grid 12) := box18909_13_gram297_run0Rows.map Grid.ofRows
private theorem box18909_13_gram297_run0_eq : (box18909_13_gram293_right.bind (run row18909Orientation.signs 1 0x9253)) = box18909_13_gram297_run0 := by decide +kernel

private theorem box18909_13_gram297_run : box18909_13_gram293_right.bind (run row18909Orientation.signs 1 0x9253) = box18909_13_gram297_run0 :=
  box18909_13_gram297_run0_eq

private def box18909_13_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram297_run0 0 0 1 9 (98348840980548) false).map Grid.toRows)
private def box18909_13_gram297_left : Option (Grid 12) := box18909_13_gram297_leftRows.map Grid.ofRows
private theorem box18909_13_gram297_left_eq : splitChild? row18909Orientation.signs box18909_13_gram297_run0 0 0 1 9 (98348840980548) false = box18909_13_gram297_left := by decide +kernel

private def box18909_13_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram297_run0 0 0 1 9 (98348840980548) true).map Grid.toRows)
private def box18909_13_gram297_right : Option (Grid 12) := box18909_13_gram297_rightRows.map Grid.ofRows
private theorem box18909_13_gram297_right_eq : splitChild? row18909Orientation.signs box18909_13_gram297_run0 0 0 1 9 (98348840980548) true = box18909_13_gram297_right := by decide +kernel

private def box18909_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram297_left.bind (run row18909Orientation.signs 22 0x4296645392536392653263914231213032106194659364939253215363902130321021535491539143919031))).map Grid.toRows)
private def box18909_13_gram298_run0 : Option (Grid 12) := box18909_13_gram298_run0Rows.map Grid.ofRows
private theorem box18909_13_gram298_run0_eq : (box18909_13_gram297_left.bind (run row18909Orientation.signs 22 0x4296645392536392653263914231213032106194659364939253215363902130321021535491539143919031)) = box18909_13_gram298_run0 := by decide +kernel

private theorem box18909_13_gram298_run : box18909_13_gram297_left.bind (run row18909Orientation.signs 22 0x4296645392536392653263914231213032106194659364939253215363902130321021535491539143919031) = box18909_13_gram298_run0 :=
  box18909_13_gram298_run0_eq

def box18909_13_gram298 : Tree 12 := .close 22 0x4296645392536392653263914231213032106194659364939253215363902130321021535491539143919031
private theorem box18909_13_gram298_checked : box18909_13_gram298.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram297_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram298_run (by decide +kernel)

private def box18909_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram297_right.bind (run row18909Orientation.signs 32 0x3120219661956594619492636453639261526532639132909240429661946453925365326391423163903290619465936493609290515041403163909253609254915391439190519031))).map Grid.toRows)
private def box18909_13_gram299_run0 : Option (Grid 12) := box18909_13_gram299_run0Rows.map Grid.ofRows
private theorem box18909_13_gram299_run0_eq : (box18909_13_gram297_right.bind (run row18909Orientation.signs 32 0x3120219661956594619492636453639261526532639132909240429661946453925365326391423163903290619465936493609290515041403163909253609254915391439190519031)) = box18909_13_gram299_run0 := by decide +kernel

private def box18909_13_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram299_run0.bind (run row18909Orientation.signs 5 0x31202196619565946194))).map Grid.toRows)
private def box18909_13_gram299_run32 : Option (Grid 12) := box18909_13_gram299_run32Rows.map Grid.ofRows
private theorem box18909_13_gram299_run32_eq : (box18909_13_gram299_run0.bind (run row18909Orientation.signs 5 0x31202196619565946194)) = box18909_13_gram299_run32 := by decide +kernel

private theorem box18909_13_gram299_run : box18909_13_gram297_right.bind (run row18909Orientation.signs 37 0x3120219661956594619492636453639261526532639132909240429661946453925365326391423163903290619465936493609290515041403163909253609254915391439190519031) = box18909_13_gram299_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x3120219661956594619492636453639261526532639132909240429661946453925365326391423163903290619465936493609290515041403163909253609254915391439190519031 box18909_13_gram299_run0_eq (box18909_13_gram299_run32_eq)

def box18909_13_gram299 : Tree 12 := .close 37 0x3120219661956594619492636453639261526532639132909240429661946453925365326391423163903290619465936493609290515041403163909253609254915391439190519031
private theorem box18909_13_gram299_checked : box18909_13_gram299.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram297_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram299_run (by decide +kernel)

def box18909_13_gram297 : Tree 12 := .split 1 0x9253 1 9 (98348840980548) box18909_13_gram298 box18909_13_gram299
private theorem box18909_13_gram297_checked : box18909_13_gram297.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram293_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram297_run box18909_13_gram297_left_eq box18909_13_gram297_right_eq box18909_13_gram298_checked box18909_13_gram299_checked

def box18909_13_gram293 : Tree 12 := .split 1 0x4391 5 9 (85414504669205) box18909_13_gram294 box18909_13_gram297
private theorem box18909_13_gram293_checked : box18909_13_gram293.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram285_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram293_run box18909_13_gram293_left_eq box18909_13_gram293_right_eq box18909_13_gram294_checked box18909_13_gram297_checked

def box18909_13_gram285 : Tree 12 := .split 4 0x4351619454919051 3 9 (-50342003818984) box18909_13_gram286 box18909_13_gram293
private theorem box18909_13_gram285_checked : box18909_13_gram285.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram284_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram285_run box18909_13_gram285_left_eq box18909_13_gram285_right_eq box18909_13_gram286_checked box18909_13_gram293_checked

private def box18909_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram284_right.bind (run row18909Orientation.signs 32 0x916561526532659163916194645361526532639161946453653263913210619491746593215374916390213032106498935190518690984021303210917421536052749150314031659353919351435190516390213032109174215374915491539121303210917421537491539193512130321091742153749153919174749143719051984171948193))).map Grid.toRows)
private def box18909_13_gram300_run0 : Option (Grid 12) := box18909_13_gram300_run0Rows.map Grid.ofRows
private theorem box18909_13_gram300_run0_eq : (box18909_13_gram284_right.bind (run row18909Orientation.signs 32 0x916561526532659163916194645361526532639161946453653263913210619491746593215374916390213032106498935190518690984021303210917421536052749150314031659353919351435190516390213032109174215374915491539121303210917421537491539193512130321091742153749153919174749143719051984171948193)) = box18909_13_gram300_run0 := by decide +kernel

private def box18909_13_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram300_run0.bind (run row18909Orientation.signs 32 0x9165615265326591639161946453615265326391619464536532639132106194917465932153749163902130321064989351905186909840213032109174215360527491503140316593))).map Grid.toRows)
private def box18909_13_gram300_run32 : Option (Grid 12) := box18909_13_gram300_run32Rows.map Grid.ofRows
private theorem box18909_13_gram300_run32_eq : (box18909_13_gram300_run0.bind (run row18909Orientation.signs 32 0x9165615265326591639161946453615265326391619464536532639132106194917465932153749163902130321064989351905186909840213032109174215360527491503140316593)) = box18909_13_gram300_run32 := by decide +kernel

private def box18909_13_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram300_run32.bind (run row18909Orientation.signs 5 0x91656152653265916391))).map Grid.toRows)
private def box18909_13_gram300_run64 : Option (Grid 12) := box18909_13_gram300_run64Rows.map Grid.ofRows
private theorem box18909_13_gram300_run64_eq : (box18909_13_gram300_run32.bind (run row18909Orientation.signs 5 0x91656152653265916391)) = box18909_13_gram300_run64 := by decide +kernel

private theorem box18909_13_gram300_run : box18909_13_gram284_right.bind (run row18909Orientation.signs 69 0x916561526532659163916194645361526532639161946453653263913210619491746593215374916390213032106498935190518690984021303210917421536052749150314031659353919351435190516390213032109174215374915491539121303210917421537491539193512130321091742153749153919174749143719051984171948193) = box18909_13_gram300_run64 :=
  run_from_eq row18909Orientation.signs 32 37 0x916561526532659163916194645361526532639161946453653263913210619491746593215374916390213032106498935190518690984021303210917421536052749150314031659353919351435190516390213032109174215374915491539121303210917421537491539193512130321091742153749153919174749143719051984171948193 box18909_13_gram300_run0_eq (run_from_eq row18909Orientation.signs 32 5 0x9165615265326591639161946453615265326391619464536532639132106194917465932153749163902130321064989351905186909840213032109174215360527491503140316593 box18909_13_gram300_run32_eq (box18909_13_gram300_run64_eq))

def box18909_13_gram300 : Tree 12 := .close 69 0x916561526532659163916194645361526532639161946453653263913210619491746593215374916390213032106498935190518690984021303210917421536052749150314031659353919351435190516390213032109174215374915491539121303210917421537491539193512130321091742153749153919174749143719051984171948193
private theorem box18909_13_gram300_checked : box18909_13_gram300.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram284_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram300_run (by decide +kernel)

def box18909_13_gram284 : Tree 12 := .split 0 0x0 1 9 (111090013765070) box18909_13_gram285 box18909_13_gram300
theorem box18909_13_gram284_checked : box18909_13_gram284.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram283_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram284_run box18909_13_gram284_left_eq box18909_13_gram284_right_eq box18909_13_gram285_checked box18909_13_gram300_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
