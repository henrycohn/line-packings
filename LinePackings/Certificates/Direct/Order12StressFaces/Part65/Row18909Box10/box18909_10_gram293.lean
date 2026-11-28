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
private def box18909_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram292_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_10_gram293_run0 : Option (Grid 12) := box18909_10_gram293_run0Rows.map Grid.ofRows
private theorem box18909_10_gram293_run0_eq : (box18909_10_gram292_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_10_gram293_run0 := by decide +kernel

private theorem box18909_10_gram293_run : box18909_10_gram292_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_10_gram293_run0 :=
  box18909_10_gram293_run0_eq

private def box18909_10_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram293_run0 0 0 3 9 (-70963421481680) false).map Grid.toRows)
private def box18909_10_gram293_left : Option (Grid 12) := box18909_10_gram293_leftRows.map Grid.ofRows
private theorem box18909_10_gram293_left_eq : splitChild? row18909Orientation.signs box18909_10_gram293_run0 0 0 3 9 (-70963421481680) false = box18909_10_gram293_left := by decide +kernel

private def box18909_10_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram293_run0 0 0 3 9 (-70963421481680) true).map Grid.toRows)
private def box18909_10_gram293_right : Option (Grid 12) := box18909_10_gram293_rightRows.map Grid.ofRows
private theorem box18909_10_gram293_right_eq : splitChild? row18909Orientation.signs box18909_10_gram293_run0 0 0 3 9 (-70963421481680) true = box18909_10_gram293_right := by decide +kernel

private theorem box18909_10_gram294_run : box18909_10_gram293_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram293_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram293_left

private def box18909_10_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram293_left 0 0 5 9 (161799743407389) false).map Grid.toRows)
private def box18909_10_gram294_left : Option (Grid 12) := box18909_10_gram294_leftRows.map Grid.ofRows
private theorem box18909_10_gram294_left_eq : splitChild? row18909Orientation.signs box18909_10_gram293_left 0 0 5 9 (161799743407389) false = box18909_10_gram294_left := by decide +kernel

private def box18909_10_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram293_left 0 0 5 9 (161799743407389) true).map Grid.toRows)
private def box18909_10_gram294_right : Option (Grid 12) := box18909_10_gram294_rightRows.map Grid.ofRows
private theorem box18909_10_gram294_right_eq : splitChild? row18909Orientation.signs box18909_10_gram293_left 0 0 5 9 (161799743407389) true = box18909_10_gram294_right := by decide +kernel

private def box18909_10_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram294_left.bind (run row18909Orientation.signs 24 0xa195a971a195a971a951a1956052a971502121303210a195a971a951a195a951a195a951213032106395a19561952195))).map Grid.toRows)
private def box18909_10_gram295_run0 : Option (Grid 12) := box18909_10_gram295_run0Rows.map Grid.ofRows
private theorem box18909_10_gram295_run0_eq : (box18909_10_gram294_left.bind (run row18909Orientation.signs 24 0xa195a971a195a971a951a1956052a971502121303210a195a971a951a195a951a195a951213032106395a19561952195)) = box18909_10_gram295_run0 := by decide +kernel

private theorem box18909_10_gram295_run : box18909_10_gram294_left.bind (run row18909Orientation.signs 24 0xa195a971a195a971a951a1956052a971502121303210a195a971a951a195a951a195a951213032106395a19561952195) = box18909_10_gram295_run0 :=
  box18909_10_gram295_run0_eq

private def box18909_10_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram295_run0 0 0 1 9 (54195819370557) false).map Grid.toRows)
private def box18909_10_gram295_left : Option (Grid 12) := box18909_10_gram295_leftRows.map Grid.ofRows
private theorem box18909_10_gram295_left_eq : splitChild? row18909Orientation.signs box18909_10_gram295_run0 0 0 1 9 (54195819370557) false = box18909_10_gram295_left := by decide +kernel

private def box18909_10_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram295_run0 0 0 1 9 (54195819370557) true).map Grid.toRows)
private def box18909_10_gram295_right : Option (Grid 12) := box18909_10_gram295_rightRows.map Grid.ofRows
private theorem box18909_10_gram295_right_eq : splitChild? row18909Orientation.signs box18909_10_gram295_run0 0 0 1 9 (54195819370557) true = box18909_10_gram295_right := by decide +kernel

private def box18909_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram295_left.bind (run row18909Orientation.signs 12 0x93212130321093a72195a352a2913291a971a95192519231))).map Grid.toRows)
private def box18909_10_gram296_run0 : Option (Grid 12) := box18909_10_gram296_run0Rows.map Grid.ofRows
private theorem box18909_10_gram296_run0_eq : (box18909_10_gram295_left.bind (run row18909Orientation.signs 12 0x93212130321093a72195a352a2913291a971a95192519231)) = box18909_10_gram296_run0 := by decide +kernel

private theorem box18909_10_gram296_run : box18909_10_gram295_left.bind (run row18909Orientation.signs 12 0x93212130321093a72195a352a2913291a971a95192519231) = box18909_10_gram296_run0 :=
  box18909_10_gram296_run0_eq

def box18909_10_gram296 : Tree 12 := .close 12 0x93212130321093a72195a352a2913291a971a95192519231
private theorem box18909_10_gram296_checked : box18909_10_gram296.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram295_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram296_run (by decide +kernel)

private def box18909_10_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram295_right.bind (run row18909Orientation.signs 20 0xa195a971a951a397a195a971a951a195a971a951a195a971a951a195a971a951a195549192519051))).map Grid.toRows)
private def box18909_10_gram297_run0 : Option (Grid 12) := box18909_10_gram297_run0Rows.map Grid.ofRows
private theorem box18909_10_gram297_run0_eq : (box18909_10_gram295_right.bind (run row18909Orientation.signs 20 0xa195a971a951a397a195a971a951a195a971a951a195a971a951a195a971a951a195549192519051)) = box18909_10_gram297_run0 := by decide +kernel

private theorem box18909_10_gram297_run : box18909_10_gram295_right.bind (run row18909Orientation.signs 20 0xa195a971a951a397a195a971a951a195a971a951a195a971a951a195a971a951a195549192519051) = box18909_10_gram297_run0 :=
  box18909_10_gram297_run0_eq

private def box18909_10_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram297_run0 0 0 3 9 (-93546059985596) false).map Grid.toRows)
private def box18909_10_gram297_left : Option (Grid 12) := box18909_10_gram297_leftRows.map Grid.ofRows
private theorem box18909_10_gram297_left_eq : splitChild? row18909Orientation.signs box18909_10_gram297_run0 0 0 3 9 (-93546059985596) false = box18909_10_gram297_left := by decide +kernel

private def box18909_10_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram297_run0 0 0 3 9 (-93546059985596) true).map Grid.toRows)
private def box18909_10_gram297_right : Option (Grid 12) := box18909_10_gram297_rightRows.map Grid.ofRows
private theorem box18909_10_gram297_right_eq : splitChild? row18909Orientation.signs box18909_10_gram297_run0 0 0 3 9 (-93546059985596) true = box18909_10_gram297_right := by decide +kernel

private def box18909_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram297_left.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a291))).map Grid.toRows)
private def box18909_10_gram298_run0 : Option (Grid 12) := box18909_10_gram298_run0Rows.map Grid.ofRows
private theorem box18909_10_gram298_run0_eq : (box18909_10_gram297_left.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a291)) = box18909_10_gram298_run0 := by decide +kernel

private theorem box18909_10_gram298_run : box18909_10_gram297_left.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a291) = box18909_10_gram298_run0 :=
  box18909_10_gram298_run0_eq

def box18909_10_gram298 : Tree 12 := .close 8 0x10a3a352a052a231a031a397a052a291
private theorem box18909_10_gram298_checked : box18909_10_gram298.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram297_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram298_run (by decide +kernel)

private def box18909_10_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram297_right.bind (run row18909Orientation.signs 32 0xa65363a2a352a632653263a1a691639153915361a951a931a62163212130321093a7a39791a5a16561942193a973a653a3526152a63265326391a9516451925163212130321093a7a39791a5a19561942193a973a253a35261526532a691a95164519251639021303210a397a1952193a253a352615260526532a971a951925190515021639021303210a397a195a29371932193a9536092a9519031))).map Grid.toRows)
private def box18909_10_gram299_run0 : Option (Grid 12) := box18909_10_gram299_run0Rows.map Grid.ofRows
private theorem box18909_10_gram299_run0_eq : (box18909_10_gram297_right.bind (run row18909Orientation.signs 32 0xa65363a2a352a632653263a1a691639153915361a951a931a62163212130321093a7a39791a5a16561942193a973a653a3526152a63265326391a9516451925163212130321093a7a39791a5a19561942193a973a253a35261526532a691a95164519251639021303210a397a1952193a253a352615260526532a971a951925190515021639021303210a397a195a29371932193a9536092a9519031)) = box18909_10_gram299_run0 := by decide +kernel

private def box18909_10_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram299_run0.bind (run row18909Orientation.signs 32 0xa65363a2a352a632653263a1a691639153915361a951a931a62163212130321093a7a39791a5a16561942193a973a653a3526152a63265326391a9516451925163212130321093a7a39791a5a19561942193a973a253a35261526532))).map Grid.toRows)
private def box18909_10_gram299_run32 : Option (Grid 12) := box18909_10_gram299_run32Rows.map Grid.ofRows
private theorem box18909_10_gram299_run32_eq : (box18909_10_gram299_run0.bind (run row18909Orientation.signs 32 0xa65363a2a352a632653263a1a691639153915361a951a931a62163212130321093a7a39791a5a16561942193a973a653a3526152a63265326391a9516451925163212130321093a7a39791a5a19561942193a973a253a35261526532)) = box18909_10_gram299_run32 := by decide +kernel

private def box18909_10_gram299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram299_run32.bind (run row18909Orientation.signs 14 0xa65363a2a352a632653263a1a691639153915361a951a931a6216321))).map Grid.toRows)
private def box18909_10_gram299_run64 : Option (Grid 12) := box18909_10_gram299_run64Rows.map Grid.ofRows
private theorem box18909_10_gram299_run64_eq : (box18909_10_gram299_run32.bind (run row18909Orientation.signs 14 0xa65363a2a352a632653263a1a691639153915361a951a931a6216321)) = box18909_10_gram299_run64 := by decide +kernel

private theorem box18909_10_gram299_run : box18909_10_gram297_right.bind (run row18909Orientation.signs 78 0xa65363a2a352a632653263a1a691639153915361a951a931a62163212130321093a7a39791a5a16561942193a973a653a3526152a63265326391a9516451925163212130321093a7a39791a5a19561942193a973a253a35261526532a691a95164519251639021303210a397a1952193a253a352615260526532a971a951925190515021639021303210a397a195a29371932193a9536092a9519031) = box18909_10_gram299_run64 :=
  run_from_eq row18909Orientation.signs 32 46 0xa65363a2a352a632653263a1a691639153915361a951a931a62163212130321093a7a39791a5a16561942193a973a653a3526152a63265326391a9516451925163212130321093a7a39791a5a19561942193a973a253a35261526532a691a95164519251639021303210a397a1952193a253a352615260526532a971a951925190515021639021303210a397a195a29371932193a9536092a9519031 box18909_10_gram299_run0_eq (run_from_eq row18909Orientation.signs 32 14 0xa65363a2a352a632653263a1a691639153915361a951a931a62163212130321093a7a39791a5a16561942193a973a653a3526152a63265326391a9516451925163212130321093a7a39791a5a19561942193a973a253a35261526532 box18909_10_gram299_run32_eq (box18909_10_gram299_run64_eq))

def box18909_10_gram299 : Tree 12 := .close 78 0xa65363a2a352a632653263a1a691639153915361a951a931a62163212130321093a7a39791a5a16561942193a973a653a3526152a63265326391a9516451925163212130321093a7a39791a5a19561942193a973a253a35261526532a691a95164519251639021303210a397a1952193a253a352615260526532a971a951925190515021639021303210a397a195a29371932193a9536092a9519031
private theorem box18909_10_gram299_checked : box18909_10_gram299.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram297_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram299_run (by decide +kernel)

def box18909_10_gram297 : Tree 12 := .split 20 0xa195a971a951a397a195a971a951a195a971a951a195a971a951a195a971a951a195549192519051 3 9 (-93546059985596) box18909_10_gram298 box18909_10_gram299
private theorem box18909_10_gram297_checked : box18909_10_gram297.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram295_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram297_run box18909_10_gram297_left_eq box18909_10_gram297_right_eq box18909_10_gram298_checked box18909_10_gram299_checked

def box18909_10_gram295 : Tree 12 := .split 24 0xa195a971a195a971a951a1956052a971502121303210a195a971a951a195a951a195a951213032106395a19561952195 1 9 (54195819370557) box18909_10_gram296 box18909_10_gram297
private theorem box18909_10_gram295_checked : box18909_10_gram295.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram294_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram295_run box18909_10_gram295_left_eq box18909_10_gram295_right_eq box18909_10_gram296_checked box18909_10_gram297_checked

private def box18909_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram294_right.bind (run row18909Orientation.signs 2 0x91529251))).map Grid.toRows)
private def box18909_10_gram300_run0 : Option (Grid 12) := box18909_10_gram300_run0Rows.map Grid.ofRows
private theorem box18909_10_gram300_run0_eq : (box18909_10_gram294_right.bind (run row18909Orientation.signs 2 0x91529251)) = box18909_10_gram300_run0 := by decide +kernel

private theorem box18909_10_gram300_run : box18909_10_gram294_right.bind (run row18909Orientation.signs 2 0x91529251) = box18909_10_gram300_run0 :=
  box18909_10_gram300_run0_eq

def box18909_10_gram300 : Tree 12 := .close 2 0x91529251
private theorem box18909_10_gram300_checked : box18909_10_gram300.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram294_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram300_run (by decide +kernel)

def box18909_10_gram294 : Tree 12 := .split 0 0x0 5 9 (161799743407389) box18909_10_gram295 box18909_10_gram300
private theorem box18909_10_gram294_checked : box18909_10_gram294.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram293_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram294_run box18909_10_gram294_left_eq box18909_10_gram294_right_eq box18909_10_gram295_checked box18909_10_gram300_checked

private def box18909_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram293_right.bind (run row18909Orientation.signs 11 0x95323291925192312130321021959532913232919231))).map Grid.toRows)
private def box18909_10_gram301_run0 : Option (Grid 12) := box18909_10_gram301_run0Rows.map Grid.ofRows
private theorem box18909_10_gram301_run0_eq : (box18909_10_gram293_right.bind (run row18909Orientation.signs 11 0x95323291925192312130321021959532913232919231)) = box18909_10_gram301_run0 := by decide +kernel

private theorem box18909_10_gram301_run : box18909_10_gram293_right.bind (run row18909Orientation.signs 11 0x95323291925192312130321021959532913232919231) = box18909_10_gram301_run0 :=
  box18909_10_gram301_run0_eq

def box18909_10_gram301 : Tree 12 := .close 11 0x95323291925192312130321021959532913232919231
private theorem box18909_10_gram301_checked : box18909_10_gram301.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram293_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram301_run (by decide +kernel)

def box18909_10_gram293 : Tree 12 := .split 1 0x9251 3 9 (-70963421481680) box18909_10_gram294 box18909_10_gram301
theorem box18909_10_gram293_checked : box18909_10_gram293.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram292_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram293_run box18909_10_gram293_left_eq box18909_10_gram293_right_eq box18909_10_gram294_checked box18909_10_gram301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
