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
private def box18909_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram175_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_10_gram176_run0 : Option (Grid 12) := box18909_10_gram176_run0Rows.map Grid.ofRows
private theorem box18909_10_gram176_run0_eq : (box18909_10_gram175_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_10_gram176_run0 := by decide +kernel

private theorem box18909_10_gram176_run : box18909_10_gram175_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_10_gram176_run0 :=
  box18909_10_gram176_run0_eq

private def box18909_10_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram176_run0 0 0 1 9 (54195819370557) false).map Grid.toRows)
private def box18909_10_gram176_left : Option (Grid 12) := box18909_10_gram176_leftRows.map Grid.ofRows
private theorem box18909_10_gram176_left_eq : splitChild? row18909Orientation.signs box18909_10_gram176_run0 0 0 1 9 (54195819370557) false = box18909_10_gram176_left := by decide +kernel

private def box18909_10_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram176_run0 0 0 1 9 (54195819370557) true).map Grid.toRows)
private def box18909_10_gram176_right : Option (Grid 12) := box18909_10_gram176_rightRows.map Grid.ofRows
private theorem box18909_10_gram176_right_eq : splitChild? row18909Orientation.signs box18909_10_gram176_run0 0 0 1 9 (54195819370557) true = box18909_10_gram176_right := by decide +kernel

private def box18909_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram176_left.bind (run row18909Orientation.signs 3 0xa19592519031))).map Grid.toRows)
private def box18909_10_gram177_run0 : Option (Grid 12) := box18909_10_gram177_run0Rows.map Grid.ofRows
private theorem box18909_10_gram177_run0_eq : (box18909_10_gram176_left.bind (run row18909Orientation.signs 3 0xa19592519031)) = box18909_10_gram177_run0 := by decide +kernel

private theorem box18909_10_gram177_run : box18909_10_gram176_left.bind (run row18909Orientation.signs 3 0xa19592519031) = box18909_10_gram177_run0 :=
  box18909_10_gram177_run0_eq

private def box18909_10_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram177_run0 0 0 3 9 (-93197953583197) false).map Grid.toRows)
private def box18909_10_gram177_left : Option (Grid 12) := box18909_10_gram177_leftRows.map Grid.ofRows
private theorem box18909_10_gram177_left_eq : splitChild? row18909Orientation.signs box18909_10_gram177_run0 0 0 3 9 (-93197953583197) false = box18909_10_gram177_left := by decide +kernel

private def box18909_10_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram177_run0 0 0 3 9 (-93197953583197) true).map Grid.toRows)
private def box18909_10_gram177_right : Option (Grid 12) := box18909_10_gram177_rightRows.map Grid.ofRows
private theorem box18909_10_gram177_right_eq : splitChild? row18909Orientation.signs box18909_10_gram177_run0 0 0 3 9 (-93197953583197) true = box18909_10_gram177_right := by decide +kernel

private def box18909_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram177_left.bind (run row18909Orientation.signs 17 0x92a5a291a971a195a971a195a971a195a971a195a971615265326390639771934391))).map Grid.toRows)
private def box18909_10_gram178_run0 : Option (Grid 12) := box18909_10_gram178_run0Rows.map Grid.ofRows
private theorem box18909_10_gram178_run0_eq : (box18909_10_gram177_left.bind (run row18909Orientation.signs 17 0x92a5a291a971a195a971a195a971a195a971a195a971615265326390639771934391)) = box18909_10_gram178_run0 := by decide +kernel

private theorem box18909_10_gram178_run : box18909_10_gram177_left.bind (run row18909Orientation.signs 17 0x92a5a291a971a195a971a195a971a195a971a195a971615265326390639771934391) = box18909_10_gram178_run0 :=
  box18909_10_gram178_run0_eq

private def box18909_10_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram178_run0 0 0 5 9 (81622267034057) false).map Grid.toRows)
private def box18909_10_gram178_left : Option (Grid 12) := box18909_10_gram178_leftRows.map Grid.ofRows
private theorem box18909_10_gram178_left_eq : splitChild? row18909Orientation.signs box18909_10_gram178_run0 0 0 5 9 (81622267034057) false = box18909_10_gram178_left := by decide +kernel

private def box18909_10_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram178_run0 0 0 5 9 (81622267034057) true).map Grid.toRows)
private def box18909_10_gram178_right : Option (Grid 12) := box18909_10_gram178_rightRows.map Grid.ofRows
private theorem box18909_10_gram178_right_eq : splitChild? row18909Orientation.signs box18909_10_gram178_run0 0 0 5 9 (81622267034057) true = box18909_10_gram178_right := by decide +kernel

private def box18909_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram178_left.bind (run row18909Orientation.signs 17 0x2130321092a5639521956532a971539792a5a19575a1a971a1957593a9716395a195))).map Grid.toRows)
private def box18909_10_gram179_run0 : Option (Grid 12) := box18909_10_gram179_run0Rows.map Grid.ofRows
private theorem box18909_10_gram179_run0_eq : (box18909_10_gram178_left.bind (run row18909Orientation.signs 17 0x2130321092a5639521956532a971539792a5a19575a1a971a1957593a9716395a195)) = box18909_10_gram179_run0 := by decide +kernel

private theorem box18909_10_gram179_run : box18909_10_gram178_left.bind (run row18909Orientation.signs 17 0x2130321092a5639521956532a971539792a5a19575a1a971a1957593a9716395a195) = box18909_10_gram179_run0 :=
  box18909_10_gram179_run0_eq

private def box18909_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram179_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram179_left : Option (Grid 12) := box18909_10_gram179_leftRows.map Grid.ofRows
private theorem box18909_10_gram179_left_eq : splitChild? row18909Orientation.signs box18909_10_gram179_run0 0 0 1 9 (39300769117403) false = box18909_10_gram179_left := by decide +kernel

private def box18909_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram179_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram179_right : Option (Grid 12) := box18909_10_gram179_rightRows.map Grid.ofRows
private theorem box18909_10_gram179_right_eq : splitChild? row18909Orientation.signs box18909_10_gram179_run0 0 0 1 9 (39300769117403) true = box18909_10_gram179_right := by decide +kernel

private def box18909_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram179_left.bind (run row18909Orientation.signs 30 0x63baa6b8b3a8a397a8b6639586536532a691a391a971a9518541a8313210a3976395a19561957193215381436532a8915491a39153914391a9519831))).map Grid.toRows)
private def box18909_10_gram180_run0 : Option (Grid 12) := box18909_10_gram180_run0Rows.map Grid.ofRows
private theorem box18909_10_gram180_run0_eq : (box18909_10_gram179_left.bind (run row18909Orientation.signs 30 0x63baa6b8b3a8a397a8b6639586536532a691a391a971a9518541a8313210a3976395a19561957193215381436532a8915491a39153914391a9519831)) = box18909_10_gram180_run0 := by decide +kernel

private theorem box18909_10_gram180_run : box18909_10_gram179_left.bind (run row18909Orientation.signs 30 0x63baa6b8b3a8a397a8b6639586536532a691a391a971a9518541a8313210a3976395a19561957193215381436532a8915491a39153914391a9519831) = box18909_10_gram180_run0 :=
  box18909_10_gram180_run0_eq

def box18909_10_gram180 : Tree 12 := .close 30 0x63baa6b8b3a8a397a8b6639586536532a691a391a971a9518541a8313210a3976395a19561957193215381436532a8915491a39153914391a9519831
private theorem box18909_10_gram180_checked : box18909_10_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram179_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram180_run (by decide +kernel)

private def box18909_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram179_right.bind (run row18909Orientation.signs 19 0x6052653265916051652163215321502121303210219663956195619464536532549143913210))).map Grid.toRows)
private def box18909_10_gram181_run0 : Option (Grid 12) := box18909_10_gram181_run0Rows.map Grid.ofRows
private theorem box18909_10_gram181_run0_eq : (box18909_10_gram179_right.bind (run row18909Orientation.signs 19 0x6052653265916051652163215321502121303210219663956195619464536532549143913210)) = box18909_10_gram181_run0 := by decide +kernel

private theorem box18909_10_gram181_run : box18909_10_gram179_right.bind (run row18909Orientation.signs 19 0x6052653265916051652163215321502121303210219663956195619464536532549143913210) = box18909_10_gram181_run0 :=
  box18909_10_gram181_run0_eq

def box18909_10_gram181 : Tree 12 := .close 19 0x6052653265916051652163215321502121303210219663956195619464536532549143913210
private theorem box18909_10_gram181_checked : box18909_10_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram179_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram181_run (by decide +kernel)

def box18909_10_gram179 : Tree 12 := .split 17 0x2130321092a5639521956532a971539792a5a19575a1a971a1957593a9716395a195 1 9 (39300769117403) box18909_10_gram180 box18909_10_gram181
private theorem box18909_10_gram179_checked : box18909_10_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram178_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram179_run box18909_10_gram179_left_eq box18909_10_gram179_right_eq box18909_10_gram180_checked box18909_10_gram181_checked

private def box18909_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram178_right.bind (run row18909Orientation.signs 32 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253a05260526532a691a971a951a831a031503161a0a8402130a3103210a397539792a56395a1952195a2538143a0526052653275a143a172a160a1a691a391a971a951a03150312130a2103210a397539792a5a4956395a1952195a052653275a1a291a971a951a4519251a03121303210a39792a5a19561952195a0525491a951))).map Grid.toRows)
private def box18909_10_gram182_run0 : Option (Grid 12) := box18909_10_gram182_run0Rows.map Grid.ofRows
private theorem box18909_10_gram182_run0_eq : (box18909_10_gram178_right.bind (run row18909Orientation.signs 32 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253a05260526532a691a971a951a831a031503161a0a8402130a3103210a397539792a56395a1952195a2538143a0526052653275a143a172a160a1a691a391a971a951a03150312130a2103210a397539792a5a4956395a1952195a052653275a1a291a971a951a4519251a03121303210a39792a5a19561952195a0525491a951)) = box18909_10_gram182_run0 := by decide +kernel

private def box18909_10_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram182_run0.bind (run row18909Orientation.signs 32 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253a05260526532a691a971a951a831a031503161a0a8402130a3103210a397539792a56395a1952195a2538143a0526052653275a143a172a160a1a691a391a971))).map Grid.toRows)
private def box18909_10_gram182_run32 : Option (Grid 12) := box18909_10_gram182_run32Rows.map Grid.ofRows
private theorem box18909_10_gram182_run32_eq : (box18909_10_gram182_run0.bind (run row18909Orientation.signs 32 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253a05260526532a691a971a951a831a031503161a0a8402130a3103210a397539792a56395a1952195a2538143a0526052653275a143a172a160a1a691a391a971)) = box18909_10_gram182_run32 := by decide +kernel

private def box18909_10_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram182_run32.bind (run row18909Orientation.signs 32 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253))).map Grid.toRows)
private def box18909_10_gram182_run64 : Option (Grid 12) := box18909_10_gram182_run64Rows.map Grid.ofRows
private theorem box18909_10_gram182_run64_eq : (box18909_10_gram182_run32.bind (run row18909Orientation.signs 32 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253)) = box18909_10_gram182_run64 := by decide +kernel

private def box18909_10_gram182_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram182_run64.bind (run row18909Orientation.signs 32 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a3103210))).map Grid.toRows)
private def box18909_10_gram182_run96 : Option (Grid 12) := box18909_10_gram182_run96Rows.map Grid.ofRows
private theorem box18909_10_gram182_run96_eq : (box18909_10_gram182_run64.bind (run row18909Orientation.signs 32 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a3103210)) = box18909_10_gram182_run96 := by decide +kernel

private def box18909_10_gram182_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram182_run96.bind (run row18909Orientation.signs 6 0x9873876398628762873272a1))).map Grid.toRows)
private def box18909_10_gram182_run128 : Option (Grid 12) := box18909_10_gram182_run128Rows.map Grid.ofRows
private theorem box18909_10_gram182_run128_eq : (box18909_10_gram182_run96.bind (run row18909Orientation.signs 6 0x9873876398628762873272a1)) = box18909_10_gram182_run128 := by decide +kernel

private theorem box18909_10_gram182_run : box18909_10_gram178_right.bind (run row18909Orientation.signs 134 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253a05260526532a691a971a951a831a031503161a0a8402130a3103210a397539792a56395a1952195a2538143a0526052653275a143a172a160a1a691a391a971a951a03150312130a2103210a397539792a5a4956395a1952195a052653275a1a291a971a951a4519251a03121303210a39792a5a19561952195a0525491a951) = box18909_10_gram182_run128 :=
  run_from_eq row18909Orientation.signs 32 102 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253a05260526532a691a971a951a831a031503161a0a8402130a3103210a397539792a56395a1952195a2538143a0526052653275a143a172a160a1a691a391a971a951a03150312130a2103210a397539792a5a4956395a1952195a052653275a1a291a971a951a4519251a03121303210a39792a5a19561952195a0525491a951 box18909_10_gram182_run0_eq (run_from_eq row18909Orientation.signs 32 70 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253a05260526532a691a971a951a831a031503161a0a8402130a3103210a397539792a56395a1952195a2538143a0526052653275a143a172a160a1a691a391a971 box18909_10_gram182_run32_eq (run_from_eq row18909Orientation.signs 32 38 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253 box18909_10_gram182_run64_eq (run_from_eq row18909Orientation.signs 32 6 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a3103210 box18909_10_gram182_run96_eq (box18909_10_gram182_run128_eq))))

def box18909_10_gram182 : Tree 12 := .close 134 0x9873876398628762873272a186917691823121a0321086ba63bab3a8a8b68296928692a591a56395a19571a386726152a0528732a6326532813272a1a6917691a971a831823121a0a310321086ba63bab3a882966395219598a387a381a371a372938653a2536152a0526532a69192518541a831a03161a021a0a310321086baa39792a56395a1952195a253a05260526532a691a971a951a831a031503161a0a8402130a3103210a397539792a56395a1952195a2538143a0526052653275a143a172a160a1a691a391a971a951a03150312130a2103210a397539792a5a4956395a1952195a052653275a1a291a971a951a4519251a03121303210a39792a5a19561952195a0525491a951
private theorem box18909_10_gram182_checked : box18909_10_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram178_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram182_run (by decide +kernel)

def box18909_10_gram178 : Tree 12 := .split 17 0x92a5a291a971a195a971a195a971a195a971a195a971615265326390639771934391 5 9 (81622267034057) box18909_10_gram179 box18909_10_gram182
private theorem box18909_10_gram178_checked : box18909_10_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram177_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram178_run box18909_10_gram178_left_eq box18909_10_gram178_right_eq box18909_10_gram179_checked box18909_10_gram182_checked

private def box18909_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram177_right.bind (run row18909Orientation.signs 32 0x21939251923121303210219392512130321021939251923121303210219392519231213032102193925176a1639021303210a19521936152653221303210659371932193a971923190316390))).map Grid.toRows)
private def box18909_10_gram183_run0 : Option (Grid 12) := box18909_10_gram183_run0Rows.map Grid.ofRows
private theorem box18909_10_gram183_run0_eq : (box18909_10_gram177_right.bind (run row18909Orientation.signs 32 0x21939251923121303210219392512130321021939251923121303210219392519231213032102193925176a1639021303210a19521936152653221303210659371932193a971923190316390)) = box18909_10_gram183_run0 := by decide +kernel

private def box18909_10_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram183_run0.bind (run row18909Orientation.signs 6 0x219392519231213032102193))).map Grid.toRows)
private def box18909_10_gram183_run32 : Option (Grid 12) := box18909_10_gram183_run32Rows.map Grid.ofRows
private theorem box18909_10_gram183_run32_eq : (box18909_10_gram183_run0.bind (run row18909Orientation.signs 6 0x219392519231213032102193)) = box18909_10_gram183_run32 := by decide +kernel

private theorem box18909_10_gram183_run : box18909_10_gram177_right.bind (run row18909Orientation.signs 38 0x21939251923121303210219392512130321021939251923121303210219392519231213032102193925176a1639021303210a19521936152653221303210659371932193a971923190316390) = box18909_10_gram183_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x21939251923121303210219392512130321021939251923121303210219392519231213032102193925176a1639021303210a19521936152653221303210659371932193a971923190316390 box18909_10_gram183_run0_eq (box18909_10_gram183_run32_eq)

private def box18909_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram183_run32 0 0 5 9 (81622267034057) false).map Grid.toRows)
private def box18909_10_gram183_left : Option (Grid 12) := box18909_10_gram183_leftRows.map Grid.ofRows
private theorem box18909_10_gram183_left_eq : splitChild? row18909Orientation.signs box18909_10_gram183_run32 0 0 5 9 (81622267034057) false = box18909_10_gram183_left := by decide +kernel

private def box18909_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram183_run32 0 0 5 9 (81622267034057) true).map Grid.toRows)
private def box18909_10_gram183_right : Option (Grid 12) := box18909_10_gram183_rightRows.map Grid.ofRows
private theorem box18909_10_gram183_right_eq : splitChild? row18909Orientation.signs box18909_10_gram183_run32 0 0 5 9 (81622267034057) true = box18909_10_gram183_right := by decide +kernel

private def box18909_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram183_left.bind (run row18909Orientation.signs 32 0x429642312130321072932193619292512130321021939253925121303210a1952193a971925121303210a19561952193a971925121303210a19521939253a971925121303210a1952193653272a1a291a971925121303210a19564932193a97192514380213032106395a19521936532a971925140515031213032106395a1952193925354915391925121303210))).map Grid.toRows)
private def box18909_10_gram184_run0 : Option (Grid 12) := box18909_10_gram184_run0Rows.map Grid.ofRows
private theorem box18909_10_gram184_run0_eq : (box18909_10_gram183_left.bind (run row18909Orientation.signs 32 0x429642312130321072932193619292512130321021939253925121303210a1952193a971925121303210a19561952193a971925121303210a19521939253a971925121303210a1952193653272a1a291a971925121303210a19564932193a97192514380213032106395a19521936532a971925140515031213032106395a1952193925354915391925121303210)) = box18909_10_gram184_run0 := by decide +kernel

private def box18909_10_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram184_run0.bind (run row18909Orientation.signs 32 0x429642312130321072932193619292512130321021939253925121303210a1952193a971925121303210a19561952193a971925121303210a19521939253a971925121303210a1952193653272a1))).map Grid.toRows)
private def box18909_10_gram184_run32 : Option (Grid 12) := box18909_10_gram184_run32Rows.map Grid.ofRows
private theorem box18909_10_gram184_run32_eq : (box18909_10_gram184_run0.bind (run row18909Orientation.signs 32 0x429642312130321072932193619292512130321021939253925121303210a1952193a971925121303210a19561952193a971925121303210a19521939253a971925121303210a1952193653272a1)) = box18909_10_gram184_run32 := by decide +kernel

private def box18909_10_gram184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram184_run32.bind (run row18909Orientation.signs 7 0x4296423121303210729321936192))).map Grid.toRows)
private def box18909_10_gram184_run64 : Option (Grid 12) := box18909_10_gram184_run64Rows.map Grid.ofRows
private theorem box18909_10_gram184_run64_eq : (box18909_10_gram184_run32.bind (run row18909Orientation.signs 7 0x4296423121303210729321936192)) = box18909_10_gram184_run64 := by decide +kernel

private theorem box18909_10_gram184_run : box18909_10_gram183_left.bind (run row18909Orientation.signs 71 0x429642312130321072932193619292512130321021939253925121303210a1952193a971925121303210a19561952193a971925121303210a19521939253a971925121303210a1952193653272a1a291a971925121303210a19564932193a97192514380213032106395a19521936532a971925140515031213032106395a1952193925354915391925121303210) = box18909_10_gram184_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x429642312130321072932193619292512130321021939253925121303210a1952193a971925121303210a19561952193a971925121303210a19521939253a971925121303210a1952193653272a1a291a971925121303210a19564932193a97192514380213032106395a19521936532a971925140515031213032106395a1952193925354915391925121303210 box18909_10_gram184_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x429642312130321072932193619292512130321021939253925121303210a1952193a971925121303210a19561952193a971925121303210a19521939253a971925121303210a1952193653272a1 box18909_10_gram184_run32_eq (box18909_10_gram184_run64_eq))

private def box18909_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram184_run64 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram184_left : Option (Grid 12) := box18909_10_gram184_leftRows.map Grid.ofRows
private theorem box18909_10_gram184_left_eq : splitChild? row18909Orientation.signs box18909_10_gram184_run64 0 0 1 9 (39300769117403) false = box18909_10_gram184_left := by decide +kernel

private def box18909_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram184_run64 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram184_right : Option (Grid 12) := box18909_10_gram184_rightRows.map Grid.ofRows
private theorem box18909_10_gram184_right_eq : splitChild? row18909Orientation.signs box18909_10_gram184_run64 0 0 1 9 (39300769117403) true = box18909_10_gram184_right := by decide +kernel

private def box18909_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram184_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251))).map Grid.toRows)
private def box18909_10_gram185_run0 : Option (Grid 12) := box18909_10_gram185_run0Rows.map Grid.ofRows
private theorem box18909_10_gram185_run0_eq : (box18909_10_gram184_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251)) = box18909_10_gram185_run0 := by decide +kernel

private theorem box18909_10_gram185_run : box18909_10_gram184_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251) = box18909_10_gram185_run0 :=
  box18909_10_gram185_run0_eq

def box18909_10_gram185 : Tree 12 := .close 7 0x9152925192312130321021939251
private theorem box18909_10_gram185_checked : box18909_10_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram184_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram185_run (by decide +kernel)

private def box18909_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram184_right.bind (run row18909Orientation.signs 13 0x31202196619492536192647272a1769174915391a291a9719251))).map Grid.toRows)
private def box18909_10_gram186_run0 : Option (Grid 12) := box18909_10_gram186_run0Rows.map Grid.ofRows
private theorem box18909_10_gram186_run0_eq : (box18909_10_gram184_right.bind (run row18909Orientation.signs 13 0x31202196619492536192647272a1769174915391a291a9719251)) = box18909_10_gram186_run0 := by decide +kernel

private theorem box18909_10_gram186_run : box18909_10_gram184_right.bind (run row18909Orientation.signs 13 0x31202196619492536192647272a1769174915391a291a9719251) = box18909_10_gram186_run0 :=
  box18909_10_gram186_run0_eq

def box18909_10_gram186 : Tree 12 := .close 13 0x31202196619492536192647272a1769174915391a291a9719251
private theorem box18909_10_gram186_checked : box18909_10_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram184_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram186_run (by decide +kernel)

def box18909_10_gram184 : Tree 12 := .split 71 0x429642312130321072932193619292512130321021939253925121303210a1952193a971925121303210a19561952193a971925121303210a19521939253a971925121303210a1952193653272a1a291a971925121303210a19564932193a97192514380213032106395a19521936532a971925140515031213032106395a1952193925354915391925121303210 1 9 (39300769117403) box18909_10_gram185 box18909_10_gram186
private theorem box18909_10_gram184_checked : box18909_10_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram183_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram184_run box18909_10_gram184_left_eq box18909_10_gram184_right_eq box18909_10_gram185_checked box18909_10_gram186_checked

private def box18909_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram183_right.bind (run row18909Orientation.signs 28 0x3120219661946192643291329251923142314321438021303210429621954051923142315031213032106395649321936392549153919251))).map Grid.toRows)
private def box18909_10_gram187_run0 : Option (Grid 12) := box18909_10_gram187_run0Rows.map Grid.ofRows
private theorem box18909_10_gram187_run0_eq : (box18909_10_gram183_right.bind (run row18909Orientation.signs 28 0x3120219661946192643291329251923142314321438021303210429621954051923142315031213032106395649321936392549153919251)) = box18909_10_gram187_run0 := by decide +kernel

private theorem box18909_10_gram187_run : box18909_10_gram183_right.bind (run row18909Orientation.signs 28 0x3120219661946192643291329251923142314321438021303210429621954051923142315031213032106395649321936392549153919251) = box18909_10_gram187_run0 :=
  box18909_10_gram187_run0_eq

def box18909_10_gram187 : Tree 12 := .close 28 0x3120219661946192643291329251923142314321438021303210429621954051923142315031213032106395649321936392549153919251
private theorem box18909_10_gram187_checked : box18909_10_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram183_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram187_run (by decide +kernel)

def box18909_10_gram183 : Tree 12 := .split 38 0x21939251923121303210219392512130321021939251923121303210219392519231213032102193925176a1639021303210a19521936152653221303210659371932193a971923190316390 5 9 (81622267034057) box18909_10_gram184 box18909_10_gram187
private theorem box18909_10_gram183_checked : box18909_10_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram177_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram183_run box18909_10_gram183_left_eq box18909_10_gram183_right_eq box18909_10_gram184_checked box18909_10_gram187_checked

def box18909_10_gram177 : Tree 12 := .split 3 0xa19592519031 3 9 (-93197953583197) box18909_10_gram178 box18909_10_gram183
private theorem box18909_10_gram177_checked : box18909_10_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram176_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram177_run box18909_10_gram177_left_eq box18909_10_gram177_right_eq box18909_10_gram178_checked box18909_10_gram183_checked

private def box18909_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram176_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_10_gram188_run0 : Option (Grid 12) := box18909_10_gram188_run0Rows.map Grid.ofRows
private theorem box18909_10_gram188_run0_eq : (box18909_10_gram176_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_10_gram188_run0 := by decide +kernel

private theorem box18909_10_gram188_run : box18909_10_gram176_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_10_gram188_run0 :=
  box18909_10_gram188_run0_eq

private def box18909_10_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram188_run0 0 0 3 9 (-93197953583197) false).map Grid.toRows)
private def box18909_10_gram188_left : Option (Grid 12) := box18909_10_gram188_leftRows.map Grid.ofRows
private theorem box18909_10_gram188_left_eq : splitChild? row18909Orientation.signs box18909_10_gram188_run0 0 0 3 9 (-93197953583197) false = box18909_10_gram188_left := by decide +kernel

private def box18909_10_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram188_run0 0 0 3 9 (-93197953583197) true).map Grid.toRows)
private def box18909_10_gram188_right : Option (Grid 12) := box18909_10_gram188_rightRows.map Grid.ofRows
private theorem box18909_10_gram188_right_eq : splitChild? row18909Orientation.signs box18909_10_gram188_run0 0 0 3 9 (-93197953583197) true = box18909_10_gram188_right := by decide +kernel

private def box18909_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram188_left.bind (run row18909Orientation.signs 11 0x21532130321021532130321021535341639743919031))).map Grid.toRows)
private def box18909_10_gram189_run0 : Option (Grid 12) := box18909_10_gram189_run0Rows.map Grid.ofRows
private theorem box18909_10_gram189_run0_eq : (box18909_10_gram188_left.bind (run row18909Orientation.signs 11 0x21532130321021532130321021535341639743919031)) = box18909_10_gram189_run0 := by decide +kernel

private theorem box18909_10_gram189_run : box18909_10_gram188_left.bind (run row18909Orientation.signs 11 0x21532130321021532130321021535341639743919031) = box18909_10_gram189_run0 :=
  box18909_10_gram189_run0_eq

private def box18909_10_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram189_run0 0 0 5 9 (81622267034057) false).map Grid.toRows)
private def box18909_10_gram189_left : Option (Grid 12) := box18909_10_gram189_leftRows.map Grid.ofRows
private theorem box18909_10_gram189_left_eq : splitChild? row18909Orientation.signs box18909_10_gram189_run0 0 0 5 9 (81622267034057) false = box18909_10_gram189_left := by decide +kernel

private def box18909_10_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram189_run0 0 0 5 9 (81622267034057) true).map Grid.toRows)
private def box18909_10_gram189_right : Option (Grid 12) := box18909_10_gram189_rightRows.map Grid.ofRows
private theorem box18909_10_gram189_right_eq : splitChild? row18909Orientation.signs box18909_10_gram189_run0 0 0 5 9 (81622267034057) true = box18909_10_gram189_right := by decide +kernel

private def box18909_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram189_left.bind (run row18909Orientation.signs 20 0x60526591603163215021213032102196639561956194645392536532639561526532549153916390))).map Grid.toRows)
private def box18909_10_gram190_run0 : Option (Grid 12) := box18909_10_gram190_run0Rows.map Grid.ofRows
private theorem box18909_10_gram190_run0_eq : (box18909_10_gram189_left.bind (run row18909Orientation.signs 20 0x60526591603163215021213032102196639561956194645392536532639561526532549153916390)) = box18909_10_gram190_run0 := by decide +kernel

private theorem box18909_10_gram190_run : box18909_10_gram189_left.bind (run row18909Orientation.signs 20 0x60526591603163215021213032102196639561956194645392536532639561526532549153916390) = box18909_10_gram190_run0 :=
  box18909_10_gram190_run0_eq

def box18909_10_gram190 : Tree 12 := .close 20 0x60526591603163215021213032102196639561956194645392536532639561526532549153916390
private theorem box18909_10_gram190_checked : box18909_10_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram189_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram190_run (by decide +kernel)

private def box18909_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram189_right.bind (run row18909Orientation.signs 32 0x65326591321021966395619591659253536265326591632121303210219663956195619492536532639192616451213032105397219663956195619464536152653275a163916395a195619464536532a9716395a1956532a9716390a195a975759392536052759154919051502121303210))).map Grid.toRows)
private def box18909_10_gram191_run0 : Option (Grid 12) := box18909_10_gram191_run0Rows.map Grid.ofRows
private theorem box18909_10_gram191_run0_eq : (box18909_10_gram189_right.bind (run row18909Orientation.signs 32 0x65326591321021966395619591659253536265326591632121303210219663956195619492536532639192616451213032105397219663956195619464536152653275a163916395a195619464536532a9716395a1956532a9716390a195a975759392536052759154919051502121303210)) = box18909_10_gram191_run0 := by decide +kernel

private def box18909_10_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram191_run0.bind (run row18909Orientation.signs 25 0x6532659132102196639561959165925353626532659163212130321021966395619561949253653263919261645121303210))).map Grid.toRows)
private def box18909_10_gram191_run32 : Option (Grid 12) := box18909_10_gram191_run32Rows.map Grid.ofRows
private theorem box18909_10_gram191_run32_eq : (box18909_10_gram191_run0.bind (run row18909Orientation.signs 25 0x6532659132102196639561959165925353626532659163212130321021966395619561949253653263919261645121303210)) = box18909_10_gram191_run32 := by decide +kernel

private theorem box18909_10_gram191_run : box18909_10_gram189_right.bind (run row18909Orientation.signs 57 0x65326591321021966395619591659253536265326591632121303210219663956195619492536532639192616451213032105397219663956195619464536152653275a163916395a195619464536532a9716395a1956532a9716390a195a975759392536052759154919051502121303210) = box18909_10_gram191_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x65326591321021966395619591659253536265326591632121303210219663956195619492536532639192616451213032105397219663956195619464536152653275a163916395a195619464536532a9716395a1956532a9716390a195a975759392536052759154919051502121303210 box18909_10_gram191_run0_eq (box18909_10_gram191_run32_eq)

def box18909_10_gram191 : Tree 12 := .close 57 0x65326591321021966395619591659253536265326591632121303210219663956195619492536532639192616451213032105397219663956195619464536152653275a163916395a195619464536532a9716395a1956532a9716390a195a975759392536052759154919051502121303210
private theorem box18909_10_gram191_checked : box18909_10_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram189_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram191_run (by decide +kernel)

def box18909_10_gram189 : Tree 12 := .split 11 0x21532130321021532130321021535341639743919031 5 9 (81622267034057) box18909_10_gram190 box18909_10_gram191
private theorem box18909_10_gram189_checked : box18909_10_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram188_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram189_run box18909_10_gram189_left_eq box18909_10_gram189_right_eq box18909_10_gram190_checked box18909_10_gram191_checked

private def box18909_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram188_right.bind (run row18909Orientation.signs 2 0x71936390))).map Grid.toRows)
private def box18909_10_gram192_run0 : Option (Grid 12) := box18909_10_gram192_run0Rows.map Grid.ofRows
private theorem box18909_10_gram192_run0_eq : (box18909_10_gram188_right.bind (run row18909Orientation.signs 2 0x71936390)) = box18909_10_gram192_run0 := by decide +kernel

private theorem box18909_10_gram192_run : box18909_10_gram188_right.bind (run row18909Orientation.signs 2 0x71936390) = box18909_10_gram192_run0 :=
  box18909_10_gram192_run0_eq

private def box18909_10_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram192_run0 0 0 5 9 (81622267034057) false).map Grid.toRows)
private def box18909_10_gram192_left : Option (Grid 12) := box18909_10_gram192_leftRows.map Grid.ofRows
private theorem box18909_10_gram192_left_eq : splitChild? row18909Orientation.signs box18909_10_gram192_run0 0 0 5 9 (81622267034057) false = box18909_10_gram192_left := by decide +kernel

private def box18909_10_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram192_run0 0 0 5 9 (81622267034057) true).map Grid.toRows)
private def box18909_10_gram192_right : Option (Grid 12) := box18909_10_gram192_rightRows.map Grid.ofRows
private theorem box18909_10_gram192_right_eq : splitChild? row18909Orientation.signs box18909_10_gram192_run0 0 0 5 9 (81622267034057) true = box18909_10_gram192_right := by decide +kernel

private def box18909_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram192_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a19561526532a971a1956593a97143516390a1959051))).map Grid.toRows)
private def box18909_10_gram193_run0 : Option (Grid 12) := box18909_10_gram193_run0Rows.map Grid.ofRows
private theorem box18909_10_gram193_run0_eq : (box18909_10_gram192_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a19561526532a971a1956593a97143516390a1959051)) = box18909_10_gram193_run0 := by decide +kernel

private theorem box18909_10_gram193_run : box18909_10_gram192_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a19561526532a971a1956593a97143516390a1959051) = box18909_10_gram193_run0 :=
  box18909_10_gram193_run0_eq

private def box18909_10_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram193_run0 0 0 1 9 (69090869623711) false).map Grid.toRows)
private def box18909_10_gram193_left : Option (Grid 12) := box18909_10_gram193_leftRows.map Grid.ofRows
private theorem box18909_10_gram193_left_eq : splitChild? row18909Orientation.signs box18909_10_gram193_run0 0 0 1 9 (69090869623711) false = box18909_10_gram193_left := by decide +kernel

private def box18909_10_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram193_run0 0 0 1 9 (69090869623711) true).map Grid.toRows)
private def box18909_10_gram193_right : Option (Grid 12) := box18909_10_gram193_rightRows.map Grid.ofRows
private theorem box18909_10_gram193_right_eq : splitChild? row18909Orientation.signs box18909_10_gram193_run0 0 0 1 9 (69090869623711) true = box18909_10_gram193_right := by decide +kernel

private def box18909_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram193_left.bind (run row18909Orientation.signs 29 0x31202196619561949253653263916471925121303210219661946453925361526532769174915341639061947193645376a15491439192519031))).map Grid.toRows)
private def box18909_10_gram194_run0 : Option (Grid 12) := box18909_10_gram194_run0Rows.map Grid.ofRows
private theorem box18909_10_gram194_run0_eq : (box18909_10_gram193_left.bind (run row18909Orientation.signs 29 0x31202196619561949253653263916471925121303210219661946453925361526532769174915341639061947193645376a15491439192519031)) = box18909_10_gram194_run0 := by decide +kernel

private theorem box18909_10_gram194_run : box18909_10_gram193_left.bind (run row18909Orientation.signs 29 0x31202196619561949253653263916471925121303210219661946453925361526532769174915341639061947193645376a15491439192519031) = box18909_10_gram194_run0 :=
  box18909_10_gram194_run0_eq

def box18909_10_gram194 : Tree 12 := .close 29 0x31202196619561949253653263916471925121303210219661946453925361526532769174915341639061947193645376a15491439192519031
private theorem box18909_10_gram194_checked : box18909_10_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram193_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram194_run (by decide +kernel)

private def box18909_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram193_right.bind (run row18909Orientation.signs 17 0x91656194645365326391639032102196619464539253615265325491539143919051))).map Grid.toRows)
private def box18909_10_gram195_run0 : Option (Grid 12) := box18909_10_gram195_run0Rows.map Grid.ofRows
private theorem box18909_10_gram195_run0_eq : (box18909_10_gram193_right.bind (run row18909Orientation.signs 17 0x91656194645365326391639032102196619464539253615265325491539143919051)) = box18909_10_gram195_run0 := by decide +kernel

private theorem box18909_10_gram195_run : box18909_10_gram193_right.bind (run row18909Orientation.signs 17 0x91656194645365326391639032102196619464539253615265325491539143919051) = box18909_10_gram195_run0 :=
  box18909_10_gram195_run0_eq

def box18909_10_gram195 : Tree 12 := .close 17 0x91656194645365326391639032102196619464539253615265325491539143919051
private theorem box18909_10_gram195_checked : box18909_10_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram193_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram195_run (by decide +kernel)

def box18909_10_gram193 : Tree 12 := .split 15 0xa195a971a195a971a19561526532a971a1956593a97143516390a1959051 1 9 (69090869623711) box18909_10_gram194 box18909_10_gram195
private theorem box18909_10_gram193_checked : box18909_10_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram192_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram193_run box18909_10_gram193_left_eq box18909_10_gram193_right_eq box18909_10_gram194_checked box18909_10_gram195_checked

private def box18909_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram192_right.bind (run row18909Orientation.signs 21 0xa19576a1a971a195a971a195a971a195619561526532a9717251639063954395a1957593659354919051))).map Grid.toRows)
private def box18909_10_gram196_run0 : Option (Grid 12) := box18909_10_gram196_run0Rows.map Grid.ofRows
private theorem box18909_10_gram196_run0_eq : (box18909_10_gram192_right.bind (run row18909Orientation.signs 21 0xa19576a1a971a195a971a195a971a195619561526532a9717251639063954395a1957593659354919051)) = box18909_10_gram196_run0 := by decide +kernel

private theorem box18909_10_gram196_run : box18909_10_gram192_right.bind (run row18909Orientation.signs 21 0xa19576a1a971a195a971a195a971a195619561526532a9717251639063954395a1957593659354919051) = box18909_10_gram196_run0 :=
  box18909_10_gram196_run0_eq

private def box18909_10_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram196_run0 0 0 1 9 (69090869623711) false).map Grid.toRows)
private def box18909_10_gram196_left : Option (Grid 12) := box18909_10_gram196_leftRows.map Grid.ofRows
private theorem box18909_10_gram196_left_eq : splitChild? row18909Orientation.signs box18909_10_gram196_run0 0 0 1 9 (69090869623711) false = box18909_10_gram196_left := by decide +kernel

private def box18909_10_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram196_run0 0 0 1 9 (69090869623711) true).map Grid.toRows)
private def box18909_10_gram196_right : Option (Grid 12) := box18909_10_gram196_rightRows.map Grid.ofRows
private theorem box18909_10_gram196_right_eq : splitChild? row18909Orientation.signs box18909_10_gram196_run0 0 0 1 9 (69090869623711) true = box18909_10_gram196_right := by decide +kernel

private def box18909_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram196_left.bind (run row18909Orientation.signs 32 0x91626152653221303210219692a56194647264a172a1a6917691a491a971a45142314296a1956195647575937293719392536152653275a176917491549153914391a2917291a9719251))).map Grid.toRows)
private def box18909_10_gram197_run0 : Option (Grid 12) := box18909_10_gram197_run0Rows.map Grid.ofRows
private theorem box18909_10_gram197_run0_eq : (box18909_10_gram196_left.bind (run row18909Orientation.signs 32 0x91626152653221303210219692a56194647264a172a1a6917691a491a971a45142314296a1956195647575937293719392536152653275a176917491549153914391a2917291a9719251)) = box18909_10_gram197_run0 := by decide +kernel

private def box18909_10_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram197_run0.bind (run row18909Orientation.signs 5 0x91626152653221303210))).map Grid.toRows)
private def box18909_10_gram197_run32 : Option (Grid 12) := box18909_10_gram197_run32Rows.map Grid.ofRows
private theorem box18909_10_gram197_run32_eq : (box18909_10_gram197_run0.bind (run row18909Orientation.signs 5 0x91626152653221303210)) = box18909_10_gram197_run32 := by decide +kernel

private theorem box18909_10_gram197_run : box18909_10_gram196_left.bind (run row18909Orientation.signs 37 0x91626152653221303210219692a56194647264a172a1a6917691a491a971a45142314296a1956195647575937293719392536152653275a176917491549153914391a2917291a9719251) = box18909_10_gram197_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x91626152653221303210219692a56194647264a172a1a6917691a491a971a45142314296a1956195647575937293719392536152653275a176917491549153914391a2917291a9719251 box18909_10_gram197_run0_eq (box18909_10_gram197_run32_eq)

def box18909_10_gram197 : Tree 12 := .close 37 0x91626152653221303210219692a56194647264a172a1a6917691a491a971a45142314296a1956195647575937293719392536152653275a176917491549153914391a2917291a9719251
private theorem box18909_10_gram197_checked : box18909_10_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram196_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram197_run (by decide +kernel)

private def box18909_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram196_right.bind (run row18909Orientation.signs 22 0x6152653265916391213032102196639561956194645361526532639153416390619464539253549143919051))).map Grid.toRows)
private def box18909_10_gram198_run0 : Option (Grid 12) := box18909_10_gram198_run0Rows.map Grid.ofRows
private theorem box18909_10_gram198_run0_eq : (box18909_10_gram196_right.bind (run row18909Orientation.signs 22 0x6152653265916391213032102196639561956194645361526532639153416390619464539253549143919051)) = box18909_10_gram198_run0 := by decide +kernel

private theorem box18909_10_gram198_run : box18909_10_gram196_right.bind (run row18909Orientation.signs 22 0x6152653265916391213032102196639561956194645361526532639153416390619464539253549143919051) = box18909_10_gram198_run0 :=
  box18909_10_gram198_run0_eq

def box18909_10_gram198 : Tree 12 := .close 22 0x6152653265916391213032102196639561956194645361526532639153416390619464539253549143919051
private theorem box18909_10_gram198_checked : box18909_10_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram196_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram198_run (by decide +kernel)

def box18909_10_gram196 : Tree 12 := .split 21 0xa19576a1a971a195a971a195a971a195619561526532a9717251639063954395a1957593659354919051 1 9 (69090869623711) box18909_10_gram197 box18909_10_gram198
private theorem box18909_10_gram196_checked : box18909_10_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram192_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram196_run box18909_10_gram196_left_eq box18909_10_gram196_right_eq box18909_10_gram197_checked box18909_10_gram198_checked

def box18909_10_gram192 : Tree 12 := .split 2 0x71936390 5 9 (81622267034057) box18909_10_gram193 box18909_10_gram196
private theorem box18909_10_gram192_checked : box18909_10_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram188_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram192_run box18909_10_gram192_left_eq box18909_10_gram192_right_eq box18909_10_gram193_checked box18909_10_gram196_checked

def box18909_10_gram188 : Tree 12 := .split 2 0x54919051 3 9 (-93197953583197) box18909_10_gram189 box18909_10_gram192
private theorem box18909_10_gram188_checked : box18909_10_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram176_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram188_run box18909_10_gram188_left_eq box18909_10_gram188_right_eq box18909_10_gram189_checked box18909_10_gram192_checked

def box18909_10_gram176 : Tree 12 := .split 1 0x9051 1 9 (54195819370557) box18909_10_gram177 box18909_10_gram188
theorem box18909_10_gram176_checked : box18909_10_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram175_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram176_run box18909_10_gram176_left_eq box18909_10_gram176_right_eq box18909_10_gram177_checked box18909_10_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
