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
private def box18909_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram179_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_11_gram180_run0 : Option (Grid 12) := box18909_11_gram180_run0Rows.map Grid.ofRows
private theorem box18909_11_gram180_run0_eq : (box18909_11_gram179_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_11_gram180_run0 := by decide +kernel

private theorem box18909_11_gram180_run : box18909_11_gram179_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_11_gram180_run0 :=
  box18909_11_gram180_run0_eq

private def box18909_11_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram180_run0 0 0 1 9 (55013483816505) false).map Grid.toRows)
private def box18909_11_gram180_left : Option (Grid 12) := box18909_11_gram180_leftRows.map Grid.ofRows
private theorem box18909_11_gram180_left_eq : splitChild? row18909Orientation.signs box18909_11_gram180_run0 0 0 1 9 (55013483816505) false = box18909_11_gram180_left := by decide +kernel

private def box18909_11_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram180_run0 0 0 1 9 (55013483816505) true).map Grid.toRows)
private def box18909_11_gram180_right : Option (Grid 12) := box18909_11_gram180_rightRows.map Grid.ofRows
private theorem box18909_11_gram180_right_eq : splitChild? row18909Orientation.signs box18909_11_gram180_run0 0 0 1 9 (55013483816505) true = box18909_11_gram180_right := by decide +kernel

private def box18909_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram180_left.bind (run row18909Orientation.signs 3 0x425154919031))).map Grid.toRows)
private def box18909_11_gram181_run0 : Option (Grid 12) := box18909_11_gram181_run0Rows.map Grid.ofRows
private theorem box18909_11_gram181_run0_eq : (box18909_11_gram180_left.bind (run row18909Orientation.signs 3 0x425154919031)) = box18909_11_gram181_run0 := by decide +kernel

private theorem box18909_11_gram181_run : box18909_11_gram180_left.bind (run row18909Orientation.signs 3 0x425154919031) = box18909_11_gram181_run0 :=
  box18909_11_gram181_run0_eq

private def box18909_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram181_run0 0 0 3 9 (-94017899261327) false).map Grid.toRows)
private def box18909_11_gram181_left : Option (Grid 12) := box18909_11_gram181_leftRows.map Grid.ofRows
private theorem box18909_11_gram181_left_eq : splitChild? row18909Orientation.signs box18909_11_gram181_run0 0 0 3 9 (-94017899261327) false = box18909_11_gram181_left := by decide +kernel

private def box18909_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram181_run0 0 0 3 9 (-94017899261327) true).map Grid.toRows)
private def box18909_11_gram181_right : Option (Grid 12) := box18909_11_gram181_rightRows.map Grid.ofRows
private theorem box18909_11_gram181_right_eq : splitChild? row18909Orientation.signs box18909_11_gram181_run0 0 0 3 9 (-94017899261327) true = box18909_11_gram181_right := by decide +kernel

private def box18909_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram181_left.bind (run row18909Orientation.signs 8 0xa971a195a97163906397a19571934391))).map Grid.toRows)
private def box18909_11_gram182_run0 : Option (Grid 12) := box18909_11_gram182_run0Rows.map Grid.ofRows
private theorem box18909_11_gram182_run0_eq : (box18909_11_gram181_left.bind (run row18909Orientation.signs 8 0xa971a195a97163906397a19571934391)) = box18909_11_gram182_run0 := by decide +kernel

private theorem box18909_11_gram182_run : box18909_11_gram181_left.bind (run row18909Orientation.signs 8 0xa971a195a97163906397a19571934391) = box18909_11_gram182_run0 :=
  box18909_11_gram182_run0_eq

private def box18909_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram182_run0 0 0 5 9 (83129491485115) false).map Grid.toRows)
private def box18909_11_gram182_left : Option (Grid 12) := box18909_11_gram182_leftRows.map Grid.ofRows
private theorem box18909_11_gram182_left_eq : splitChild? row18909Orientation.signs box18909_11_gram182_run0 0 0 5 9 (83129491485115) false = box18909_11_gram182_left := by decide +kernel

private def box18909_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram182_run0 0 0 5 9 (83129491485115) true).map Grid.toRows)
private def box18909_11_gram182_right : Option (Grid 12) := box18909_11_gram182_rightRows.map Grid.ofRows
private theorem box18909_11_gram182_right_eq : splitChild? row18909Orientation.signs box18909_11_gram182_run0 0 0 5 9 (83129491485115) true = box18909_11_gram182_right := by decide +kernel

private def box18909_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram182_left.bind (run row18909Orientation.signs 30 0x605250312130321053976395219592a5653275a1a971321053976395a1952153653275a1a971a251925153976395a19575936152653275a1a971a195))).map Grid.toRows)
private def box18909_11_gram183_run0 : Option (Grid 12) := box18909_11_gram183_run0Rows.map Grid.ofRows
private theorem box18909_11_gram183_run0_eq : (box18909_11_gram182_left.bind (run row18909Orientation.signs 30 0x605250312130321053976395219592a5653275a1a971321053976395a1952153653275a1a971a251925153976395a19575936152653275a1a971a195)) = box18909_11_gram183_run0 := by decide +kernel

private theorem box18909_11_gram183_run : box18909_11_gram182_left.bind (run row18909Orientation.signs 30 0x605250312130321053976395219592a5653275a1a971321053976395a1952153653275a1a971a251925153976395a19575936152653275a1a971a195) = box18909_11_gram183_run0 :=
  box18909_11_gram183_run0_eq

private def box18909_11_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram183_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram183_left : Option (Grid 12) := box18909_11_gram183_leftRows.map Grid.ofRows
private theorem box18909_11_gram183_left_eq : splitChild? row18909Orientation.signs box18909_11_gram183_run0 0 0 1 9 (40254727110801) false = box18909_11_gram183_left := by decide +kernel

private def box18909_11_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram183_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram183_right : Option (Grid 12) := box18909_11_gram183_rightRows.map Grid.ofRows
private theorem box18909_11_gram183_right_eq : splitChild? row18909Orientation.signs box18909_11_gram183_run0 0 0 1 9 (40254727110801) true = box18909_11_gram183_right := by decide +kernel

private def box18909_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram183_left.bind (run row18909Orientation.signs 32 0xa632a691a680321086ba63bab3a8a397a8b66395a19521958653a052653260a1a691a391a291a971a95192518541a831a031503121303210a39792a56395a1956195719321538143a0526532a8915491a39153914391a291a971a95198313210))).map Grid.toRows)
private def box18909_11_gram184_run0 : Option (Grid 12) := box18909_11_gram184_run0Rows.map Grid.ofRows
private theorem box18909_11_gram184_run0_eq : (box18909_11_gram183_left.bind (run row18909Orientation.signs 32 0xa632a691a680321086ba63bab3a8a397a8b66395a19521958653a052653260a1a691a391a291a971a95192518541a831a031503121303210a39792a56395a1956195719321538143a0526532a8915491a39153914391a291a971a95198313210)) = box18909_11_gram184_run0 := by decide +kernel

private def box18909_11_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram184_run0.bind (run row18909Orientation.signs 16 0xa632a691a680321086ba63bab3a8a397a8b66395a19521958653a052653260a1))).map Grid.toRows)
private def box18909_11_gram184_run32 : Option (Grid 12) := box18909_11_gram184_run32Rows.map Grid.ofRows
private theorem box18909_11_gram184_run32_eq : (box18909_11_gram184_run0.bind (run row18909Orientation.signs 16 0xa632a691a680321086ba63bab3a8a397a8b66395a19521958653a052653260a1)) = box18909_11_gram184_run32 := by decide +kernel

private theorem box18909_11_gram184_run : box18909_11_gram183_left.bind (run row18909Orientation.signs 48 0xa632a691a680321086ba63bab3a8a397a8b66395a19521958653a052653260a1a691a391a291a971a95192518541a831a031503121303210a39792a56395a1956195719321538143a0526532a8915491a39153914391a291a971a95198313210) = box18909_11_gram184_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0xa632a691a680321086ba63bab3a8a397a8b66395a19521958653a052653260a1a691a391a291a971a95192518541a831a031503121303210a39792a56395a1956195719321538143a0526532a8915491a39153914391a291a971a95198313210 box18909_11_gram184_run0_eq (box18909_11_gram184_run32_eq)

def box18909_11_gram184 : Tree 12 := .close 48 0xa632a691a680321086ba63bab3a8a397a8b66395a19521958653a052653260a1a691a391a291a971a95192518541a831a031503121303210a39792a56395a1956195719321538143a0526532a8915491a39153914391a291a971a95198313210
private theorem box18909_11_gram184_checked : box18909_11_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram183_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram184_run (by decide +kernel)

private def box18909_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram183_right.bind (run row18909Orientation.signs 16 0x6152653265916321532121303210219663956195619464536532549143913210))).map Grid.toRows)
private def box18909_11_gram185_run0 : Option (Grid 12) := box18909_11_gram185_run0Rows.map Grid.ofRows
private theorem box18909_11_gram185_run0_eq : (box18909_11_gram183_right.bind (run row18909Orientation.signs 16 0x6152653265916321532121303210219663956195619464536532549143913210)) = box18909_11_gram185_run0 := by decide +kernel

private theorem box18909_11_gram185_run : box18909_11_gram183_right.bind (run row18909Orientation.signs 16 0x6152653265916321532121303210219663956195619464536532549143913210) = box18909_11_gram185_run0 :=
  box18909_11_gram185_run0_eq

def box18909_11_gram185 : Tree 12 := .close 16 0x6152653265916321532121303210219663956195619464536532549143913210
private theorem box18909_11_gram185_checked : box18909_11_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram183_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram185_run (by decide +kernel)

def box18909_11_gram183 : Tree 12 := .split 30 0x605250312130321053976395219592a5653275a1a971321053976395a1952153653275a1a971a251925153976395a19575936152653275a1a971a195 1 9 (40254727110801) box18909_11_gram184 box18909_11_gram185
private theorem box18909_11_gram183_checked : box18909_11_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram182_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram183_run box18909_11_gram183_left_eq box18909_11_gram183_right_eq box18909_11_gram184_checked box18909_11_gram185_checked

private def box18909_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram182_right.bind (run row18909Orientation.signs 32 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a56395a1952195a052653275a1a971a951a03121303210a397539792a56395a1952195a2538143653275a143a1a971a95121303210a397539792a5a395a1952195a971a951a8402130a210321092a5a495a1952195a05275a1a291a971a951a0316390a39792a5a195a291a971a951a451a1956195a0525491a291a95192519051))).map Grid.toRows)
private def box18909_11_gram186_run0 : Option (Grid 12) := box18909_11_gram186_run0Rows.map Grid.ofRows
private theorem box18909_11_gram186_run0_eq : (box18909_11_gram182_right.bind (run row18909Orientation.signs 32 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a56395a1952195a052653275a1a971a951a03121303210a397539792a56395a1952195a2538143653275a143a1a971a95121303210a397539792a5a395a1952195a971a951a8402130a210321092a5a495a1952195a05275a1a291a971a951a0316390a39792a5a195a291a971a951a451a1956195a0525491a291a95192519051)) = box18909_11_gram186_run0 := by decide +kernel

private def box18909_11_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram186_run0.bind (run row18909Orientation.signs 32 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a56395a1952195a052653275a1a971a951a03121303210a397539792a56395a1952195a2538143653275a143a1a971a95121303210a397539792a5a395a1952195))).map Grid.toRows)
private def box18909_11_gram186_run32 : Option (Grid 12) := box18909_11_gram186_run32Rows.map Grid.ofRows
private theorem box18909_11_gram186_run32_eq : (box18909_11_gram186_run0.bind (run row18909Orientation.signs 32 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a56395a1952195a052653275a1a971a951a03121303210a397539792a56395a1952195a2538143653275a143a1a971a95121303210a397539792a5a395a1952195)) = box18909_11_gram186_run32 := by decide +kernel

private def box18909_11_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram186_run32.bind (run row18909Orientation.signs 32 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a5))).map Grid.toRows)
private def box18909_11_gram186_run64 : Option (Grid 12) := box18909_11_gram186_run64Rows.map Grid.ofRows
private theorem box18909_11_gram186_run64_eq : (box18909_11_gram186_run32.bind (run row18909Orientation.signs 32 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a5)) = box18909_11_gram186_run64 := by decide +kernel

private def box18909_11_gram186_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram186_run64.bind (run row18909Orientation.signs 32 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1))).map Grid.toRows)
private def box18909_11_gram186_run96 : Option (Grid 12) := box18909_11_gram186_run96Rows.map Grid.ofRows
private theorem box18909_11_gram186_run96_eq : (box18909_11_gram186_run64.bind (run row18909Orientation.signs 32 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1)) = box18909_11_gram186_run96 := by decide +kernel

private def box18909_11_gram186_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram186_run96.bind (run row18909Orientation.signs 16 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a951))).map Grid.toRows)
private def box18909_11_gram186_run128 : Option (Grid 12) := box18909_11_gram186_run128Rows.map Grid.ofRows
private theorem box18909_11_gram186_run128_eq : (box18909_11_gram186_run96.bind (run row18909Orientation.signs 16 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a951)) = box18909_11_gram186_run128 := by decide +kernel

private theorem box18909_11_gram186_run : box18909_11_gram182_right.bind (run row18909Orientation.signs 144 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a56395a1952195a052653275a1a971a951a03121303210a397539792a56395a1952195a2538143653275a143a1a971a95121303210a397539792a5a395a1952195a971a951a8402130a210321092a5a495a1952195a05275a1a291a971a951a0316390a39792a5a195a291a971a951a451a1956195a0525491a291a95192519051) = box18909_11_gram186_run128 :=
  run_from_eq row18909Orientation.signs 32 112 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a56395a1952195a052653275a1a971a951a03121303210a397539792a56395a1952195a2538143653275a143a1a971a95121303210a397539792a5a395a1952195a971a951a8402130a210321092a5a495a1952195a05275a1a291a971a951a0316390a39792a5a195a291a971a951a451a1956195a0525491a291a95192519051 box18909_11_gram186_run0_eq (run_from_eq row18909Orientation.signs 32 80 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a56395a1952195a052653275a1a971a951a03121303210a397539792a56395a1952195a2538143653275a143a1a971a95121303210a397539792a5a395a1952195 box18909_11_gram186_run32_eq (run_from_eq row18909Orientation.signs 32 48 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a5 box18909_11_gram186_run64_eq (run_from_eq row18909Orientation.signs 32 16 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1 box18909_11_gram186_run96_eq (box18909_11_gram186_run128_eq))))

private def box18909_11_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram186_run128 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram186_left : Option (Grid 12) := box18909_11_gram186_leftRows.map Grid.ofRows
private theorem box18909_11_gram186_left_eq : splitChild? row18909Orientation.signs box18909_11_gram186_run128 0 0 1 9 (40254727110801) false = box18909_11_gram186_left := by decide +kernel

private def box18909_11_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram186_run128 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram186_right : Option (Grid 12) := box18909_11_gram186_rightRows.map Grid.ofRows
private theorem box18909_11_gram186_right_eq : splitChild? row18909Orientation.signs box18909_11_gram186_run128 0 0 1 9 (40254727110801) true = box18909_11_gram186_right := by decide +kernel

private def box18909_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram186_left.bind (run row18909Orientation.signs 5 0xa97393a1a391a951a931))).map Grid.toRows)
private def box18909_11_gram187_run0 : Option (Grid 12) := box18909_11_gram187_run0Rows.map Grid.ofRows
private theorem box18909_11_gram187_run0_eq : (box18909_11_gram186_left.bind (run row18909Orientation.signs 5 0xa97393a1a391a951a931)) = box18909_11_gram187_run0 := by decide +kernel

private theorem box18909_11_gram187_run : box18909_11_gram186_left.bind (run row18909Orientation.signs 5 0xa97393a1a391a951a931) = box18909_11_gram187_run0 :=
  box18909_11_gram187_run0_eq

def box18909_11_gram187 : Tree 12 := .close 5 0xa97393a1a391a951a931
private theorem box18909_11_gram187_checked : box18909_11_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram186_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram187_run (by decide +kernel)

private def box18909_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram186_right.bind (run row18909Orientation.signs 32 0x106363a260a2a691a971a951a031a210321063bab3a8a397a8b6219692a5a1956194719364536152a0526532a69186915491a971a951a831a0312130a3103210))).map Grid.toRows)
private def box18909_11_gram188_run0 : Option (Grid 12) := box18909_11_gram188_run0Rows.map Grid.ofRows
private theorem box18909_11_gram188_run0_eq : (box18909_11_gram186_right.bind (run row18909Orientation.signs 32 0x106363a260a2a691a971a951a031a210321063bab3a8a397a8b6219692a5a1956194719364536152a0526532a69186915491a971a951a831a0312130a3103210)) = box18909_11_gram188_run0 := by decide +kernel

private theorem box18909_11_gram188_run : box18909_11_gram186_right.bind (run row18909Orientation.signs 32 0x106363a260a2a691a971a951a031a210321063bab3a8a397a8b6219692a5a1956194719364536152a0526532a69186915491a971a951a831a0312130a3103210) = box18909_11_gram188_run0 :=
  box18909_11_gram188_run0_eq

def box18909_11_gram188 : Tree 12 := .close 32 0x106363a260a2a691a971a951a031a210321063bab3a8a397a8b6219692a5a1956194719364536152a0526532a69186915491a971a951a831a0312130a3103210
private theorem box18909_11_gram188_checked : box18909_11_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram186_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram188_run (by decide +kernel)

def box18909_11_gram186 : Tree 12 := .split 144 0x86baa3976395a195219598a381a371a38653a2536152a0526532a691a971a9518541a831a0312130a3103210a397539792a56395a195219571a3a2536152a052653275a1a971a951a031a3103210a397539792a56395a195a253a052653275a1a971a951a0312130321053976395219571a3a253653275a12130a3103210a39792a56395a1952195a0526532a253a971a951a0312130a3103210a397539792a56395a1952195a052653275a1a971a951a03121303210a397539792a56395a1952195a2538143653275a143a1a971a95121303210a397539792a5a395a1952195a971a951a8402130a210321092a5a495a1952195a05275a1a291a971a951a0316390a39792a5a195a291a971a951a451a1956195a0525491a291a95192519051 1 9 (40254727110801) box18909_11_gram187 box18909_11_gram188
private theorem box18909_11_gram186_checked : box18909_11_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram182_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram186_run box18909_11_gram186_left_eq box18909_11_gram186_right_eq box18909_11_gram187_checked box18909_11_gram188_checked

def box18909_11_gram182 : Tree 12 := .split 8 0xa971a195a97163906397a19571934391 5 9 (83129491485115) box18909_11_gram183 box18909_11_gram186
private theorem box18909_11_gram182_checked : box18909_11_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram181_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram182_run box18909_11_gram182_left_eq box18909_11_gram182_right_eq box18909_11_gram183_checked box18909_11_gram186_checked

private def box18909_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram181_right.bind (run row18909Orientation.signs 32 0x21939251923121303210219392519231213032102193a9719251923121303210a1952193a9719251923121303210a195219392519231219321303210219374919251639092302130321065932153539190316390))).map Grid.toRows)
private def box18909_11_gram189_run0 : Option (Grid 12) := box18909_11_gram189_run0Rows.map Grid.ofRows
private theorem box18909_11_gram189_run0_eq : (box18909_11_gram181_right.bind (run row18909Orientation.signs 32 0x21939251923121303210219392519231213032102193a9719251923121303210a1952193a9719251923121303210a195219392519231219321303210219374919251639092302130321065932153539190316390)) = box18909_11_gram189_run0 := by decide +kernel

private def box18909_11_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram189_run0.bind (run row18909Orientation.signs 10 0x2193925192312130321021939251923121303210))).map Grid.toRows)
private def box18909_11_gram189_run32 : Option (Grid 12) := box18909_11_gram189_run32Rows.map Grid.ofRows
private theorem box18909_11_gram189_run32_eq : (box18909_11_gram189_run0.bind (run row18909Orientation.signs 10 0x2193925192312130321021939251923121303210)) = box18909_11_gram189_run32 := by decide +kernel

private theorem box18909_11_gram189_run : box18909_11_gram181_right.bind (run row18909Orientation.signs 42 0x21939251923121303210219392519231213032102193a9719251923121303210a1952193a9719251923121303210a195219392519231219321303210219374919251639092302130321065932153539190316390) = box18909_11_gram189_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x21939251923121303210219392519231213032102193a9719251923121303210a1952193a9719251923121303210a195219392519231219321303210219374919251639092302130321065932153539190316390 box18909_11_gram189_run0_eq (box18909_11_gram189_run32_eq)

private def box18909_11_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram189_run32 0 0 5 9 (83129491485115) false).map Grid.toRows)
private def box18909_11_gram189_left : Option (Grid 12) := box18909_11_gram189_leftRows.map Grid.ofRows
private theorem box18909_11_gram189_left_eq : splitChild? row18909Orientation.signs box18909_11_gram189_run32 0 0 5 9 (83129491485115) false = box18909_11_gram189_left := by decide +kernel

private def box18909_11_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram189_run32 0 0 5 9 (83129491485115) true).map Grid.toRows)
private def box18909_11_gram189_right : Option (Grid 12) := box18909_11_gram189_rightRows.map Grid.ofRows
private theorem box18909_11_gram189_right_eq : splitChild? row18909Orientation.signs box18909_11_gram189_run32 0 0 5 9 (83129491485115) true = box18909_11_gram189_right := by decide +kernel

private def box18909_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram189_left.bind (run row18909Orientation.signs 9 0x639521939253615265325391925121303210))).map Grid.toRows)
private def box18909_11_gram190_run0 : Option (Grid 12) := box18909_11_gram190_run0Rows.map Grid.ofRows
private theorem box18909_11_gram190_run0_eq : (box18909_11_gram189_left.bind (run row18909Orientation.signs 9 0x639521939253615265325391925121303210)) = box18909_11_gram190_run0 := by decide +kernel

private theorem box18909_11_gram190_run : box18909_11_gram189_left.bind (run row18909Orientation.signs 9 0x639521939253615265325391925121303210) = box18909_11_gram190_run0 :=
  box18909_11_gram190_run0_eq

private def box18909_11_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram190_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram190_left : Option (Grid 12) := box18909_11_gram190_leftRows.map Grid.ofRows
private theorem box18909_11_gram190_left_eq : splitChild? row18909Orientation.signs box18909_11_gram190_run0 0 0 1 9 (40254727110801) false = box18909_11_gram190_left := by decide +kernel

private def box18909_11_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram190_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram190_right : Option (Grid 12) := box18909_11_gram190_rightRows.map Grid.ofRows
private theorem box18909_11_gram190_right_eq : splitChild? row18909Orientation.signs box18909_11_gram190_run0 0 0 1 9 (40254727110801) true = box18909_11_gram190_right := by decide +kernel

private def box18909_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram190_left.bind (run row18909Orientation.signs 22 0x6183865385438143639261929152329192518541923193214321213032104296619564932193639292519231))).map Grid.toRows)
private def box18909_11_gram191_run0 : Option (Grid 12) := box18909_11_gram191_run0Rows.map Grid.ofRows
private theorem box18909_11_gram191_run0_eq : (box18909_11_gram190_left.bind (run row18909Orientation.signs 22 0x6183865385438143639261929152329192518541923193214321213032104296619564932193639292519231)) = box18909_11_gram191_run0 := by decide +kernel

private theorem box18909_11_gram191_run : box18909_11_gram190_left.bind (run row18909Orientation.signs 22 0x6183865385438143639261929152329192518541923193214321213032104296619564932193639292519231) = box18909_11_gram191_run0 :=
  box18909_11_gram191_run0_eq

def box18909_11_gram191 : Tree 12 := .close 22 0x6183865385438143639261929152329192518541923193214321213032104296619564932193639292519231
private theorem box18909_11_gram191_checked : box18909_11_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram190_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram191_run (by decide +kernel)

private def box18909_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram190_right.bind (run row18909Orientation.signs 22 0x6194619291629132926164519231213032102196619464539253639261926532549153914391925121303210))).map Grid.toRows)
private def box18909_11_gram192_run0 : Option (Grid 12) := box18909_11_gram192_run0Rows.map Grid.ofRows
private theorem box18909_11_gram192_run0_eq : (box18909_11_gram190_right.bind (run row18909Orientation.signs 22 0x6194619291629132926164519231213032102196619464539253639261926532549153914391925121303210)) = box18909_11_gram192_run0 := by decide +kernel

private theorem box18909_11_gram192_run : box18909_11_gram190_right.bind (run row18909Orientation.signs 22 0x6194619291629132926164519231213032102196619464539253639261926532549153914391925121303210) = box18909_11_gram192_run0 :=
  box18909_11_gram192_run0_eq

def box18909_11_gram192 : Tree 12 := .close 22 0x6194619291629132926164519231213032102196619464539253639261926532549153914391925121303210
private theorem box18909_11_gram192_checked : box18909_11_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram190_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram192_run (by decide +kernel)

def box18909_11_gram190 : Tree 12 := .split 9 0x639521939253615265325391925121303210 1 9 (40254727110801) box18909_11_gram191 box18909_11_gram192
private theorem box18909_11_gram190_checked : box18909_11_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram189_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram190_run box18909_11_gram190_left_eq box18909_11_gram190_right_eq box18909_11_gram191_checked box18909_11_gram192_checked

private def box18909_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram189_right.bind (run row18909Orientation.signs 32 0x219661946493913263214321213032104296219661946192643291329251923142314321213032104296219363926472913272a176916491a2917291a9719251923142312130321042966395a195619564932193639261926152653272a1a291a9519251923121303210))).map Grid.toRows)
private def box18909_11_gram193_run0 : Option (Grid 12) := box18909_11_gram193_run0Rows.map Grid.ofRows
private theorem box18909_11_gram193_run0_eq : (box18909_11_gram189_right.bind (run row18909Orientation.signs 32 0x219661946493913263214321213032104296219661946192643291329251923142314321213032104296219363926472913272a176916491a2917291a9719251923142312130321042966395a195619564932193639261926152653272a1a291a9519251923121303210)) = box18909_11_gram193_run0 := by decide +kernel

private def box18909_11_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram193_run0.bind (run row18909Orientation.signs 21 0x219661946493913263214321213032104296219661946192643291329251923142314321213032104296))).map Grid.toRows)
private def box18909_11_gram193_run32 : Option (Grid 12) := box18909_11_gram193_run32Rows.map Grid.ofRows
private theorem box18909_11_gram193_run32_eq : (box18909_11_gram193_run0.bind (run row18909Orientation.signs 21 0x219661946493913263214321213032104296219661946192643291329251923142314321213032104296)) = box18909_11_gram193_run32 := by decide +kernel

private theorem box18909_11_gram193_run : box18909_11_gram189_right.bind (run row18909Orientation.signs 53 0x219661946493913263214321213032104296219661946192643291329251923142314321213032104296219363926472913272a176916491a2917291a9719251923142312130321042966395a195619564932193639261926152653272a1a291a9519251923121303210) = box18909_11_gram193_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x219661946493913263214321213032104296219661946192643291329251923142314321213032104296219363926472913272a176916491a2917291a9719251923142312130321042966395a195619564932193639261926152653272a1a291a9519251923121303210 box18909_11_gram193_run0_eq (box18909_11_gram193_run32_eq)

def box18909_11_gram193 : Tree 12 := .close 53 0x219661946493913263214321213032104296219661946192643291329251923142314321213032104296219363926472913272a176916491a2917291a9719251923142312130321042966395a195619564932193639261926152653272a1a291a9519251923121303210
private theorem box18909_11_gram193_checked : box18909_11_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram189_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram193_run (by decide +kernel)

def box18909_11_gram189 : Tree 12 := .split 42 0x21939251923121303210219392519231213032102193a9719251923121303210a1952193a9719251923121303210a195219392519231219321303210219374919251639092302130321065932153539190316390 5 9 (83129491485115) box18909_11_gram190 box18909_11_gram193
private theorem box18909_11_gram189_checked : box18909_11_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram181_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram189_run box18909_11_gram189_left_eq box18909_11_gram189_right_eq box18909_11_gram190_checked box18909_11_gram193_checked

def box18909_11_gram181 : Tree 12 := .split 3 0x425154919031 3 9 (-94017899261327) box18909_11_gram182 box18909_11_gram189
private theorem box18909_11_gram181_checked : box18909_11_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram180_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram181_run box18909_11_gram181_left_eq box18909_11_gram181_right_eq box18909_11_gram182_checked box18909_11_gram189_checked

private def box18909_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram180_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_11_gram194_run0 : Option (Grid 12) := box18909_11_gram194_run0Rows.map Grid.ofRows
private theorem box18909_11_gram194_run0_eq : (box18909_11_gram180_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_11_gram194_run0 := by decide +kernel

private theorem box18909_11_gram194_run : box18909_11_gram180_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_11_gram194_run0 :=
  box18909_11_gram194_run0_eq

private def box18909_11_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram194_run0 0 0 3 9 (-94017899261327) false).map Grid.toRows)
private def box18909_11_gram194_left : Option (Grid 12) := box18909_11_gram194_leftRows.map Grid.ofRows
private theorem box18909_11_gram194_left_eq : splitChild? row18909Orientation.signs box18909_11_gram194_run0 0 0 3 9 (-94017899261327) false = box18909_11_gram194_left := by decide +kernel

private def box18909_11_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram194_run0 0 0 3 9 (-94017899261327) true).map Grid.toRows)
private def box18909_11_gram194_right : Option (Grid 12) := box18909_11_gram194_rightRows.map Grid.ofRows
private theorem box18909_11_gram194_right_eq : splitChild? row18909Orientation.signs box18909_11_gram194_run0 0 0 3 9 (-94017899261327) true = box18909_11_gram194_right := by decide +kernel

private def box18909_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram194_left.bind (run row18909Orientation.signs 3 0x639743919031))).map Grid.toRows)
private def box18909_11_gram195_run0 : Option (Grid 12) := box18909_11_gram195_run0Rows.map Grid.ofRows
private theorem box18909_11_gram195_run0_eq : (box18909_11_gram194_left.bind (run row18909Orientation.signs 3 0x639743919031)) = box18909_11_gram195_run0 := by decide +kernel

private theorem box18909_11_gram195_run : box18909_11_gram194_left.bind (run row18909Orientation.signs 3 0x639743919031) = box18909_11_gram195_run0 :=
  box18909_11_gram195_run0_eq

private def box18909_11_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram195_run0 0 0 5 9 (83129491485115) false).map Grid.toRows)
private def box18909_11_gram195_left : Option (Grid 12) := box18909_11_gram195_leftRows.map Grid.ofRows
private theorem box18909_11_gram195_left_eq : splitChild? row18909Orientation.signs box18909_11_gram195_run0 0 0 5 9 (83129491485115) false = box18909_11_gram195_left := by decide +kernel

private def box18909_11_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram195_run0 0 0 5 9 (83129491485115) true).map Grid.toRows)
private def box18909_11_gram195_right : Option (Grid 12) := box18909_11_gram195_rightRows.map Grid.ofRows
private theorem box18909_11_gram195_right_eq : splitChild? row18909Orientation.signs box18909_11_gram195_run0 0 0 5 9 (83129491485115) true = box18909_11_gram195_right := by decide +kernel

private def box18909_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram195_left.bind (run row18909Orientation.signs 19 0x6152653265916321213032102196639561956194645392536532639561526532549153916390))).map Grid.toRows)
private def box18909_11_gram196_run0 : Option (Grid 12) := box18909_11_gram196_run0Rows.map Grid.ofRows
private theorem box18909_11_gram196_run0_eq : (box18909_11_gram195_left.bind (run row18909Orientation.signs 19 0x6152653265916321213032102196639561956194645392536532639561526532549153916390)) = box18909_11_gram196_run0 := by decide +kernel

private theorem box18909_11_gram196_run : box18909_11_gram195_left.bind (run row18909Orientation.signs 19 0x6152653265916321213032102196639561956194645392536532639561526532549153916390) = box18909_11_gram196_run0 :=
  box18909_11_gram196_run0_eq

def box18909_11_gram196 : Tree 12 := .close 19 0x6152653265916321213032102196639561956194645392536532639561526532549153916390
private theorem box18909_11_gram196_checked : box18909_11_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram195_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram196_run (by decide +kernel)

private def box18909_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram195_right.bind (run row18909Orientation.signs 32 0x219663956195916592536532926163212130321021966395619592536532639192612130321053972196639561956194653275a16391926164516395a1956195619464539253615265326391a9712130321053976395619464532153653275a153976395a19563902130321021536052653275a1a97150312130321053976395a195215375a1a9715397a19575a1a971a195a971a195a9716390a195a9757593759154919051))).map Grid.toRows)
private def box18909_11_gram197_run0 : Option (Grid 12) := box18909_11_gram197_run0Rows.map Grid.ofRows
private theorem box18909_11_gram197_run0_eq : (box18909_11_gram195_right.bind (run row18909Orientation.signs 32 0x219663956195916592536532926163212130321021966395619592536532639192612130321053972196639561956194653275a16391926164516395a1956195619464539253615265326391a9712130321053976395619464532153653275a153976395a19563902130321021536052653275a1a97150312130321053976395a195215375a1a9715397a19575a1a971a195a971a195a9716390a195a9757593759154919051)) = box18909_11_gram197_run0 := by decide +kernel

private def box18909_11_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram197_run0.bind (run row18909Orientation.signs 32 0x219663956195916592536532926163212130321021966395619592536532639192612130321053972196639561956194653275a16391926164516395a1956195619464539253615265326391a9712130321053976395619464532153653275a153976395a195))).map Grid.toRows)
private def box18909_11_gram197_run32 : Option (Grid 12) := box18909_11_gram197_run32Rows.map Grid.ofRows
private theorem box18909_11_gram197_run32_eq : (box18909_11_gram197_run0.bind (run row18909Orientation.signs 32 0x219663956195916592536532926163212130321021966395619592536532639192612130321053972196639561956194653275a16391926164516395a1956195619464539253615265326391a9712130321053976395619464532153653275a153976395a195)) = box18909_11_gram197_run32 := by decide +kernel

private def box18909_11_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram197_run32.bind (run row18909Orientation.signs 19 0x2196639561959165925365329261632121303210219663956195925365326391926121303210))).map Grid.toRows)
private def box18909_11_gram197_run64 : Option (Grid 12) := box18909_11_gram197_run64Rows.map Grid.ofRows
private theorem box18909_11_gram197_run64_eq : (box18909_11_gram197_run32.bind (run row18909Orientation.signs 19 0x2196639561959165925365329261632121303210219663956195925365326391926121303210)) = box18909_11_gram197_run64 := by decide +kernel

private theorem box18909_11_gram197_run : box18909_11_gram195_right.bind (run row18909Orientation.signs 83 0x219663956195916592536532926163212130321021966395619592536532639192612130321053972196639561956194653275a16391926164516395a1956195619464539253615265326391a9712130321053976395619464532153653275a153976395a19563902130321021536052653275a1a97150312130321053976395a195215375a1a9715397a19575a1a971a195a971a195a9716390a195a9757593759154919051) = box18909_11_gram197_run64 :=
  run_from_eq row18909Orientation.signs 32 51 0x219663956195916592536532926163212130321021966395619592536532639192612130321053972196639561956194653275a16391926164516395a1956195619464539253615265326391a9712130321053976395619464532153653275a153976395a19563902130321021536052653275a1a97150312130321053976395a195215375a1a9715397a19575a1a971a195a971a195a9716390a195a9757593759154919051 box18909_11_gram197_run0_eq (run_from_eq row18909Orientation.signs 32 19 0x219663956195916592536532926163212130321021966395619592536532639192612130321053972196639561956194653275a16391926164516395a1956195619464539253615265326391a9712130321053976395619464532153653275a153976395a195 box18909_11_gram197_run32_eq (box18909_11_gram197_run64_eq))

private def box18909_11_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram197_run64 0 0 3 9 (-105438220737365) false).map Grid.toRows)
private def box18909_11_gram197_left : Option (Grid 12) := box18909_11_gram197_leftRows.map Grid.ofRows
private theorem box18909_11_gram197_left_eq : splitChild? row18909Orientation.signs box18909_11_gram197_run64 0 0 3 9 (-105438220737365) false = box18909_11_gram197_left := by decide +kernel

private def box18909_11_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram197_run64 0 0 3 9 (-105438220737365) true).map Grid.toRows)
private def box18909_11_gram197_right : Option (Grid 12) := box18909_11_gram197_rightRows.map Grid.ofRows
private theorem box18909_11_gram197_right_eq : splitChild? row18909Orientation.signs box18909_11_gram197_run64 0 0 3 9 (-105438220737365) true = box18909_11_gram197_right := by decide +kernel

private def box18909_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram197_left.bind (run row18909Orientation.signs 6 0x615265326591632121303210))).map Grid.toRows)
private def box18909_11_gram198_run0 : Option (Grid 12) := box18909_11_gram198_run0Rows.map Grid.ofRows
private theorem box18909_11_gram198_run0_eq : (box18909_11_gram197_left.bind (run row18909Orientation.signs 6 0x615265326591632121303210)) = box18909_11_gram198_run0 := by decide +kernel

private theorem box18909_11_gram198_run : box18909_11_gram197_left.bind (run row18909Orientation.signs 6 0x615265326591632121303210) = box18909_11_gram198_run0 :=
  box18909_11_gram198_run0_eq

def box18909_11_gram198 : Tree 12 := .close 6 0x615265326591632121303210
private theorem box18909_11_gram198_checked : box18909_11_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram197_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram198_run (by decide +kernel)

private def box18909_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram197_right.bind (run row18909Orientation.signs 6 0x615265326591632121303210))).map Grid.toRows)
private def box18909_11_gram199_run0 : Option (Grid 12) := box18909_11_gram199_run0Rows.map Grid.ofRows
private theorem box18909_11_gram199_run0_eq : (box18909_11_gram197_right.bind (run row18909Orientation.signs 6 0x615265326591632121303210)) = box18909_11_gram199_run0 := by decide +kernel

private theorem box18909_11_gram199_run : box18909_11_gram197_right.bind (run row18909Orientation.signs 6 0x615265326591632121303210) = box18909_11_gram199_run0 :=
  box18909_11_gram199_run0_eq

def box18909_11_gram199 : Tree 12 := .close 6 0x615265326591632121303210
private theorem box18909_11_gram199_checked : box18909_11_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram197_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram199_run (by decide +kernel)

def box18909_11_gram197 : Tree 12 := .split 83 0x219663956195916592536532926163212130321021966395619592536532639192612130321053972196639561956194653275a16391926164516395a1956195619464539253615265326391a9712130321053976395619464532153653275a153976395a19563902130321021536052653275a1a97150312130321053976395a195215375a1a9715397a19575a1a971a195a971a195a9716390a195a9757593759154919051 3 9 (-105438220737365) box18909_11_gram198 box18909_11_gram199
private theorem box18909_11_gram197_checked : box18909_11_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram195_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram197_run box18909_11_gram197_left_eq box18909_11_gram197_right_eq box18909_11_gram198_checked box18909_11_gram199_checked

def box18909_11_gram195 : Tree 12 := .split 3 0x639743919031 5 9 (83129491485115) box18909_11_gram196 box18909_11_gram197
private theorem box18909_11_gram195_checked : box18909_11_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram194_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram195_run box18909_11_gram195_left_eq box18909_11_gram195_right_eq box18909_11_gram196_checked box18909_11_gram197_checked

private def box18909_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram194_right.bind (run row18909Orientation.signs 3 0x659371936390))).map Grid.toRows)
private def box18909_11_gram200_run0 : Option (Grid 12) := box18909_11_gram200_run0Rows.map Grid.ofRows
private theorem box18909_11_gram200_run0_eq : (box18909_11_gram194_right.bind (run row18909Orientation.signs 3 0x659371936390)) = box18909_11_gram200_run0 := by decide +kernel

private theorem box18909_11_gram200_run : box18909_11_gram194_right.bind (run row18909Orientation.signs 3 0x659371936390) = box18909_11_gram200_run0 :=
  box18909_11_gram200_run0_eq

private def box18909_11_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram200_run0 0 0 5 9 (83129491485115) false).map Grid.toRows)
private def box18909_11_gram200_left : Option (Grid 12) := box18909_11_gram200_leftRows.map Grid.ofRows
private theorem box18909_11_gram200_left_eq : splitChild? row18909Orientation.signs box18909_11_gram200_run0 0 0 5 9 (83129491485115) false = box18909_11_gram200_left := by decide +kernel

private def box18909_11_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram200_run0 0 0 5 9 (83129491485115) true).map Grid.toRows)
private def box18909_11_gram200_right : Option (Grid 12) := box18909_11_gram200_rightRows.map Grid.ofRows
private theorem box18909_11_gram200_right_eq : splitChild? row18909Orientation.signs box18909_11_gram200_run0 0 0 5 9 (83129491485115) true = box18909_11_gram200_right := by decide +kernel

private def box18909_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram200_left.bind (run row18909Orientation.signs 14 0xa195a971a195a971a195a971a195a971a195a9714395a19554919051))).map Grid.toRows)
private def box18909_11_gram201_run0 : Option (Grid 12) := box18909_11_gram201_run0Rows.map Grid.ofRows
private theorem box18909_11_gram201_run0_eq : (box18909_11_gram200_left.bind (run row18909Orientation.signs 14 0xa195a971a195a971a195a971a195a971a195a9714395a19554919051)) = box18909_11_gram201_run0 := by decide +kernel

private theorem box18909_11_gram201_run : box18909_11_gram200_left.bind (run row18909Orientation.signs 14 0xa195a971a195a971a195a971a195a971a195a9714395a19554919051) = box18909_11_gram201_run0 :=
  box18909_11_gram201_run0_eq

private def box18909_11_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram201_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram201_left : Option (Grid 12) := box18909_11_gram201_leftRows.map Grid.ofRows
private theorem box18909_11_gram201_left_eq : splitChild? row18909Orientation.signs box18909_11_gram201_run0 0 0 1 9 (69772240522209) false = box18909_11_gram201_left := by decide +kernel

private def box18909_11_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram201_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram201_right : Option (Grid 12) := box18909_11_gram201_rightRows.map Grid.ofRows
private theorem box18909_11_gram201_right_eq : splitChild? row18909Orientation.signs box18909_11_gram201_run0 0 0 1 9 (69772240522209) true = box18909_11_gram201_right := by decide +kernel

private def box18909_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram201_left.bind (run row18909Orientation.signs 32 0x216565946194649264726152653272a176916591639172919261423121303210429621966395619561949253653264a172a1a691a4916391a971a25192513210a19561946453215361526532a97153416390a495a1957193749154914391a9719031))).map Grid.toRows)
private def box18909_11_gram202_run0 : Option (Grid 12) := box18909_11_gram202_run0Rows.map Grid.ofRows
private theorem box18909_11_gram202_run0_eq : (box18909_11_gram201_left.bind (run row18909Orientation.signs 32 0x216565946194649264726152653272a176916591639172919261423121303210429621966395619561949253653264a172a1a691a4916391a971a25192513210a19561946453215361526532a97153416390a495a1957193749154914391a9719031)) = box18909_11_gram202_run0 := by decide +kernel

private def box18909_11_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram202_run0.bind (run row18909Orientation.signs 17 0x216565946194649264726152653272a1769165916391729192614231213032104296))).map Grid.toRows)
private def box18909_11_gram202_run32 : Option (Grid 12) := box18909_11_gram202_run32Rows.map Grid.ofRows
private theorem box18909_11_gram202_run32_eq : (box18909_11_gram202_run0.bind (run row18909Orientation.signs 17 0x216565946194649264726152653272a1769165916391729192614231213032104296)) = box18909_11_gram202_run32 := by decide +kernel

private theorem box18909_11_gram202_run : box18909_11_gram201_left.bind (run row18909Orientation.signs 49 0x216565946194649264726152653272a176916591639172919261423121303210429621966395619561949253653264a172a1a691a4916391a971a25192513210a19561946453215361526532a97153416390a495a1957193749154914391a9719031) = box18909_11_gram202_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x216565946194649264726152653272a176916591639172919261423121303210429621966395619561949253653264a172a1a691a4916391a971a25192513210a19561946453215361526532a97153416390a495a1957193749154914391a9719031 box18909_11_gram202_run0_eq (box18909_11_gram202_run32_eq)

def box18909_11_gram202 : Tree 12 := .close 49 0x216565946194649264726152653272a176916591639172919261423121303210429621966395619561949253653264a172a1a691a4916391a971a25192513210a19561946453215361526532a97153416390a495a1957193749154914391a9719031
private theorem box18909_11_gram202_checked : box18909_11_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram201_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram202_run (by decide +kernel)

private def box18909_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram201_right.bind (run row18909Orientation.signs 19 0x3120219661956194645392536152653263916390321061946453215365325491539143919051))).map Grid.toRows)
private def box18909_11_gram203_run0 : Option (Grid 12) := box18909_11_gram203_run0Rows.map Grid.ofRows
private theorem box18909_11_gram203_run0_eq : (box18909_11_gram201_right.bind (run row18909Orientation.signs 19 0x3120219661956194645392536152653263916390321061946453215365325491539143919051)) = box18909_11_gram203_run0 := by decide +kernel

private theorem box18909_11_gram203_run : box18909_11_gram201_right.bind (run row18909Orientation.signs 19 0x3120219661956194645392536152653263916390321061946453215365325491539143919051) = box18909_11_gram203_run0 :=
  box18909_11_gram203_run0_eq

def box18909_11_gram203 : Tree 12 := .close 19 0x3120219661956194645392536152653263916390321061946453215365325491539143919051
private theorem box18909_11_gram203_checked : box18909_11_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram201_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram203_run (by decide +kernel)

def box18909_11_gram201 : Tree 12 := .split 14 0xa195a971a195a971a195a971a195a971a195a9714395a19554919051 1 9 (69772240522209) box18909_11_gram202 box18909_11_gram203
private theorem box18909_11_gram201_checked : box18909_11_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram200_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram201_run box18909_11_gram201_left_eq box18909_11_gram201_right_eq box18909_11_gram202_checked box18909_11_gram203_checked

private def box18909_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram200_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051))).map Grid.toRows)
private def box18909_11_gram204_run0 : Option (Grid 12) := box18909_11_gram204_run0Rows.map Grid.ofRows
private theorem box18909_11_gram204_run0_eq : (box18909_11_gram200_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051)) = box18909_11_gram204_run0 := by decide +kernel

private theorem box18909_11_gram204_run : box18909_11_gram200_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051) = box18909_11_gram204_run0 :=
  box18909_11_gram204_run0_eq

private def box18909_11_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram204_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram204_left : Option (Grid 12) := box18909_11_gram204_leftRows.map Grid.ofRows
private theorem box18909_11_gram204_left_eq : splitChild? row18909Orientation.signs box18909_11_gram204_run0 0 0 1 9 (69772240522209) false = box18909_11_gram204_left := by decide +kernel

private def box18909_11_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram204_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram204_right : Option (Grid 12) := box18909_11_gram204_rightRows.map Grid.ofRows
private theorem box18909_11_gram204_right_eq : splitChild? row18909Orientation.signs box18909_11_gram204_run0 0 0 1 9 (69772240522209) true = box18909_11_gram204_right := by decide +kernel

private def box18909_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram204_left.bind (run row18909Orientation.signs 32 0x9261925121303210219692a561956194653264a1a691a4916391a971926121303210219692a5a19561946152653264a1a691a491a971a451a251639021303210a195619564757593719321536152653275a17691749154915391a9719031))).map Grid.toRows)
private def box18909_11_gram205_run0 : Option (Grid 12) := box18909_11_gram205_run0Rows.map Grid.ofRows
private theorem box18909_11_gram205_run0_eq : (box18909_11_gram204_left.bind (run row18909Orientation.signs 32 0x9261925121303210219692a561956194653264a1a691a4916391a971926121303210219692a5a19561946152653264a1a691a491a971a451a251639021303210a195619564757593719321536152653275a17691749154915391a9719031)) = box18909_11_gram205_run0 := by decide +kernel

private def box18909_11_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram205_run0.bind (run row18909Orientation.signs 15 0x9261925121303210219692a561956194653264a1a691a4916391a9719261))).map Grid.toRows)
private def box18909_11_gram205_run32 : Option (Grid 12) := box18909_11_gram205_run32Rows.map Grid.ofRows
private theorem box18909_11_gram205_run32_eq : (box18909_11_gram205_run0.bind (run row18909Orientation.signs 15 0x9261925121303210219692a561956194653264a1a691a4916391a9719261)) = box18909_11_gram205_run32 := by decide +kernel

private theorem box18909_11_gram205_run : box18909_11_gram204_left.bind (run row18909Orientation.signs 47 0x9261925121303210219692a561956194653264a1a691a4916391a971926121303210219692a5a19561946152653264a1a691a491a971a451a251639021303210a195619564757593719321536152653275a17691749154915391a9719031) = box18909_11_gram205_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x9261925121303210219692a561956194653264a1a691a4916391a971926121303210219692a5a19561946152653264a1a691a491a971a451a251639021303210a195619564757593719321536152653275a17691749154915391a9719031 box18909_11_gram205_run0_eq (box18909_11_gram205_run32_eq)

def box18909_11_gram205 : Tree 12 := .close 47 0x9261925121303210219692a561956194653264a1a691a4916391a971926121303210219692a5a19561946152653264a1a691a491a971a451a251639021303210a195619564757593719321536152653275a17691749154915391a9719031
private theorem box18909_11_gram205_checked : box18909_11_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram204_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram205_run (by decide +kernel)

private def box18909_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram204_right.bind (run row18909Orientation.signs 28 0x3120219661959165619464539253653263919261213032102196639561956194645361526532639153416390619464539253549143919051))).map Grid.toRows)
private def box18909_11_gram206_run0 : Option (Grid 12) := box18909_11_gram206_run0Rows.map Grid.ofRows
private theorem box18909_11_gram206_run0_eq : (box18909_11_gram204_right.bind (run row18909Orientation.signs 28 0x3120219661959165619464539253653263919261213032102196639561956194645361526532639153416390619464539253549143919051)) = box18909_11_gram206_run0 := by decide +kernel

private theorem box18909_11_gram206_run : box18909_11_gram204_right.bind (run row18909Orientation.signs 28 0x3120219661959165619464539253653263919261213032102196639561956194645361526532639153416390619464539253549143919051) = box18909_11_gram206_run0 :=
  box18909_11_gram206_run0_eq

def box18909_11_gram206 : Tree 12 := .close 28 0x3120219661959165619464539253653263919261213032102196639561956194645361526532639153416390619464539253549143919051
private theorem box18909_11_gram206_checked : box18909_11_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram204_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram206_run (by decide +kernel)

def box18909_11_gram204 : Tree 12 := .split 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051 1 9 (69772240522209) box18909_11_gram205 box18909_11_gram206
private theorem box18909_11_gram204_checked : box18909_11_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram200_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram204_run box18909_11_gram204_left_eq box18909_11_gram204_right_eq box18909_11_gram205_checked box18909_11_gram206_checked

def box18909_11_gram200 : Tree 12 := .split 3 0x659371936390 5 9 (83129491485115) box18909_11_gram201 box18909_11_gram204
private theorem box18909_11_gram200_checked : box18909_11_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram194_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram200_run box18909_11_gram200_left_eq box18909_11_gram200_right_eq box18909_11_gram201_checked box18909_11_gram204_checked

def box18909_11_gram194 : Tree 12 := .split 1 0x9051 3 9 (-94017899261327) box18909_11_gram195 box18909_11_gram200
private theorem box18909_11_gram194_checked : box18909_11_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram180_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram194_run box18909_11_gram194_left_eq box18909_11_gram194_right_eq box18909_11_gram195_checked box18909_11_gram200_checked

def box18909_11_gram180 : Tree 12 := .split 1 0x9051 1 9 (55013483816505) box18909_11_gram181 box18909_11_gram194
theorem box18909_11_gram180_checked : box18909_11_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram179_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram180_run box18909_11_gram180_left_eq box18909_11_gram180_right_eq box18909_11_gram181_checked box18909_11_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
