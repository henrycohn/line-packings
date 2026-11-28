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
private def box18909_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram194_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_13_gram195_run0 : Option (Grid 12) := box18909_13_gram195_run0Rows.map Grid.ofRows
private theorem box18909_13_gram195_run0_eq : (box18909_13_gram194_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_13_gram195_run0 := by decide +kernel

private theorem box18909_13_gram195_run : box18909_13_gram194_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_13_gram195_run0 :=
  box18909_13_gram195_run0_eq

private def box18909_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram195_run0 0 0 3 9 (-95661427252296) false).map Grid.toRows)
private def box18909_13_gram195_left : Option (Grid 12) := box18909_13_gram195_leftRows.map Grid.ofRows
private theorem box18909_13_gram195_left_eq : splitChild? row18909Orientation.signs box18909_13_gram195_run0 0 0 3 9 (-95661427252296) false = box18909_13_gram195_left := by decide +kernel

private def box18909_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram195_run0 0 0 3 9 (-95661427252296) true).map Grid.toRows)
private def box18909_13_gram195_right : Option (Grid 12) := box18909_13_gram195_rightRows.map Grid.ofRows
private theorem box18909_13_gram195_right_eq : splitChild? row18909Orientation.signs box18909_13_gram195_run0 0 0 3 9 (-95661427252296) true = box18909_13_gram195_right := by decide +kernel

private def box18909_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram195_left.bind (run row18909Orientation.signs 5 0x63906397719381439031))).map Grid.toRows)
private def box18909_13_gram196_run0 : Option (Grid 12) := box18909_13_gram196_run0Rows.map Grid.ofRows
private theorem box18909_13_gram196_run0_eq : (box18909_13_gram195_left.bind (run row18909Orientation.signs 5 0x63906397719381439031)) = box18909_13_gram196_run0 := by decide +kernel

private theorem box18909_13_gram196_run : box18909_13_gram195_left.bind (run row18909Orientation.signs 5 0x63906397719381439031) = box18909_13_gram196_run0 :=
  box18909_13_gram196_run0_eq

private def box18909_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram196_run0 0 0 5 9 (85414504669205) false).map Grid.toRows)
private def box18909_13_gram196_left : Option (Grid 12) := box18909_13_gram196_leftRows.map Grid.ofRows
private theorem box18909_13_gram196_left_eq : splitChild? row18909Orientation.signs box18909_13_gram196_run0 0 0 5 9 (85414504669205) false = box18909_13_gram196_left := by decide +kernel

private def box18909_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram196_run0 0 0 5 9 (85414504669205) true).map Grid.toRows)
private def box18909_13_gram196_right : Option (Grid 12) := box18909_13_gram196_rightRows.map Grid.ofRows
private theorem box18909_13_gram196_right_eq : splitChild? row18909Orientation.signs box18909_13_gram196_run0 0 0 5 9 (85414504669205) true = box18909_13_gram196_right := by decide +kernel

private def box18909_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram196_left.bind (run row18909Orientation.signs 28 0x6395a19521536152653275a1a971539792a56395a195759375a1a9715397a195653275a1a971a251a195a9714380a195a9714051a1955491))).map Grid.toRows)
private def box18909_13_gram197_run0 : Option (Grid 12) := box18909_13_gram197_run0Rows.map Grid.ofRows
private theorem box18909_13_gram197_run0_eq : (box18909_13_gram196_left.bind (run row18909Orientation.signs 28 0x6395a19521536152653275a1a971539792a56395a195759375a1a9715397a195653275a1a971a251a195a9714380a195a9714051a1955491)) = box18909_13_gram197_run0 := by decide +kernel

private theorem box18909_13_gram197_run : box18909_13_gram196_left.bind (run row18909Orientation.signs 28 0x6395a19521536152653275a1a971539792a56395a195759375a1a9715397a195653275a1a971a251a195a9714380a195a9714051a1955491) = box18909_13_gram197_run0 :=
  box18909_13_gram197_run0_eq

private def box18909_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram197_run0 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram197_left : Option (Grid 12) := box18909_13_gram197_leftRows.map Grid.ofRows
private theorem box18909_13_gram197_left_eq : splitChild? row18909Orientation.signs box18909_13_gram197_run0 0 0 1 9 (42163636125752) false = box18909_13_gram197_left := by decide +kernel

private def box18909_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram197_run0 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram197_right : Option (Grid 12) := box18909_13_gram197_rightRows.map Grid.ofRows
private theorem box18909_13_gram197_right_eq : splitChild? row18909Orientation.signs box18909_13_gram197_run0 0 0 1 9 (42163636125752) true = box18909_13_gram197_right := by decide +kernel

private def box18909_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram197_left.bind (run row18909Orientation.signs 32 0xa68086baa6b8a8b68653a0526052653260a1a691a291a971a9519251a831a03150312130321086baa3975397a8b66395a195619521958653a052653275a1a6917591a391a291a971a95192518541a831503121303210a397539792a56395a195619575937193215381436532a8915491a39153914391a291a971a951983121303210))).map Grid.toRows)
private def box18909_13_gram198_run0 : Option (Grid 12) := box18909_13_gram198_run0Rows.map Grid.ofRows
private theorem box18909_13_gram198_run0_eq : (box18909_13_gram197_left.bind (run row18909Orientation.signs 32 0xa68086baa6b8a8b68653a0526052653260a1a691a291a971a9519251a831a03150312130321086baa3975397a8b66395a195619521958653a052653275a1a6917591a391a291a971a95192518541a831503121303210a397539792a56395a195619575937193215381436532a8915491a39153914391a291a971a951983121303210)) = box18909_13_gram198_run0 := by decide +kernel

private def box18909_13_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram198_run0.bind (run row18909Orientation.signs 32 0xa68086baa6b8a8b68653a0526052653260a1a691a291a971a9519251a831a03150312130321086baa3975397a8b66395a195619521958653a052653275a1a6917591))).map Grid.toRows)
private def box18909_13_gram198_run32 : Option (Grid 12) := box18909_13_gram198_run32Rows.map Grid.ofRows
private theorem box18909_13_gram198_run32_eq : (box18909_13_gram198_run0.bind (run row18909Orientation.signs 32 0xa68086baa6b8a8b68653a0526052653260a1a691a291a971a9519251a831a03150312130321086baa3975397a8b66395a195619521958653a052653275a1a6917591)) = box18909_13_gram198_run32 := by decide +kernel

private def box18909_13_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram198_run32.bind (run row18909Orientation.signs 1 0xa680))).map Grid.toRows)
private def box18909_13_gram198_run64 : Option (Grid 12) := box18909_13_gram198_run64Rows.map Grid.ofRows
private theorem box18909_13_gram198_run64_eq : (box18909_13_gram198_run32.bind (run row18909Orientation.signs 1 0xa680)) = box18909_13_gram198_run64 := by decide +kernel

private theorem box18909_13_gram198_run : box18909_13_gram197_left.bind (run row18909Orientation.signs 65 0xa68086baa6b8a8b68653a0526052653260a1a691a291a971a9519251a831a03150312130321086baa3975397a8b66395a195619521958653a052653275a1a6917591a391a291a971a95192518541a831503121303210a397539792a56395a195619575937193215381436532a8915491a39153914391a291a971a951983121303210) = box18909_13_gram198_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0xa68086baa6b8a8b68653a0526052653260a1a691a291a971a9519251a831a03150312130321086baa3975397a8b66395a195619521958653a052653275a1a6917591a391a291a971a95192518541a831503121303210a397539792a56395a195619575937193215381436532a8915491a39153914391a291a971a951983121303210 box18909_13_gram198_run0_eq (run_from_eq row18909Orientation.signs 32 1 0xa68086baa6b8a8b68653a0526052653260a1a691a291a971a9519251a831a03150312130321086baa3975397a8b66395a195619521958653a052653275a1a6917591 box18909_13_gram198_run32_eq (box18909_13_gram198_run64_eq))

def box18909_13_gram198 : Tree 12 := .close 65 0xa68086baa6b8a8b68653a0526052653260a1a691a291a971a9519251a831a03150312130321086baa3975397a8b66395a195619521958653a052653275a1a6917591a391a291a971a95192518541a831503121303210a397539792a56395a195619575937193215381436532a8915491a39153914391a291a971a951983121303210
private theorem box18909_13_gram198_checked : box18909_13_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram197_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram198_run (by decide +kernel)

private def box18909_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram197_right.bind (run row18909Orientation.signs 32 0x82b6b2a6869598656532a691a291a971a96192618231a62163212130321086baa8b6219692a586956395a1956195619498538653653264a1a691a4916391a291a9719261a8418541213032102196a495a19561956194719364538143653254914391a9713210))).map Grid.toRows)
private def box18909_13_gram199_run0 : Option (Grid 12) := box18909_13_gram199_run0Rows.map Grid.ofRows
private theorem box18909_13_gram199_run0_eq : (box18909_13_gram197_right.bind (run row18909Orientation.signs 32 0x82b6b2a6869598656532a691a291a971a96192618231a62163212130321086baa8b6219692a586956395a1956195619498538653653264a1a691a4916391a291a9719261a8418541213032102196a495a19561956194719364538143653254914391a9713210)) = box18909_13_gram199_run0 := by decide +kernel

private def box18909_13_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram199_run0.bind (run row18909Orientation.signs 19 0x82b6b2a6869598656532a691a291a971a96192618231a62163212130321086baa8b6219692a5))).map Grid.toRows)
private def box18909_13_gram199_run32 : Option (Grid 12) := box18909_13_gram199_run32Rows.map Grid.ofRows
private theorem box18909_13_gram199_run32_eq : (box18909_13_gram199_run0.bind (run row18909Orientation.signs 19 0x82b6b2a6869598656532a691a291a971a96192618231a62163212130321086baa8b6219692a5)) = box18909_13_gram199_run32 := by decide +kernel

private theorem box18909_13_gram199_run : box18909_13_gram197_right.bind (run row18909Orientation.signs 51 0x82b6b2a6869598656532a691a291a971a96192618231a62163212130321086baa8b6219692a586956395a1956195619498538653653264a1a691a4916391a291a9719261a8418541213032102196a495a19561956194719364538143653254914391a9713210) = box18909_13_gram199_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x82b6b2a6869598656532a691a291a971a96192618231a62163212130321086baa8b6219692a586956395a1956195619498538653653264a1a691a4916391a291a9719261a8418541213032102196a495a19561956194719364538143653254914391a9713210 box18909_13_gram199_run0_eq (box18909_13_gram199_run32_eq)

def box18909_13_gram199 : Tree 12 := .close 51 0x82b6b2a6869598656532a691a291a971a96192618231a62163212130321086baa8b6219692a586956395a1956195619498538653653264a1a691a4916391a291a9719261a8418541213032102196a495a19561956194719364538143653254914391a9713210
private theorem box18909_13_gram199_checked : box18909_13_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram197_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram199_run (by decide +kernel)

def box18909_13_gram197 : Tree 12 := .split 28 0x6395a19521536152653275a1a971539792a56395a195759375a1a9715397a195653275a1a971a251a195a9714380a195a9714051a1955491 1 9 (42163636125752) box18909_13_gram198 box18909_13_gram199
private theorem box18909_13_gram197_checked : box18909_13_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram196_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram197_run box18909_13_gram197_left_eq box18909_13_gram197_right_eq box18909_13_gram198_checked box18909_13_gram199_checked

private def box18909_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram196_right.bind (run row18909Orientation.signs 32 0x61526532213032106395219560526532a031503121303210a397539792a56395a1952195a052653275a1a971a95121303210539792a56395a195653275a1a971a9516395a1952195539792a5653275a1a971a9513210a195219592a5a291a971a95192516395a195a971a95185416390a195619554919051))).map Grid.toRows)
private def box18909_13_gram200_run0 : Option (Grid 12) := box18909_13_gram200_run0Rows.map Grid.ofRows
private theorem box18909_13_gram200_run0_eq : (box18909_13_gram196_right.bind (run row18909Orientation.signs 32 0x61526532213032106395219560526532a031503121303210a397539792a56395a1952195a052653275a1a971a95121303210539792a56395a195653275a1a971a9516395a1952195539792a5653275a1a971a9513210a195219592a5a291a971a95192516395a195a971a95185416390a195619554919051)) = box18909_13_gram200_run0 := by decide +kernel

private def box18909_13_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram200_run0.bind (run row18909Orientation.signs 28 0x61526532213032106395219560526532a031503121303210a397539792a56395a1952195a052653275a1a971a95121303210539792a56395))).map Grid.toRows)
private def box18909_13_gram200_run32 : Option (Grid 12) := box18909_13_gram200_run32Rows.map Grid.ofRows
private theorem box18909_13_gram200_run32_eq : (box18909_13_gram200_run0.bind (run row18909Orientation.signs 28 0x61526532213032106395219560526532a031503121303210a397539792a56395a1952195a052653275a1a971a95121303210539792a56395)) = box18909_13_gram200_run32 := by decide +kernel

private theorem box18909_13_gram200_run : box18909_13_gram196_right.bind (run row18909Orientation.signs 60 0x61526532213032106395219560526532a031503121303210a397539792a56395a1952195a052653275a1a971a95121303210539792a56395a195653275a1a971a9516395a1952195539792a5653275a1a971a9513210a195219592a5a291a971a95192516395a195a971a95185416390a195619554919051) = box18909_13_gram200_run32 :=
  run_from_eq row18909Orientation.signs 32 28 0x61526532213032106395219560526532a031503121303210a397539792a56395a1952195a052653275a1a971a95121303210539792a56395a195653275a1a971a9516395a1952195539792a5653275a1a971a9513210a195219592a5a291a971a95192516395a195a971a95185416390a195619554919051 box18909_13_gram200_run0_eq (box18909_13_gram200_run32_eq)

private def box18909_13_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram200_run32 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram200_left : Option (Grid 12) := box18909_13_gram200_leftRows.map Grid.ofRows
private theorem box18909_13_gram200_left_eq : splitChild? row18909Orientation.signs box18909_13_gram200_run32 0 0 1 9 (42163636125752) false = box18909_13_gram200_left := by decide +kernel

private def box18909_13_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram200_run32 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram200_right : Option (Grid 12) := box18909_13_gram200_rightRows.map Grid.ofRows
private theorem box18909_13_gram200_right_eq : splitChild? row18909Orientation.signs box18909_13_gram200_run32 0 0 1 9 (42163636125752) true = box18909_13_gram200_right := by decide +kernel

private def box18909_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram200_left.bind (run row18909Orientation.signs 6 0x953153a993a7a391a971a951))).map Grid.toRows)
private def box18909_13_gram201_run0 : Option (Grid 12) := box18909_13_gram201_run0Rows.map Grid.ofRows
private theorem box18909_13_gram201_run0_eq : (box18909_13_gram200_left.bind (run row18909Orientation.signs 6 0x953153a993a7a391a971a951)) = box18909_13_gram201_run0 := by decide +kernel

private theorem box18909_13_gram201_run : box18909_13_gram200_left.bind (run row18909Orientation.signs 6 0x953153a993a7a391a971a951) = box18909_13_gram201_run0 :=
  box18909_13_gram201_run0_eq

def box18909_13_gram201 : Tree 12 := .close 6 0x953153a993a7a391a971a951
private theorem box18909_13_gram201_checked : box18909_13_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram200_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram201_run (by decide +kernel)

private def box18909_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram200_right.bind (run row18909Orientation.signs 32 0x9865856363a2653263a1a6916391a971a62161a085602130a210321086baa3975397a8b6219692a5a195619460a26152a052653275a163a160a1a69186916391a291a971a95192518541a831a031a8402130a3103210a3972196a4956495a1956194719386536453854381436152a05265328591549163914391a291a9519251983121303210))).map Grid.toRows)
private def box18909_13_gram202_run0 : Option (Grid 12) := box18909_13_gram202_run0Rows.map Grid.ofRows
private theorem box18909_13_gram202_run0_eq : (box18909_13_gram200_right.bind (run row18909Orientation.signs 32 0x9865856363a2653263a1a6916391a971a62161a085602130a210321086baa3975397a8b6219692a5a195619460a26152a052653275a163a160a1a69186916391a291a971a95192518541a831a031a8402130a3103210a3972196a4956495a1956194719386536453854381436152a05265328591549163914391a291a9519251983121303210)) = box18909_13_gram202_run0 := by decide +kernel

private def box18909_13_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram202_run0.bind (run row18909Orientation.signs 32 0x9865856363a2653263a1a6916391a971a62161a085602130a210321086baa3975397a8b6219692a5a195619460a26152a052653275a163a160a1a69186916391a291a971a951))).map Grid.toRows)
private def box18909_13_gram202_run32 : Option (Grid 12) := box18909_13_gram202_run32Rows.map Grid.ofRows
private theorem box18909_13_gram202_run32_eq : (box18909_13_gram202_run0.bind (run row18909Orientation.signs 32 0x9865856363a2653263a1a6916391a971a62161a085602130a210321086baa3975397a8b6219692a5a195619460a26152a052653275a163a160a1a69186916391a291a971a951)) = box18909_13_gram202_run32 := by decide +kernel

private def box18909_13_gram202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram202_run32.bind (run row18909Orientation.signs 3 0x9865856363a2))).map Grid.toRows)
private def box18909_13_gram202_run64 : Option (Grid 12) := box18909_13_gram202_run64Rows.map Grid.ofRows
private theorem box18909_13_gram202_run64_eq : (box18909_13_gram202_run32.bind (run row18909Orientation.signs 3 0x9865856363a2)) = box18909_13_gram202_run64 := by decide +kernel

private theorem box18909_13_gram202_run : box18909_13_gram200_right.bind (run row18909Orientation.signs 67 0x9865856363a2653263a1a6916391a971a62161a085602130a210321086baa3975397a8b6219692a5a195619460a26152a052653275a163a160a1a69186916391a291a971a95192518541a831a031a8402130a3103210a3972196a4956495a1956194719386536453854381436152a05265328591549163914391a291a9519251983121303210) = box18909_13_gram202_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x9865856363a2653263a1a6916391a971a62161a085602130a210321086baa3975397a8b6219692a5a195619460a26152a052653275a163a160a1a69186916391a291a971a95192518541a831a031a8402130a3103210a3972196a4956495a1956194719386536453854381436152a05265328591549163914391a291a9519251983121303210 box18909_13_gram202_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x9865856363a2653263a1a6916391a971a62161a085602130a210321086baa3975397a8b6219692a5a195619460a26152a052653275a163a160a1a69186916391a291a971a951 box18909_13_gram202_run32_eq (box18909_13_gram202_run64_eq))

def box18909_13_gram202 : Tree 12 := .close 67 0x9865856363a2653263a1a6916391a971a62161a085602130a210321086baa3975397a8b6219692a5a195619460a26152a052653275a163a160a1a69186916391a291a971a95192518541a831a031a8402130a3103210a3972196a4956495a1956194719386536453854381436152a05265328591549163914391a291a9519251983121303210
private theorem box18909_13_gram202_checked : box18909_13_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram200_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram202_run (by decide +kernel)

def box18909_13_gram200 : Tree 12 := .split 60 0x61526532213032106395219560526532a031503121303210a397539792a56395a1952195a052653275a1a971a95121303210539792a56395a195653275a1a971a9516395a1952195539792a5653275a1a971a9513210a195219592a5a291a971a95192516395a195a971a95185416390a195619554919051 1 9 (42163636125752) box18909_13_gram201 box18909_13_gram202
private theorem box18909_13_gram200_checked : box18909_13_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram196_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram200_run box18909_13_gram200_left_eq box18909_13_gram200_right_eq box18909_13_gram201_checked box18909_13_gram202_checked

def box18909_13_gram196 : Tree 12 := .split 5 0x63906397719381439031 5 9 (85414504669205) box18909_13_gram197 box18909_13_gram200
private theorem box18909_13_gram196_checked : box18909_13_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram195_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram196_run box18909_13_gram196_left_eq box18909_13_gram196_right_eq box18909_13_gram197_checked box18909_13_gram200_checked

private def box18909_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram195_right.bind (run row18909Orientation.signs 4 0x6593719390316390))).map Grid.toRows)
private def box18909_13_gram203_run0 : Option (Grid 12) := box18909_13_gram203_run0Rows.map Grid.ofRows
private theorem box18909_13_gram203_run0_eq : (box18909_13_gram195_right.bind (run row18909Orientation.signs 4 0x6593719390316390)) = box18909_13_gram203_run0 := by decide +kernel

private theorem box18909_13_gram203_run : box18909_13_gram195_right.bind (run row18909Orientation.signs 4 0x6593719390316390) = box18909_13_gram203_run0 :=
  box18909_13_gram203_run0_eq

private def box18909_13_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram203_run0 0 0 5 9 (85414504669205) false).map Grid.toRows)
private def box18909_13_gram203_left : Option (Grid 12) := box18909_13_gram203_leftRows.map Grid.ofRows
private theorem box18909_13_gram203_left_eq : splitChild? row18909Orientation.signs box18909_13_gram203_run0 0 0 5 9 (85414504669205) false = box18909_13_gram203_left := by decide +kernel

private def box18909_13_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram203_run0 0 0 5 9 (85414504669205) true).map Grid.toRows)
private def box18909_13_gram203_right : Option (Grid 12) := box18909_13_gram203_rightRows.map Grid.ofRows
private theorem box18909_13_gram203_right_eq : splitChild? row18909Orientation.signs box18909_13_gram203_run0 0 0 5 9 (85414504669205) true = box18909_13_gram203_right := by decide +kernel

private def box18909_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram203_left.bind (run row18909Orientation.signs 32 0x213032106395a195925321536532a971213032106395a1952153a97121303210a1952153a971438021303210a1952153a971405121303210a1952153549153916390))).map Grid.toRows)
private def box18909_13_gram204_run0 : Option (Grid 12) := box18909_13_gram204_run0Rows.map Grid.ofRows
private theorem box18909_13_gram204_run0_eq : (box18909_13_gram203_left.bind (run row18909Orientation.signs 32 0x213032106395a195925321536532a971213032106395a1952153a97121303210a1952153a971438021303210a1952153a971405121303210a1952153549153916390)) = box18909_13_gram204_run0 := by decide +kernel

private def box18909_13_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram204_run0.bind (run row18909Orientation.signs 1 0x2130))).map Grid.toRows)
private def box18909_13_gram204_run32 : Option (Grid 12) := box18909_13_gram204_run32Rows.map Grid.ofRows
private theorem box18909_13_gram204_run32_eq : (box18909_13_gram204_run0.bind (run row18909Orientation.signs 1 0x2130)) = box18909_13_gram204_run32 := by decide +kernel

private theorem box18909_13_gram204_run : box18909_13_gram203_left.bind (run row18909Orientation.signs 33 0x213032106395a195925321536532a971213032106395a1952153a97121303210a1952153a971438021303210a1952153a971405121303210a1952153549153916390) = box18909_13_gram204_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x213032106395a195925321536532a971213032106395a1952153a97121303210a1952153a971438021303210a1952153a971405121303210a1952153549153916390 box18909_13_gram204_run0_eq (box18909_13_gram204_run32_eq)

private def box18909_13_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram204_run32 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram204_left : Option (Grid 12) := box18909_13_gram204_leftRows.map Grid.ofRows
private theorem box18909_13_gram204_left_eq : splitChild? row18909Orientation.signs box18909_13_gram204_run32 0 0 1 9 (42163636125752) false = box18909_13_gram204_left := by decide +kernel

private def box18909_13_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram204_run32 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram204_right : Option (Grid 12) := box18909_13_gram204_rightRows.map Grid.ofRows
private theorem box18909_13_gram204_right_eq : splitChild? row18909Orientation.signs box18909_13_gram204_run32 0 0 1 9 (42163636125752) true = box18909_13_gram204_right := by decide +kernel

private def box18909_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram204_left.bind (run row18909Orientation.signs 11 0x91529251923121303210219592312130321021939251))).map Grid.toRows)
private def box18909_13_gram205_run0 : Option (Grid 12) := box18909_13_gram205_run0Rows.map Grid.ofRows
private theorem box18909_13_gram205_run0_eq : (box18909_13_gram204_left.bind (run row18909Orientation.signs 11 0x91529251923121303210219592312130321021939251)) = box18909_13_gram205_run0 := by decide +kernel

private theorem box18909_13_gram205_run : box18909_13_gram204_left.bind (run row18909Orientation.signs 11 0x91529251923121303210219592312130321021939251) = box18909_13_gram205_run0 :=
  box18909_13_gram205_run0_eq

def box18909_13_gram205 : Tree 12 := .close 11 0x91529251923121303210219592312130321021939251
private theorem box18909_13_gram205_checked : box18909_13_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram204_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram205_run (by decide +kernel)

private def box18909_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram204_right.bind (run row18909Orientation.signs 32 0xa680a84086baa6b8a8b686538543639243926092a05260526532a6916391a2914291a971926192315421532143215021a84021303210429621966495a1956195619492536472a052653272a17691a49174916391a2917291a9719251425140518541503150212130321042962196a495a1956194719364539253814363926152653272a1549153914391a291a97192513210))).map Grid.toRows)
private def box18909_13_gram206_run0 : Option (Grid 12) := box18909_13_gram206_run0Rows.map Grid.ofRows
private theorem box18909_13_gram206_run0_eq : (box18909_13_gram204_right.bind (run row18909Orientation.signs 32 0xa680a84086baa6b8a8b686538543639243926092a05260526532a6916391a2914291a971926192315421532143215021a84021303210429621966495a1956195619492536472a052653272a17691a49174916391a2917291a9719251425140518541503150212130321042962196a495a1956194719364539253814363926152653272a1549153914391a291a97192513210)) = box18909_13_gram206_run0 := by decide +kernel

private def box18909_13_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram206_run0.bind (run row18909Orientation.signs 32 0xa680a84086baa6b8a8b686538543639243926092a05260526532a6916391a2914291a971926192315421532143215021a84021303210429621966495a1956195619492536472a052653272a17691a4917491))).map Grid.toRows)
private def box18909_13_gram206_run32 : Option (Grid 12) := box18909_13_gram206_run32Rows.map Grid.ofRows
private theorem box18909_13_gram206_run32_eq : (box18909_13_gram206_run0.bind (run row18909Orientation.signs 32 0xa680a84086baa6b8a8b686538543639243926092a05260526532a6916391a2914291a971926192315421532143215021a84021303210429621966495a1956195619492536472a052653272a17691a4917491)) = box18909_13_gram206_run32 := by decide +kernel

private def box18909_13_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram206_run32.bind (run row18909Orientation.signs 9 0xa680a84086baa6b8a8b68653854363924392))).map Grid.toRows)
private def box18909_13_gram206_run64 : Option (Grid 12) := box18909_13_gram206_run64Rows.map Grid.ofRows
private theorem box18909_13_gram206_run64_eq : (box18909_13_gram206_run32.bind (run row18909Orientation.signs 9 0xa680a84086baa6b8a8b68653854363924392)) = box18909_13_gram206_run64 := by decide +kernel

private theorem box18909_13_gram206_run : box18909_13_gram204_right.bind (run row18909Orientation.signs 73 0xa680a84086baa6b8a8b686538543639243926092a05260526532a6916391a2914291a971926192315421532143215021a84021303210429621966495a1956195619492536472a052653272a17691a49174916391a2917291a9719251425140518541503150212130321042962196a495a1956194719364539253814363926152653272a1549153914391a291a97192513210) = box18909_13_gram206_run64 :=
  run_from_eq row18909Orientation.signs 32 41 0xa680a84086baa6b8a8b686538543639243926092a05260526532a6916391a2914291a971926192315421532143215021a84021303210429621966495a1956195619492536472a052653272a17691a49174916391a2917291a9719251425140518541503150212130321042962196a495a1956194719364539253814363926152653272a1549153914391a291a97192513210 box18909_13_gram206_run0_eq (run_from_eq row18909Orientation.signs 32 9 0xa680a84086baa6b8a8b686538543639243926092a05260526532a6916391a2914291a971926192315421532143215021a84021303210429621966495a1956195619492536472a052653272a17691a4917491 box18909_13_gram206_run32_eq (box18909_13_gram206_run64_eq))

def box18909_13_gram206 : Tree 12 := .close 73 0xa680a84086baa6b8a8b686538543639243926092a05260526532a6916391a2914291a971926192315421532143215021a84021303210429621966495a1956195619492536472a052653272a17691a49174916391a2917291a9719251425140518541503150212130321042962196a495a1956194719364539253814363926152653272a1549153914391a291a97192513210
private theorem box18909_13_gram206_checked : box18909_13_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram204_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram206_run (by decide +kernel)

def box18909_13_gram204 : Tree 12 := .split 33 0x213032106395a195925321536532a971213032106395a1952153a97121303210a1952153a971438021303210a1952153a971405121303210a1952153549153916390 1 9 (42163636125752) box18909_13_gram205 box18909_13_gram206
private theorem box18909_13_gram204_checked : box18909_13_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram203_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram204_run box18909_13_gram204_left_eq box18909_13_gram204_right_eq box18909_13_gram205_checked box18909_13_gram206_checked

private def box18909_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram203_right.bind (run row18909Orientation.signs 19 0x2130321021936392615265329251923121303210219392519231639021303210639521535391))).map Grid.toRows)
private def box18909_13_gram207_run0 : Option (Grid 12) := box18909_13_gram207_run0Rows.map Grid.ofRows
private theorem box18909_13_gram207_run0_eq : (box18909_13_gram203_right.bind (run row18909Orientation.signs 19 0x2130321021936392615265329251923121303210219392519231639021303210639521535391)) = box18909_13_gram207_run0 := by decide +kernel

private theorem box18909_13_gram207_run : box18909_13_gram203_right.bind (run row18909Orientation.signs 19 0x2130321021936392615265329251923121303210219392519231639021303210639521535391) = box18909_13_gram207_run0 :=
  box18909_13_gram207_run0_eq

private def box18909_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram207_run0 0 0 1 9 (44697148055767) false).map Grid.toRows)
private def box18909_13_gram207_left : Option (Grid 12) := box18909_13_gram207_leftRows.map Grid.ofRows
private theorem box18909_13_gram207_left_eq : splitChild? row18909Orientation.signs box18909_13_gram207_run0 0 0 1 9 (44697148055767) false = box18909_13_gram207_left := by decide +kernel

private def box18909_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram207_run0 0 0 1 9 (44697148055767) true).map Grid.toRows)
private def box18909_13_gram207_right : Option (Grid 12) := box18909_13_gram207_rightRows.map Grid.ofRows
private theorem box18909_13_gram207_right_eq : splitChild? row18909Orientation.signs box18909_13_gram207_run0 0 0 1 9 (44697148055767) true = box18909_13_gram207_right := by decide +kernel

private def box18909_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram207_left.bind (run row18909Orientation.signs 3 0x915292519231))).map Grid.toRows)
private def box18909_13_gram208_run0 : Option (Grid 12) := box18909_13_gram208_run0Rows.map Grid.ofRows
private theorem box18909_13_gram208_run0_eq : (box18909_13_gram207_left.bind (run row18909Orientation.signs 3 0x915292519231)) = box18909_13_gram208_run0 := by decide +kernel

private theorem box18909_13_gram208_run : box18909_13_gram207_left.bind (run row18909Orientation.signs 3 0x915292519231) = box18909_13_gram208_run0 :=
  box18909_13_gram208_run0_eq

def box18909_13_gram208 : Tree 12 := .close 3 0x915292519231
private theorem box18909_13_gram208_checked : box18909_13_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram207_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram208_run (by decide +kernel)

private def box18909_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram207_right.bind (run row18909Orientation.signs 13 0x3120219661946453639261926532549153919251923121303210))).map Grid.toRows)
private def box18909_13_gram209_run0 : Option (Grid 12) := box18909_13_gram209_run0Rows.map Grid.ofRows
private theorem box18909_13_gram209_run0_eq : (box18909_13_gram207_right.bind (run row18909Orientation.signs 13 0x3120219661946453639261926532549153919251923121303210)) = box18909_13_gram209_run0 := by decide +kernel

private theorem box18909_13_gram209_run : box18909_13_gram207_right.bind (run row18909Orientation.signs 13 0x3120219661946453639261926532549153919251923121303210) = box18909_13_gram209_run0 :=
  box18909_13_gram209_run0_eq

def box18909_13_gram209 : Tree 12 := .close 13 0x3120219661946453639261926532549153919251923121303210
private theorem box18909_13_gram209_checked : box18909_13_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram207_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram209_run (by decide +kernel)

def box18909_13_gram207 : Tree 12 := .split 19 0x2130321021936392615265329251923121303210219392519231639021303210639521535391 1 9 (44697148055767) box18909_13_gram208 box18909_13_gram209
private theorem box18909_13_gram207_checked : box18909_13_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram203_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram207_run box18909_13_gram207_left_eq box18909_13_gram207_right_eq box18909_13_gram208_checked box18909_13_gram209_checked

def box18909_13_gram203 : Tree 12 := .split 4 0x6593719390316390 5 9 (85414504669205) box18909_13_gram204 box18909_13_gram207
private theorem box18909_13_gram203_checked : box18909_13_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram195_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram203_run box18909_13_gram203_left_eq box18909_13_gram203_right_eq box18909_13_gram204_checked box18909_13_gram207_checked

def box18909_13_gram195 : Tree 12 := .split 2 0x43919031 3 9 (-95661427252296) box18909_13_gram196 box18909_13_gram203
theorem box18909_13_gram195_checked : box18909_13_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram194_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram195_run box18909_13_gram195_left_eq box18909_13_gram195_right_eq box18909_13_gram196_checked box18909_13_gram203_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
