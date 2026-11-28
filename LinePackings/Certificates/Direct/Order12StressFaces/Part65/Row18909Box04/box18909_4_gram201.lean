module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_4_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram200_left.bind (run row18909Orientation.signs 3 0x659292539532))).map Grid.toRows)
private def box18909_4_gram201_run0 : Option (Grid 12) := box18909_4_gram201_run0Rows.map Grid.ofRows
private theorem box18909_4_gram201_run0_eq : (box18909_4_gram200_left.bind (run row18909Orientation.signs 3 0x659292539532)) = box18909_4_gram201_run0 := by decide +kernel

private theorem box18909_4_gram201_run : box18909_4_gram200_left.bind (run row18909Orientation.signs 3 0x659292539532) = box18909_4_gram201_run0 :=
  box18909_4_gram201_run0_eq

private def box18909_4_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram201_run0 0 0 5 9 (163095759037742) false).map Grid.toRows)
private def box18909_4_gram201_left : Option (Grid 12) := box18909_4_gram201_leftRows.map Grid.ofRows
private theorem box18909_4_gram201_left_eq : splitChild? row18909Orientation.signs box18909_4_gram201_run0 0 0 5 9 (163095759037742) false = box18909_4_gram201_left := by decide +kernel

private def box18909_4_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram201_run0 0 0 5 9 (163095759037742) true).map Grid.toRows)
private def box18909_4_gram201_right : Option (Grid 12) := box18909_4_gram201_rightRows.map Grid.ofRows
private theorem box18909_4_gram201_right_eq : splitChild? row18909Orientation.signs box18909_4_gram201_run0 0 0 5 9 (163095759037742) true = box18909_4_gram201_right := by decide +kernel

private theorem box18909_4_gram202_run : box18909_4_gram201_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram201_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram201_left

private def box18909_4_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram201_left 0 0 1 9 (110226205190196) false).map Grid.toRows)
private def box18909_4_gram202_left : Option (Grid 12) := box18909_4_gram202_leftRows.map Grid.ofRows
private theorem box18909_4_gram202_left_eq : splitChild? row18909Orientation.signs box18909_4_gram201_left 0 0 1 9 (110226205190196) false = box18909_4_gram202_left := by decide +kernel

private def box18909_4_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram201_left 0 0 1 9 (110226205190196) true).map Grid.toRows)
private def box18909_4_gram202_right : Option (Grid 12) := box18909_4_gram202_rightRows.map Grid.ofRows
private theorem box18909_4_gram202_right_eq : splitChild? row18909Orientation.signs box18909_4_gram201_left 0 0 1 9 (110226205190196) true = box18909_4_gram202_right := by decide +kernel

private def box18909_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram202_left.bind (run row18909Orientation.signs 4 0xa195a971a1957591))).map Grid.toRows)
private def box18909_4_gram203_run0 : Option (Grid 12) := box18909_4_gram203_run0Rows.map Grid.ofRows
private theorem box18909_4_gram203_run0_eq : (box18909_4_gram202_left.bind (run row18909Orientation.signs 4 0xa195a971a1957591)) = box18909_4_gram203_run0 := by decide +kernel

private theorem box18909_4_gram203_run : box18909_4_gram202_left.bind (run row18909Orientation.signs 4 0xa195a971a1957591) = box18909_4_gram203_run0 :=
  box18909_4_gram203_run0_eq

private def box18909_4_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram203_run0 0 0 3 9 (-88303735957386) false).map Grid.toRows)
private def box18909_4_gram203_left : Option (Grid 12) := box18909_4_gram203_leftRows.map Grid.ofRows
private theorem box18909_4_gram203_left_eq : splitChild? row18909Orientation.signs box18909_4_gram203_run0 0 0 3 9 (-88303735957386) false = box18909_4_gram203_left := by decide +kernel

private def box18909_4_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram203_run0 0 0 3 9 (-88303735957386) true).map Grid.toRows)
private def box18909_4_gram203_right : Option (Grid 12) := box18909_4_gram203_rightRows.map Grid.ofRows
private theorem box18909_4_gram203_right_eq : splitChild? row18909Orientation.signs box18909_4_gram203_run0 0 0 3 9 (-88303735957386) true = box18909_4_gram203_right := by decide +kernel

private def box18909_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram203_left.bind (run row18909Orientation.signs 14 0x312032a5a293a953a352a971a231a3975397a195759375a1a971a951))).map Grid.toRows)
private def box18909_4_gram204_run0 : Option (Grid 12) := box18909_4_gram204_run0Rows.map Grid.ofRows
private theorem box18909_4_gram204_run0_eq : (box18909_4_gram203_left.bind (run row18909Orientation.signs 14 0x312032a5a293a953a352a971a231a3975397a195759375a1a971a951)) = box18909_4_gram204_run0 := by decide +kernel

private theorem box18909_4_gram204_run : box18909_4_gram203_left.bind (run row18909Orientation.signs 14 0x312032a5a293a953a352a971a231a3975397a195759375a1a971a951) = box18909_4_gram204_run0 :=
  box18909_4_gram204_run0_eq

def box18909_4_gram204 : Tree 12 := .close 14 0x312032a5a293a953a352a971a231a3975397a195759375a1a971a951
private theorem box18909_4_gram204_checked : box18909_4_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram203_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram204_run (by decide +kernel)

private def box18909_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram203_right.bind (run row18909Orientation.signs 19 0xa397a05275a1a271a95172a5a195a29372937291a971a9517251a397a1957593925375a1a971))).map Grid.toRows)
private def box18909_4_gram205_run0 : Option (Grid 12) := box18909_4_gram205_run0Rows.map Grid.ofRows
private theorem box18909_4_gram205_run0_eq : (box18909_4_gram203_right.bind (run row18909Orientation.signs 19 0xa397a05275a1a271a95172a5a195a29372937291a971a9517251a397a1957593925375a1a971)) = box18909_4_gram205_run0 := by decide +kernel

private theorem box18909_4_gram205_run : box18909_4_gram203_right.bind (run row18909Orientation.signs 19 0xa397a05275a1a271a95172a5a195a29372937291a971a9517251a397a1957593925375a1a971) = box18909_4_gram205_run0 :=
  box18909_4_gram205_run0_eq

private def box18909_4_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram205_run0 0 0 5 9 (145712784860963) false).map Grid.toRows)
private def box18909_4_gram205_left : Option (Grid 12) := box18909_4_gram205_leftRows.map Grid.ofRows
private theorem box18909_4_gram205_left_eq : splitChild? row18909Orientation.signs box18909_4_gram205_run0 0 0 5 9 (145712784860963) false = box18909_4_gram205_left := by decide +kernel

private def box18909_4_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram205_run0 0 0 5 9 (145712784860963) true).map Grid.toRows)
private def box18909_4_gram205_right : Option (Grid 12) := box18909_4_gram205_rightRows.map Grid.ofRows
private theorem box18909_4_gram205_right_eq : splitChild? row18909Orientation.signs box18909_4_gram205_run0 0 0 5 9 (145712784860963) true = box18909_4_gram205_right := by decide +kernel

private def box18909_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram205_left.bind (run row18909Orientation.signs 32 0xa62161a021a0a610a1956194a973a25321536152a0526052653260a1a691a951a031503164a061a06390a480a310a2103210a3975397a4956395a195a9732153a052605275a1a691a491a271a95190514051a0315031a840a310a397539772a5a1956195729392536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051))).map Grid.toRows)
private def box18909_4_gram206_run0 : Option (Grid 12) := box18909_4_gram206_run0Rows.map Grid.ofRows
private theorem box18909_4_gram206_run0_eq : (box18909_4_gram205_left.bind (run row18909Orientation.signs 32 0xa62161a021a0a610a1956194a973a25321536152a0526052653260a1a691a951a031503164a061a06390a480a310a2103210a3975397a4956395a195a9732153a052605275a1a691a491a271a95190514051a0315031a840a310a397539772a5a1956195729392536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051)) = box18909_4_gram206_run0 := by decide +kernel

private def box18909_4_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram206_run0.bind (run row18909Orientation.signs 32 0xa62161a021a0a610a1956194a973a25321536152a0526052653260a1a691a951a031503164a061a06390a480a310a2103210a3975397a4956395a195a9732153a052605275a1a691a491a271a951))).map Grid.toRows)
private def box18909_4_gram206_run32 : Option (Grid 12) := box18909_4_gram206_run32Rows.map Grid.ofRows
private theorem box18909_4_gram206_run32_eq : (box18909_4_gram206_run0.bind (run row18909Orientation.signs 32 0xa62161a021a0a610a1956194a973a25321536152a0526052653260a1a691a951a031503164a061a06390a480a310a2103210a3975397a4956395a195a9732153a052605275a1a691a491a271a951)) = box18909_4_gram206_run32 := by decide +kernel

private def box18909_4_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram206_run32.bind (run row18909Orientation.signs 7 0xa62161a021a0a610a1956194a973))).map Grid.toRows)
private def box18909_4_gram206_run64 : Option (Grid 12) := box18909_4_gram206_run64Rows.map Grid.ofRows
private theorem box18909_4_gram206_run64_eq : (box18909_4_gram206_run32.bind (run row18909Orientation.signs 7 0xa62161a021a0a610a1956194a973)) = box18909_4_gram206_run64 := by decide +kernel

private theorem box18909_4_gram206_run : box18909_4_gram205_left.bind (run row18909Orientation.signs 71 0xa62161a021a0a610a1956194a973a25321536152a0526052653260a1a691a951a031503164a061a06390a480a310a2103210a3975397a4956395a195a9732153a052605275a1a691a491a271a95190514051a0315031a840a310a397539772a5a1956195729392536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051) = box18909_4_gram206_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0xa62161a021a0a610a1956194a973a25321536152a0526052653260a1a691a951a031503164a061a06390a480a310a2103210a3975397a4956395a195a9732153a052605275a1a691a491a271a95190514051a0315031a840a310a397539772a5a1956195729392536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051 box18909_4_gram206_run0_eq (run_from_eq row18909Orientation.signs 32 7 0xa62161a021a0a610a1956194a973a25321536152a0526052653260a1a691a951a031503164a061a06390a480a310a2103210a3975397a4956395a195a9732153a052605275a1a691a491a271a951 box18909_4_gram206_run32_eq (box18909_4_gram206_run64_eq))

def box18909_4_gram206 : Tree 12 := .close 71 0xa62161a021a0a610a1956194a973a25321536152a0526052653260a1a691a951a031503164a061a06390a480a310a2103210a3975397a4956395a195a9732153a052605275a1a691a491a271a95190514051a0315031a840a310a397539772a5a1956195729392536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051
private theorem box18909_4_gram206_checked : box18909_4_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram205_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram206_run (by decide +kernel)

private def box18909_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram205_right.bind (run row18909Orientation.signs 4 0x312032a5a397a951))).map Grid.toRows)
private def box18909_4_gram207_run0 : Option (Grid 12) := box18909_4_gram207_run0Rows.map Grid.ofRows
private theorem box18909_4_gram207_run0_eq : (box18909_4_gram205_right.bind (run row18909Orientation.signs 4 0x312032a5a397a951)) = box18909_4_gram207_run0 := by decide +kernel

private theorem box18909_4_gram207_run : box18909_4_gram205_right.bind (run row18909Orientation.signs 4 0x312032a5a397a951) = box18909_4_gram207_run0 :=
  box18909_4_gram207_run0_eq

def box18909_4_gram207 : Tree 12 := .close 4 0x312032a5a397a951
private theorem box18909_4_gram207_checked : box18909_4_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram205_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram207_run (by decide +kernel)

def box18909_4_gram205 : Tree 12 := .split 19 0xa397a05275a1a271a95172a5a195a29372937291a971a9517251a397a1957593925375a1a971 5 9 (145712784860963) box18909_4_gram206 box18909_4_gram207
private theorem box18909_4_gram205_checked : box18909_4_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram203_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram205_run box18909_4_gram205_left_eq box18909_4_gram205_right_eq box18909_4_gram206_checked box18909_4_gram207_checked

def box18909_4_gram203 : Tree 12 := .split 4 0xa195a971a1957591 3 9 (-88303735957386) box18909_4_gram204 box18909_4_gram205
private theorem box18909_4_gram203_checked : box18909_4_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram202_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram203_run box18909_4_gram203_left_eq box18909_4_gram203_right_eq box18909_4_gram204_checked box18909_4_gram205_checked

private def box18909_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram202_right.bind (run row18909Orientation.signs 32 0x9051534140316395a1956194917474919174a093a0437591a49174914391a971a47143519051a097a1959174709374915491a9719051a397a1958194719491747491a9719031))).map Grid.toRows)
private def box18909_4_gram208_run0 : Option (Grid 12) := box18909_4_gram208_run0Rows.map Grid.ofRows
private theorem box18909_4_gram208_run0_eq : (box18909_4_gram202_right.bind (run row18909Orientation.signs 32 0x9051534140316395a1956194917474919174a093a0437591a49174914391a971a47143519051a097a1959174709374915491a9719051a397a1958194719491747491a9719031)) = box18909_4_gram208_run0 := by decide +kernel

private def box18909_4_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram208_run0.bind (run row18909Orientation.signs 3 0x905153414031))).map Grid.toRows)
private def box18909_4_gram208_run32 : Option (Grid 12) := box18909_4_gram208_run32Rows.map Grid.ofRows
private theorem box18909_4_gram208_run32_eq : (box18909_4_gram208_run0.bind (run row18909Orientation.signs 3 0x905153414031)) = box18909_4_gram208_run32 := by decide +kernel

private theorem box18909_4_gram208_run : box18909_4_gram202_right.bind (run row18909Orientation.signs 35 0x9051534140316395a1956194917474919174a093a0437591a49174914391a971a47143519051a097a1959174709374915491a9719051a397a1958194719491747491a9719031) = box18909_4_gram208_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x9051534140316395a1956194917474919174a093a0437591a49174914391a971a47143519051a097a1959174709374915491a9719051a397a1958194719491747491a9719031 box18909_4_gram208_run0_eq (box18909_4_gram208_run32_eq)

private def box18909_4_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram208_run32 0 0 3 9 (-88303735957386) false).map Grid.toRows)
private def box18909_4_gram208_left : Option (Grid 12) := box18909_4_gram208_leftRows.map Grid.ofRows
private theorem box18909_4_gram208_left_eq : splitChild? row18909Orientation.signs box18909_4_gram208_run32 0 0 3 9 (-88303735957386) false = box18909_4_gram208_left := by decide +kernel

private def box18909_4_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram208_run32 0 0 3 9 (-88303735957386) true).map Grid.toRows)
private def box18909_4_gram208_right : Option (Grid 12) := box18909_4_gram208_rightRows.map Grid.ofRows
private theorem box18909_4_gram208_right_eq : splitChild? row18909Orientation.signs box18909_4_gram208_run32 0 0 3 9 (-88303735957386) true = box18909_4_gram208_right := by decide +kernel

private def box18909_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram208_left.bind (run row18909Orientation.signs 10 0x3120329772a57593a293925375a15391a9719531))).map Grid.toRows)
private def box18909_4_gram209_run0 : Option (Grid 12) := box18909_4_gram209_run0Rows.map Grid.ofRows
private theorem box18909_4_gram209_run0_eq : (box18909_4_gram208_left.bind (run row18909Orientation.signs 10 0x3120329772a57593a293925375a15391a9719531)) = box18909_4_gram209_run0 := by decide +kernel

private theorem box18909_4_gram209_run : box18909_4_gram208_left.bind (run row18909Orientation.signs 10 0x3120329772a57593a293925375a15391a9719531) = box18909_4_gram209_run0 :=
  box18909_4_gram209_run0_eq

def box18909_4_gram209 : Tree 12 := .close 10 0x3120329772a57593a293925375a15391a9719531
private theorem box18909_4_gram209_checked : box18909_4_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram208_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram209_run (by decide +kernel)

private def box18909_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram208_right.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a97392532153a052605275a1a691a491a271a0715071a310539772a5a195a9736152a052653275a1a271a0716390a310a195a973a0526052a271a0715071a31072a5a1957293a9739253a352a05275a1a271a0712130321072a5a195a293729392532153a35275a1a971729021303210a1957593a293b1938193709392532153a9719031))).map Grid.toRows)
private def box18909_4_gram210_run0 : Option (Grid 12) := box18909_4_gram210_run0Rows.map Grid.ofRows
private theorem box18909_4_gram210_run0_eq : (box18909_4_gram208_right.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a97392532153a052605275a1a691a491a271a0715071a310539772a5a195a9736152a052653275a1a271a0716390a310a195a973a0526052a271a0715071a31072a5a1957293a9739253a352a05275a1a271a0712130321072a5a195a293729392532153a35275a1a971729021303210a1957593a293b1938193709392532153a9719031)) = box18909_4_gram210_run0 := by decide +kernel

private def box18909_4_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram210_run0.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a97392532153a052605275a1a691a491a271a0715071a310539772a5a195a9736152a052653275a1a271a0716390a310a195a973a0526052a271a0715071a31072a5a195))).map Grid.toRows)
private def box18909_4_gram210_run32 : Option (Grid 12) := box18909_4_gram210_run32Rows.map Grid.ofRows
private theorem box18909_4_gram210_run32_eq : (box18909_4_gram210_run0.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a97392532153a052605275a1a691a491a271a0715071a310539772a5a195a9736152a052653275a1a271a0716390a310a195a973a0526052a271a0715071a31072a5a195)) = box18909_4_gram210_run32 := by decide +kernel

private def box18909_4_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram210_run32.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a9739253))).map Grid.toRows)
private def box18909_4_gram210_run64 : Option (Grid 12) := box18909_4_gram210_run64Rows.map Grid.ofRows
private theorem box18909_4_gram210_run64_eq : (box18909_4_gram210_run32.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a9739253)) = box18909_4_gram210_run64 := by decide +kernel

private def box18909_4_gram210_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram210_run64.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a0715071))).map Grid.toRows)
private def box18909_4_gram210_run96 : Option (Grid 12) := box18909_4_gram210_run96Rows.map Grid.ofRows
private theorem box18909_4_gram210_run96_eq : (box18909_4_gram210_run64.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a0715071)) = box18909_4_gram210_run96 := by decide +kernel

private def box18909_4_gram210_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram210_run96.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691))).map Grid.toRows)
private def box18909_4_gram210_run128 : Option (Grid 12) := box18909_4_gram210_run128Rows.map Grid.ofRows
private theorem box18909_4_gram210_run128_eq : (box18909_4_gram210_run96.bind (run row18909Orientation.signs 32 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691)) = box18909_4_gram210_run128 := by decide +kernel

private def box18909_4_gram210_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram210_run128.bind (run row18909Orientation.signs 7 0xb3a8a195a9732153a0526052a691))).map Grid.toRows)
private def box18909_4_gram210_run160 : Option (Grid 12) := box18909_4_gram210_run160Rows.map Grid.ofRows
private theorem box18909_4_gram210_run160_eq : (box18909_4_gram210_run128.bind (run row18909Orientation.signs 7 0xb3a8a195a9732153a0526052a691)) = box18909_4_gram210_run160 := by decide +kernel

private theorem box18909_4_gram210_run : box18909_4_gram208_right.bind (run row18909Orientation.signs 167 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a97392532153a052605275a1a691a491a271a0715071a310539772a5a195a9736152a052653275a1a271a0716390a310a195a973a0526052a271a0715071a31072a5a1957293a9739253a352a05275a1a271a0712130321072a5a195a293729392532153a35275a1a971729021303210a1957593a293b1938193709392532153a9719031) = box18909_4_gram210_run160 :=
  run_from_eq row18909Orientation.signs 32 135 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a97392532153a052605275a1a691a491a271a0715071a310539772a5a195a9736152a052653275a1a271a0716390a310a195a973a0526052a271a0715071a31072a5a1957293a9739253a352a05275a1a271a0712130321072a5a195a293729392532153a35275a1a971729021303210a1957593a293b1938193709392532153a9719031 box18909_4_gram210_run0_eq (run_from_eq row18909Orientation.signs 32 103 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a97392532153a052605275a1a691a491a271a0715071a310539772a5a195a9736152a052653275a1a271a0716390a310a195a973a0526052a271a0715071a31072a5a195 box18909_4_gram210_run32_eq (run_from_eq row18909Orientation.signs 32 71 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a9739253 box18909_4_gram210_run64_eq (run_from_eq row18909Orientation.signs 32 39 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a0715071 box18909_4_gram210_run96_eq (run_from_eq row18909Orientation.signs 32 7 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691 box18909_4_gram210_run128_eq (box18909_4_gram210_run160_eq)))))

private def box18909_4_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram210_run160 0 0 5 9 (145712784860963) false).map Grid.toRows)
private def box18909_4_gram210_left : Option (Grid 12) := box18909_4_gram210_leftRows.map Grid.ofRows
private theorem box18909_4_gram210_left_eq : splitChild? row18909Orientation.signs box18909_4_gram210_run160 0 0 5 9 (145712784860963) false = box18909_4_gram210_left := by decide +kernel

private def box18909_4_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram210_run160 0 0 5 9 (145712784860963) true).map Grid.toRows)
private def box18909_4_gram210_right : Option (Grid 12) := box18909_4_gram210_rightRows.map Grid.ofRows
private theorem box18909_4_gram210_right_eq : splitChild? row18909Orientation.signs box18909_4_gram210_run160 0 0 5 9 (145712784860963) true = box18909_4_gram210_right := by decide +kernel

private def box18909_4_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram210_left.bind (run row18909Orientation.signs 32 0x80baa0b8b084b4a3b073b062a0526052b7a160a1a691a491a971b271a271a07143515031a8402130a3103210b3a8539772a5a495a1956194b184b7a3b4a3759372937093a973925321536152a052653275a1a4915491a271905164a06390a480a8402130a3103210))).map Grid.toRows)
private def box18909_4_gram211_run0 : Option (Grid 12) := box18909_4_gram211_run0Rows.map Grid.ofRows
private theorem box18909_4_gram211_run0_eq : (box18909_4_gram210_left.bind (run row18909Orientation.signs 32 0x80baa0b8b084b4a3b073b062a0526052b7a160a1a691a491a971b271a271a07143515031a8402130a3103210b3a8539772a5a495a1956194b184b7a3b4a3759372937093a973925321536152a052653275a1a4915491a271905164a06390a480a8402130a3103210)) = box18909_4_gram211_run0 := by decide +kernel

private def box18909_4_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram211_run0.bind (run row18909Orientation.signs 20 0x80baa0b8b084b4a3b073b062a0526052b7a160a1a691a491a971b271a271a07143515031a8402130))).map Grid.toRows)
private def box18909_4_gram211_run32 : Option (Grid 12) := box18909_4_gram211_run32Rows.map Grid.ofRows
private theorem box18909_4_gram211_run32_eq : (box18909_4_gram211_run0.bind (run row18909Orientation.signs 20 0x80baa0b8b084b4a3b073b062a0526052b7a160a1a691a491a971b271a271a07143515031a8402130)) = box18909_4_gram211_run32 := by decide +kernel

private theorem box18909_4_gram211_run : box18909_4_gram210_left.bind (run row18909Orientation.signs 52 0x80baa0b8b084b4a3b073b062a0526052b7a160a1a691a491a971b271a271a07143515031a8402130a3103210b3a8539772a5a495a1956194b184b7a3b4a3759372937093a973925321536152a052653275a1a4915491a271905164a06390a480a8402130a3103210) = box18909_4_gram211_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x80baa0b8b084b4a3b073b062a0526052b7a160a1a691a491a971b271a271a07143515031a8402130a3103210b3a8539772a5a495a1956194b184b7a3b4a3759372937093a973925321536152a052653275a1a4915491a271905164a06390a480a8402130a3103210 box18909_4_gram211_run0_eq (box18909_4_gram211_run32_eq)

def box18909_4_gram211 : Tree 12 := .close 52 0x80baa0b8b084b4a3b073b062a0526052b7a160a1a691a491a971b271a271a07143515031a8402130a3103210b3a8539772a5a495a1956194b184b7a3b4a3759372937093a973925321536152a052653275a1a4915491a271905164a06390a480a8402130a3103210
private theorem box18909_4_gram211_checked : box18909_4_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram210_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram211_run (by decide +kernel)

private def box18909_4_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram210_right.bind (run row18909Orientation.signs 21 0x40b8b073b472b0626052b7a160a1a691b271427150315397429672a5a195b184b7a3b4a3759372939253))).map Grid.toRows)
private def box18909_4_gram212_run0 : Option (Grid 12) := box18909_4_gram212_run0Rows.map Grid.ofRows
private theorem box18909_4_gram212_run0_eq : (box18909_4_gram210_right.bind (run row18909Orientation.signs 21 0x40b8b073b472b0626052b7a160a1a691b271427150315397429672a5a195b184b7a3b4a3759372939253)) = box18909_4_gram212_run0 := by decide +kernel

private theorem box18909_4_gram212_run : box18909_4_gram210_right.bind (run row18909Orientation.signs 21 0x40b8b073b472b0626052b7a160a1a691b271427150315397429672a5a195b184b7a3b4a3759372939253) = box18909_4_gram212_run0 :=
  box18909_4_gram212_run0_eq

def box18909_4_gram212 : Tree 12 := .close 21 0x40b8b073b472b0626052b7a160a1a691b271427150315397429672a5a195b184b7a3b4a3759372939253
private theorem box18909_4_gram212_checked : box18909_4_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram210_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram212_run (by decide +kernel)

def box18909_4_gram210 : Tree 12 := .split 167 0xb3a8a195a9732153a0526052a691a491a271a0716071a8402130a310321072a5a19561947293a97392532153769261526532507164a06390a4802130a31032105397a052605275a170a1a6917691a491a271a071507172a5a195619475937293a973925321536152653275a164a06390a4802130a31032105397a195a9732153a052605275a1a691a271a07150712130a3103210539772a5a195619475937293a973925321536152a052653275a1a271a07164a06390a480a8402130a3103210539772a5a19575937293a97392532153a052605275a1a691a491a271a0715071a310539772a5a195a9736152a052653275a1a271a0716390a310a195a973a0526052a271a0715071a31072a5a1957293a9739253a352a05275a1a271a0712130321072a5a195a293729392532153a35275a1a971729021303210a1957593a293b1938193709392532153a9719031 5 9 (145712784860963) box18909_4_gram211 box18909_4_gram212
private theorem box18909_4_gram210_checked : box18909_4_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram208_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram210_run box18909_4_gram210_left_eq box18909_4_gram210_right_eq box18909_4_gram211_checked box18909_4_gram212_checked

def box18909_4_gram208 : Tree 12 := .split 35 0x9051534140316395a1956194917474919174a093a0437591a49174914391a971a47143519051a097a1959174709374915491a9719051a397a1958194719491747491a9719031 3 9 (-88303735957386) box18909_4_gram209 box18909_4_gram210
private theorem box18909_4_gram208_checked : box18909_4_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram202_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram208_run box18909_4_gram208_left_eq box18909_4_gram208_right_eq box18909_4_gram209_checked box18909_4_gram210_checked

def box18909_4_gram202 : Tree 12 := .split 0 0x0 1 9 (110226205190196) box18909_4_gram203 box18909_4_gram208
private theorem box18909_4_gram202_checked : box18909_4_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram201_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram202_run box18909_4_gram202_left_eq box18909_4_gram202_right_eq box18909_4_gram203_checked box18909_4_gram208_checked

private def box18909_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram201_right.bind (run row18909Orientation.signs 7 0xa195a95142966395a1959253a951))).map Grid.toRows)
private def box18909_4_gram213_run0 : Option (Grid 12) := box18909_4_gram213_run0Rows.map Grid.ofRows
private theorem box18909_4_gram213_run0_eq : (box18909_4_gram201_right.bind (run row18909Orientation.signs 7 0xa195a95142966395a1959253a951)) = box18909_4_gram213_run0 := by decide +kernel

private theorem box18909_4_gram213_run : box18909_4_gram201_right.bind (run row18909Orientation.signs 7 0xa195a95142966395a1959253a951) = box18909_4_gram213_run0 :=
  box18909_4_gram213_run0_eq

private def box18909_4_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram213_run0 0 0 1 9 (110226205190196) false).map Grid.toRows)
private def box18909_4_gram213_left : Option (Grid 12) := box18909_4_gram213_leftRows.map Grid.ofRows
private theorem box18909_4_gram213_left_eq : splitChild? row18909Orientation.signs box18909_4_gram213_run0 0 0 1 9 (110226205190196) false = box18909_4_gram213_left := by decide +kernel

private def box18909_4_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram213_run0 0 0 1 9 (110226205190196) true).map Grid.toRows)
private def box18909_4_gram213_right : Option (Grid 12) := box18909_4_gram213_rightRows.map Grid.ofRows
private theorem box18909_4_gram213_right_eq : splitChild? row18909Orientation.signs box18909_4_gram213_run0 0 0 1 9 (110226205190196) true = box18909_4_gram213_right := by decide +kernel

private def box18909_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram213_left.bind (run row18909Orientation.signs 13 0x32a5a293a9735362a352a291a97121303210a397a1952195a951))).map Grid.toRows)
private def box18909_4_gram214_run0 : Option (Grid 12) := box18909_4_gram214_run0Rows.map Grid.ofRows
private theorem box18909_4_gram214_run0_eq : (box18909_4_gram213_left.bind (run row18909Orientation.signs 13 0x32a5a293a9735362a352a291a97121303210a397a1952195a951)) = box18909_4_gram214_run0 := by decide +kernel

private theorem box18909_4_gram214_run : box18909_4_gram213_left.bind (run row18909Orientation.signs 13 0x32a5a293a9735362a352a291a97121303210a397a1952195a951) = box18909_4_gram214_run0 :=
  box18909_4_gram214_run0_eq

def box18909_4_gram214 : Tree 12 := .close 13 0x32a5a293a9735362a352a291a97121303210a397a1952195a951
private theorem box18909_4_gram214_checked : box18909_4_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram213_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram214_run (by decide +kernel)

private def box18909_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram213_right.bind (run row18909Orientation.signs 25 0x312032a5a397a293a971a9513210a397a19521949174953274914291a971a9513210a1957194219491744253749154914391))).map Grid.toRows)
private def box18909_4_gram215_run0 : Option (Grid 12) := box18909_4_gram215_run0Rows.map Grid.ofRows
private theorem box18909_4_gram215_run0_eq : (box18909_4_gram213_right.bind (run row18909Orientation.signs 25 0x312032a5a397a293a971a9513210a397a19521949174953274914291a971a9513210a1957194219491744253749154914391)) = box18909_4_gram215_run0 := by decide +kernel

private theorem box18909_4_gram215_run : box18909_4_gram213_right.bind (run row18909Orientation.signs 25 0x312032a5a397a293a971a9513210a397a19521949174953274914291a971a9513210a1957194219491744253749154914391) = box18909_4_gram215_run0 :=
  box18909_4_gram215_run0_eq

def box18909_4_gram215 : Tree 12 := .close 25 0x312032a5a397a293a971a9513210a397a19521949174953274914291a971a9513210a1957194219491744253749154914391
private theorem box18909_4_gram215_checked : box18909_4_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram213_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram215_run (by decide +kernel)

def box18909_4_gram213 : Tree 12 := .split 7 0xa195a95142966395a1959253a951 1 9 (110226205190196) box18909_4_gram214 box18909_4_gram215
private theorem box18909_4_gram213_checked : box18909_4_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram201_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram213_run box18909_4_gram213_left_eq box18909_4_gram213_right_eq box18909_4_gram214_checked box18909_4_gram215_checked

def box18909_4_gram201 : Tree 12 := .split 3 0x659292539532 5 9 (163095759037742) box18909_4_gram202 box18909_4_gram213
theorem box18909_4_gram201_checked : box18909_4_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram200_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram201_run box18909_4_gram201_left_eq box18909_4_gram201_right_eq box18909_4_gram202_checked box18909_4_gram213_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
