module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram202_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_14_gram203_run0 : Option (Grid 12) := box18909_14_gram203_run0Rows.map Grid.ofRows
private theorem box18909_14_gram203_run0_eq : (box18909_14_gram202_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_14_gram203_run0 := by decide +kernel

private theorem box18909_14_gram203_run : box18909_14_gram202_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_14_gram203_run0 :=
  box18909_14_gram203_run0_eq

private def box18909_14_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram203_run0 0 0 3 9 (-96485009565134) false).map Grid.toRows)
private def box18909_14_gram203_left : Option (Grid 12) := box18909_14_gram203_leftRows.map Grid.ofRows
private theorem box18909_14_gram203_left_eq : splitChild? row18909Orientation.signs box18909_14_gram203_run0 0 0 3 9 (-96485009565134) false = box18909_14_gram203_left := by decide +kernel

private def box18909_14_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram203_run0 0 0 3 9 (-96485009565134) true).map Grid.toRows)
private def box18909_14_gram203_right : Option (Grid 12) := box18909_14_gram203_rightRows.map Grid.ofRows
private theorem box18909_14_gram203_right_eq : splitChild? row18909Orientation.signs box18909_14_gram203_run0 0 0 3 9 (-96485009565134) true = box18909_14_gram203_right := by decide +kernel

private def box18909_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram203_left.bind (run row18909Orientation.signs 5 0xa971a195a971a1957193))).map Grid.toRows)
private def box18909_14_gram204_run0 : Option (Grid 12) := box18909_14_gram204_run0Rows.map Grid.ofRows
private theorem box18909_14_gram204_run0_eq : (box18909_14_gram203_left.bind (run row18909Orientation.signs 5 0xa971a195a971a1957193)) = box18909_14_gram204_run0 := by decide +kernel

private theorem box18909_14_gram204_run : box18909_14_gram203_left.bind (run row18909Orientation.signs 5 0xa971a195a971a1957193) = box18909_14_gram204_run0 :=
  box18909_14_gram204_run0_eq

private def box18909_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram204_run0 0 0 5 9 (86603111182232) false).map Grid.toRows)
private def box18909_14_gram204_left : Option (Grid 12) := box18909_14_gram204_leftRows.map Grid.ofRows
private theorem box18909_14_gram204_left_eq : splitChild? row18909Orientation.signs box18909_14_gram204_run0 0 0 5 9 (86603111182232) false = box18909_14_gram204_left := by decide +kernel

private def box18909_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram204_run0 0 0 5 9 (86603111182232) true).map Grid.toRows)
private def box18909_14_gram204_right : Option (Grid 12) := box18909_14_gram204_rightRows.map Grid.ofRows
private theorem box18909_14_gram204_right_eq : splitChild? row18909Orientation.signs box18909_14_gram204_run0 0 0 5 9 (86603111182232) true = box18909_14_gram204_right := by decide +kernel

private def box18909_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram204_left.bind (run row18909Orientation.signs 32 0x6395215365322130321063952153653221303210539792a5639575932153653275a1a971a25153976395a19575a1a9715397a19575a1a9714380a195a9716390a19575939051))).map Grid.toRows)
private def box18909_14_gram205_run0 : Option (Grid 12) := box18909_14_gram205_run0Rows.map Grid.ofRows
private theorem box18909_14_gram205_run0_eq : (box18909_14_gram204_left.bind (run row18909Orientation.signs 32 0x6395215365322130321063952153653221303210539792a5639575932153653275a1a971a25153976395a19575a1a9715397a19575a1a9714380a195a9716390a19575939051)) = box18909_14_gram205_run0 := by decide +kernel

private def box18909_14_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram205_run0.bind (run row18909Orientation.signs 3 0x639521536532))).map Grid.toRows)
private def box18909_14_gram205_run32 : Option (Grid 12) := box18909_14_gram205_run32Rows.map Grid.ofRows
private theorem box18909_14_gram205_run32_eq : (box18909_14_gram205_run0.bind (run row18909Orientation.signs 3 0x639521536532)) = box18909_14_gram205_run32 := by decide +kernel

private theorem box18909_14_gram205_run : box18909_14_gram204_left.bind (run row18909Orientation.signs 35 0x6395215365322130321063952153653221303210539792a5639575932153653275a1a971a25153976395a19575a1a9715397a19575a1a9714380a195a9716390a19575939051) = box18909_14_gram205_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x6395215365322130321063952153653221303210539792a5639575932153653275a1a971a25153976395a19575a1a9715397a19575a1a9714380a195a9716390a19575939051 box18909_14_gram205_run0_eq (box18909_14_gram205_run32_eq)

private def box18909_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram205_run32 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram205_left : Option (Grid 12) := box18909_14_gram205_leftRows.map Grid.ofRows
private theorem box18909_14_gram205_left_eq : splitChild? row18909Orientation.signs box18909_14_gram205_run32 0 0 1 9 (43118503340639) false = box18909_14_gram205_left := by decide +kernel

private def box18909_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram205_run32 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram205_right : Option (Grid 12) := box18909_14_gram205_rightRows.map Grid.ofRows
private theorem box18909_14_gram205_right_eq : splitChild? row18909Orientation.signs box18909_14_gram205_run32 0 0 1 9 (43118503340639) true = box18909_14_gram205_right := by decide +kernel

private def box18909_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram205_left.bind (run row18909Orientation.signs 32 0x61bab1988196b986b1a58695a19561959865865365329841321086baa8b6b5a663952195865363926532a691a971a9519251a8312130321086baa397539792a56395a19521956152653275a1a6917591a391a971a9518541a83121303210a397539792a56395b195a195619575937193215381436152a8915491a39153914391a971a9519831))).map Grid.toRows)
private def box18909_14_gram206_run0 : Option (Grid 12) := box18909_14_gram206_run0Rows.map Grid.ofRows
private theorem box18909_14_gram206_run0_eq : (box18909_14_gram205_left.bind (run row18909Orientation.signs 32 0x61bab1988196b986b1a58695a19561959865865365329841321086baa8b6b5a663952195865363926532a691a971a9519251a8312130321086baa397539792a56395a19521956152653275a1a6917591a391a971a9518541a83121303210a397539792a56395b195a195619575937193215381436152a8915491a39153914391a971a9519831)) = box18909_14_gram206_run0 := by decide +kernel

private def box18909_14_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram206_run0.bind (run row18909Orientation.signs 32 0x61bab1988196b986b1a58695a19561959865865365329841321086baa8b6b5a663952195865363926532a691a971a9519251a8312130321086baa397539792a56395a1952195))).map Grid.toRows)
private def box18909_14_gram206_run32 : Option (Grid 12) := box18909_14_gram206_run32Rows.map Grid.ofRows
private theorem box18909_14_gram206_run32_eq : (box18909_14_gram206_run0.bind (run row18909Orientation.signs 32 0x61bab1988196b986b1a58695a19561959865865365329841321086baa8b6b5a663952195865363926532a691a971a9519251a8312130321086baa397539792a56395a1952195)) = box18909_14_gram206_run32 := by decide +kernel

private def box18909_14_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram206_run32.bind (run row18909Orientation.signs 3 0x61bab1988196))).map Grid.toRows)
private def box18909_14_gram206_run64 : Option (Grid 12) := box18909_14_gram206_run64Rows.map Grid.ofRows
private theorem box18909_14_gram206_run64_eq : (box18909_14_gram206_run32.bind (run row18909Orientation.signs 3 0x61bab1988196)) = box18909_14_gram206_run64 := by decide +kernel

private theorem box18909_14_gram206_run : box18909_14_gram205_left.bind (run row18909Orientation.signs 67 0x61bab1988196b986b1a58695a19561959865865365329841321086baa8b6b5a663952195865363926532a691a971a9519251a8312130321086baa397539792a56395a19521956152653275a1a6917591a391a971a9518541a83121303210a397539792a56395b195a195619575937193215381436152a8915491a39153914391a971a9519831) = box18909_14_gram206_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x61bab1988196b986b1a58695a19561959865865365329841321086baa8b6b5a663952195865363926532a691a971a9519251a8312130321086baa397539792a56395a19521956152653275a1a6917591a391a971a9518541a83121303210a397539792a56395b195a195619575937193215381436152a8915491a39153914391a971a9519831 box18909_14_gram206_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x61bab1988196b986b1a58695a19561959865865365329841321086baa8b6b5a663952195865363926532a691a971a9519251a8312130321086baa397539792a56395a1952195 box18909_14_gram206_run32_eq (box18909_14_gram206_run64_eq))

def box18909_14_gram206 : Tree 12 := .close 67 0x61bab1988196b986b1a58695a19561959865865365329841321086baa8b6b5a663952195865363926532a691a971a9519251a8312130321086baa397539792a56395a19521956152653275a1a6917591a391a971a9518541a83121303210a397539792a56395b195a195619575937193215381436152a8915491a39153914391a971a9519831
private theorem box18909_14_gram206_checked : box18909_14_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram205_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram206_run (by decide +kernel)

private def box18909_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram205_right.bind (run row18909Orientation.signs 32 0x986585636532854163212130321086ba5397a8b65496219692a58695639598536152653275a1a691a971a84185416321213032105397219692a56395a1956195619464538143653275a1a4916391a971213032102196a4956395a19561956194719364536152653254914391a97121303210))).map Grid.toRows)
private def box18909_14_gram207_run0 : Option (Grid 12) := box18909_14_gram207_run0Rows.map Grid.ofRows
private theorem box18909_14_gram207_run0_eq : (box18909_14_gram205_right.bind (run row18909Orientation.signs 32 0x986585636532854163212130321086ba5397a8b65496219692a58695639598536152653275a1a691a971a84185416321213032105397219692a56395a1956195619464538143653275a1a4916391a971213032102196a4956395a19561956194719364536152653254914391a97121303210)) = box18909_14_gram207_run0 := by decide +kernel

private def box18909_14_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram207_run0.bind (run row18909Orientation.signs 25 0x986585636532854163212130321086ba5397a8b65496219692a58695639598536152653275a1a691a971a841854163212130))).map Grid.toRows)
private def box18909_14_gram207_run32 : Option (Grid 12) := box18909_14_gram207_run32Rows.map Grid.ofRows
private theorem box18909_14_gram207_run32_eq : (box18909_14_gram207_run0.bind (run row18909Orientation.signs 25 0x986585636532854163212130321086ba5397a8b65496219692a58695639598536152653275a1a691a971a841854163212130)) = box18909_14_gram207_run32 := by decide +kernel

private theorem box18909_14_gram207_run : box18909_14_gram205_right.bind (run row18909Orientation.signs 57 0x986585636532854163212130321086ba5397a8b65496219692a58695639598536152653275a1a691a971a84185416321213032105397219692a56395a1956195619464538143653275a1a4916391a971213032102196a4956395a19561956194719364536152653254914391a97121303210) = box18909_14_gram207_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x986585636532854163212130321086ba5397a8b65496219692a58695639598536152653275a1a691a971a84185416321213032105397219692a56395a1956195619464538143653275a1a4916391a971213032102196a4956395a19561956194719364536152653254914391a97121303210 box18909_14_gram207_run0_eq (box18909_14_gram207_run32_eq)

def box18909_14_gram207 : Tree 12 := .close 57 0x986585636532854163212130321086ba5397a8b65496219692a58695639598536152653275a1a691a971a84185416321213032105397219692a56395a1956195619464538143653275a1a4916391a971213032102196a4956395a19561956194719364536152653254914391a97121303210
private theorem box18909_14_gram207_checked : box18909_14_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram205_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram207_run (by decide +kernel)

def box18909_14_gram205 : Tree 12 := .split 35 0x6395215365322130321063952153653221303210539792a5639575932153653275a1a971a25153976395a19575a1a9715397a19575a1a9714380a195a9716390a19575939051 1 9 (43118503340639) box18909_14_gram206 box18909_14_gram207
private theorem box18909_14_gram205_checked : box18909_14_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram204_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram205_run box18909_14_gram205_left_eq box18909_14_gram205_right_eq box18909_14_gram206_checked box18909_14_gram207_checked

private def box18909_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram204_right.bind (run row18909Orientation.signs 32 0x639565326395653263956532213032102195639021303210539792a5a1952195605275a1a97190515031539792a56395a19575a1a291a971a951a195a9519251))).map Grid.toRows)
private def box18909_14_gram208_run0 : Option (Grid 12) := box18909_14_gram208_run0Rows.map Grid.ofRows
private theorem box18909_14_gram208_run0_eq : (box18909_14_gram204_right.bind (run row18909Orientation.signs 32 0x639565326395653263956532213032102195639021303210539792a5a1952195605275a1a97190515031539792a56395a19575a1a291a971a951a195a9519251)) = box18909_14_gram208_run0 := by decide +kernel

private theorem box18909_14_gram208_run : box18909_14_gram204_right.bind (run row18909Orientation.signs 32 0x639565326395653263956532213032102195639021303210539792a5a1952195605275a1a97190515031539792a56395a19575a1a291a971a951a195a9519251) = box18909_14_gram208_run0 :=
  box18909_14_gram208_run0_eq

private def box18909_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram208_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram208_left : Option (Grid 12) := box18909_14_gram208_leftRows.map Grid.ofRows
private theorem box18909_14_gram208_left_eq : splitChild? row18909Orientation.signs box18909_14_gram208_run0 0 0 1 9 (43118503340639) false = box18909_14_gram208_left := by decide +kernel

private def box18909_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram208_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram208_right : Option (Grid 12) := box18909_14_gram208_rightRows.map Grid.ofRows
private theorem box18909_14_gram208_right_eq : splitChild? row18909Orientation.signs box18909_14_gram208_run0 0 0 1 9 (43118503340639) true = box18909_14_gram208_right := by decide +kernel

private def box18909_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram208_left.bind (run row18909Orientation.signs 7 0x953153a993a7a397a391a971a951))).map Grid.toRows)
private def box18909_14_gram209_run0 : Option (Grid 12) := box18909_14_gram209_run0Rows.map Grid.ofRows
private theorem box18909_14_gram209_run0_eq : (box18909_14_gram208_left.bind (run row18909Orientation.signs 7 0x953153a993a7a397a391a971a951)) = box18909_14_gram209_run0 := by decide +kernel

private theorem box18909_14_gram209_run : box18909_14_gram208_left.bind (run row18909Orientation.signs 7 0x953153a993a7a397a391a971a951) = box18909_14_gram209_run0 :=
  box18909_14_gram209_run0_eq

def box18909_14_gram209 : Tree 12 := .close 7 0x953153a993a7a397a391a971a951
private theorem box18909_14_gram209_checked : box18909_14_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram208_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram209_run (by decide +kernel)

private def box18909_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram208_right.bind (run row18909Orientation.signs 32 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a3975397a8b6a195b2656152a052653275a1a69186916391a971a951a831a0314380a2402130a310321086baa397b5a64296219692a56495a195619498536152a0526532a691a4916391a291a971a951a451645140518541a831a031a840a397a495a395a19561947193645381436152a052653254914391a9519251903121303210))).map Grid.toRows)
private def box18909_14_gram210_run0 : Option (Grid 12) := box18909_14_gram210_run0Rows.map Grid.ofRows
private theorem box18909_14_gram210_run0_eq : (box18909_14_gram208_right.bind (run row18909Orientation.signs 32 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a3975397a8b6a195b2656152a052653275a1a69186916391a971a951a831a0314380a2402130a310321086baa397b5a64296219692a56495a195619498536152a0526532a691a4916391a291a971a951a451645140518541a831a031a840a397a495a395a19561947193645381436152a052653254914391a9519251903121303210)) = box18909_14_gram210_run0 := by decide +kernel

private def box18909_14_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram210_run0.bind (run row18909Orientation.signs 32 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a3975397a8b6a195b2656152a052653275a1a69186916391a971a951a831a0314380a2402130a310321086baa397b5a64296219692a56495a195619498536152a052))).map Grid.toRows)
private def box18909_14_gram210_run32 : Option (Grid 12) := box18909_14_gram210_run32Rows.map Grid.ofRows
private theorem box18909_14_gram210_run32_eq : (box18909_14_gram210_run0.bind (run row18909Orientation.signs 32 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a3975397a8b6a195b2656152a052653275a1a69186916391a971a951a831a0314380a2402130a310321086baa397b5a64296219692a56495a195619498536152a052)) = box18909_14_gram210_run32 := by decide +kernel

private def box18909_14_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram210_run32.bind (run row18909Orientation.signs 24 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a397))).map Grid.toRows)
private def box18909_14_gram210_run64 : Option (Grid 12) := box18909_14_gram210_run64Rows.map Grid.ofRows
private theorem box18909_14_gram210_run64_eq : (box18909_14_gram210_run32.bind (run row18909Orientation.signs 24 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a397)) = box18909_14_gram210_run64 := by decide +kernel

private theorem box18909_14_gram210_run : box18909_14_gram208_right.bind (run row18909Orientation.signs 88 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a3975397a8b6a195b2656152a052653275a1a69186916391a971a951a831a0314380a2402130a310321086baa397b5a64296219692a56495a195619498536152a0526532a691a4916391a291a971a951a451645140518541a831a031a840a397a495a395a19561947193645381436152a052653254914391a9519251903121303210) = box18909_14_gram210_run64 :=
  run_from_eq row18909Orientation.signs 32 56 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a3975397a8b6a195b2656152a052653275a1a69186916391a971a951a831a0314380a2402130a310321086baa397b5a64296219692a56495a195619498536152a0526532a691a4916391a291a971a951a451645140518541a831a031a840a397a495a395a19561947193645381436152a052653254914391a9519251903121303210 box18909_14_gram210_run0_eq (run_from_eq row18909Orientation.signs 32 24 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a3975397a8b6a195b2656152a052653275a1a69186916391a971a951a831a0314380a2402130a310321086baa397b5a64296219692a56495a195619498536152a052 box18909_14_gram210_run32_eq (box18909_14_gram210_run64_eq))

def box18909_14_gram210 : Tree 12 := .close 88 0xa0b8b0a8a8b680969865b084b4a39853b0626052653243a190a160a1a6918691a49163915031a31086bab0a9b3a8a3975397a8b6a195b2656152a052653275a1a69186916391a971a951a831a0314380a2402130a310321086baa397b5a64296219692a56495a195619498536152a0526532a691a4916391a291a971a951a451645140518541a831a031a840a397a495a395a19561947193645381436152a052653254914391a9519251903121303210
private theorem box18909_14_gram210_checked : box18909_14_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram208_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram210_run (by decide +kernel)

def box18909_14_gram208 : Tree 12 := .split 32 0x639565326395653263956532213032102195639021303210539792a5a1952195605275a1a97190515031539792a56395a19575a1a291a971a951a195a9519251 1 9 (43118503340639) box18909_14_gram209 box18909_14_gram210
private theorem box18909_14_gram208_checked : box18909_14_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram204_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram208_run box18909_14_gram208_left_eq box18909_14_gram208_right_eq box18909_14_gram209_checked box18909_14_gram210_checked

def box18909_14_gram204 : Tree 12 := .split 5 0xa971a195a971a1957193 5 9 (86603111182232) box18909_14_gram205 box18909_14_gram208
private theorem box18909_14_gram204_checked : box18909_14_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram203_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram204_run box18909_14_gram204_left_eq box18909_14_gram204_right_eq box18909_14_gram205_checked box18909_14_gram208_checked

private def box18909_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram203_right.bind (run row18909Orientation.signs 4 0x6593719390316390))).map Grid.toRows)
private def box18909_14_gram211_run0 : Option (Grid 12) := box18909_14_gram211_run0Rows.map Grid.ofRows
private theorem box18909_14_gram211_run0_eq : (box18909_14_gram203_right.bind (run row18909Orientation.signs 4 0x6593719390316390)) = box18909_14_gram211_run0 := by decide +kernel

private theorem box18909_14_gram211_run : box18909_14_gram203_right.bind (run row18909Orientation.signs 4 0x6593719390316390) = box18909_14_gram211_run0 :=
  box18909_14_gram211_run0_eq

private def box18909_14_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram211_run0 0 0 5 9 (86603111182232) false).map Grid.toRows)
private def box18909_14_gram211_left : Option (Grid 12) := box18909_14_gram211_leftRows.map Grid.ofRows
private theorem box18909_14_gram211_left_eq : splitChild? row18909Orientation.signs box18909_14_gram211_run0 0 0 5 9 (86603111182232) false = box18909_14_gram211_left := by decide +kernel

private def box18909_14_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram211_run0 0 0 5 9 (86603111182232) true).map Grid.toRows)
private def box18909_14_gram211_right : Option (Grid 12) := box18909_14_gram211_rightRows.map Grid.ofRows
private theorem box18909_14_gram211_right_eq : splitChild? row18909Orientation.signs box18909_14_gram211_run0 0 0 5 9 (86603111182232) true = box18909_14_gram211_right := by decide +kernel

private def box18909_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram211_left.bind (run row18909Orientation.signs 29 0x6395a195215361526532a971213032106395a19521536532a97121303210a1952153a9714380213032106390213032106395a195619521535391))).map Grid.toRows)
private def box18909_14_gram212_run0 : Option (Grid 12) := box18909_14_gram212_run0Rows.map Grid.ofRows
private theorem box18909_14_gram212_run0_eq : (box18909_14_gram211_left.bind (run row18909Orientation.signs 29 0x6395a195215361526532a971213032106395a19521536532a97121303210a1952153a9714380213032106390213032106395a195619521535391)) = box18909_14_gram212_run0 := by decide +kernel

private theorem box18909_14_gram212_run : box18909_14_gram211_left.bind (run row18909Orientation.signs 29 0x6395a195215361526532a971213032106395a19521536532a97121303210a1952153a9714380213032106390213032106395a195619521535391) = box18909_14_gram212_run0 :=
  box18909_14_gram212_run0_eq

private def box18909_14_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram212_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram212_left : Option (Grid 12) := box18909_14_gram212_leftRows.map Grid.ofRows
private theorem box18909_14_gram212_left_eq : splitChild? row18909Orientation.signs box18909_14_gram212_run0 0 0 1 9 (43118503340639) false = box18909_14_gram212_left := by decide +kernel

private def box18909_14_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram212_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram212_right : Option (Grid 12) := box18909_14_gram212_rightRows.map Grid.ofRows
private theorem box18909_14_gram212_right_eq : splitChild? row18909Orientation.signs box18909_14_gram212_run0 0 0 1 9 (43118503340639) true = box18909_14_gram212_right := by decide +kernel

private def box18909_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram212_left.bind (run row18909Orientation.signs 22 0x2196619464329132613232919251923142312130321021956392923121303210219343914291329192519231))).map Grid.toRows)
private def box18909_14_gram213_run0 : Option (Grid 12) := box18909_14_gram213_run0Rows.map Grid.ofRows
private theorem box18909_14_gram213_run0_eq : (box18909_14_gram212_left.bind (run row18909Orientation.signs 22 0x2196619464329132613232919251923142312130321021956392923121303210219343914291329192519231)) = box18909_14_gram213_run0 := by decide +kernel

private theorem box18909_14_gram213_run : box18909_14_gram212_left.bind (run row18909Orientation.signs 22 0x2196619464329132613232919251923142312130321021956392923121303210219343914291329192519231) = box18909_14_gram213_run0 :=
  box18909_14_gram213_run0_eq

def box18909_14_gram213 : Tree 12 := .close 22 0x2196619464329132613232919251923142312130321021956392923121303210219343914291329192519231
private theorem box18909_14_gram213_checked : box18909_14_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram212_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram213_run (by decide +kernel)

private def box18909_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram212_right.bind (run row18909Orientation.signs 32 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a691926142518541923154216321532143212130321086ba42962196649563956195619492536472653272a1a691769163917291a9719261a8412130321042962196a1956195619492538143653264a172a1a691a49174916391a291a97143519251425121303210a495a1956194719364532153615265325491639153914391a97121303210))).map Grid.toRows)
private def box18909_14_gram214_run0 : Option (Grid 12) := box18909_14_gram214_run0Rows.map Grid.ofRows
private theorem box18909_14_gram214_run0_eq : (box18909_14_gram212_right.bind (run row18909Orientation.signs 32 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a691926142518541923154216321532143212130321086ba42962196649563956195619492536472653272a1a691769163917291a9719261a8412130321042962196a1956195619492538143653264a172a1a691a49174916391a291a97143519251425121303210a495a1956194719364532153615265325491639153914391a97121303210)) = box18909_14_gram214_run0 := by decide +kernel

private def box18909_14_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram214_run0.bind (run row18909Orientation.signs 32 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a691926142518541923154216321532143212130321086ba42962196649563956195619492536472653272a1a691769163917291a9719261a8412130321042962196a1956195))).map Grid.toRows)
private def box18909_14_gram214_run32 : Option (Grid 12) := box18909_14_gram214_run32Rows.map Grid.ofRows
private theorem box18909_14_gram214_run32_eq : (box18909_14_gram214_run0.bind (run row18909Orientation.signs 32 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a691926142518541923154216321532143212130321086ba42962196649563956195619492536472653272a1a691769163917291a9719261a8412130321042962196a1956195)) = box18909_14_gram214_run32 := by decide +kernel

private def box18909_14_gram214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram214_run32.bind (run row18909Orientation.signs 20 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a69192614251))).map Grid.toRows)
private def box18909_14_gram214_run64 : Option (Grid 12) := box18909_14_gram214_run64Rows.map Grid.ofRows
private theorem box18909_14_gram214_run64_eq : (box18909_14_gram214_run32.bind (run row18909Orientation.signs 20 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a69192614251)) = box18909_14_gram214_run64 := by decide +kernel

private theorem box18909_14_gram214_run : box18909_14_gram212_right.bind (run row18909Orientation.signs 84 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a691926142518541923154216321532143212130321086ba42962196649563956195619492536472653272a1a691769163917291a9719261a8412130321042962196a1956195619492538143653264a172a1a691a49174916391a291a97143519251425121303210a495a1956194719364532153615265325491639153914391a97121303210) = box18909_14_gram214_run64 :=
  run_from_eq row18909Orientation.signs 32 52 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a691926142518541923154216321532143212130321086ba42962196649563956195619492536472653272a1a691769163917291a9719261a8412130321042962196a1956195619492538143653264a172a1a691a49174916391a291a97143519251425121303210a495a1956194719364532153615265325491639153914391a97121303210 box18909_14_gram214_run0_eq (run_from_eq row18909Orientation.signs 32 20 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a691926142518541923154216321532143212130321086ba42962196649563956195619492536472653272a1a691769163917291a9719261a8412130321042962196a1956195 box18909_14_gram214_run32_eq (box18909_14_gram214_run64_eq))

def box18909_14_gram214 : Tree 12 := .close 84 0x61baa6b8b198a8b6b986b1a59865b165985386538543814363924392b56261526532a691926142518541923154216321532143212130321086ba42962196649563956195619492536472653272a1a691769163917291a9719261a8412130321042962196a1956195619492538143653264a172a1a691a49174916391a291a97143519251425121303210a495a1956194719364532153615265325491639153914391a97121303210
private theorem box18909_14_gram214_checked : box18909_14_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram212_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram214_run (by decide +kernel)

def box18909_14_gram212 : Tree 12 := .split 29 0x6395a195215361526532a971213032106395a19521536532a97121303210a1952153a9714380213032106390213032106395a195619521535391 1 9 (43118503340639) box18909_14_gram213 box18909_14_gram214
private theorem box18909_14_gram212_checked : box18909_14_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram211_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram212_run box18909_14_gram212_left_eq box18909_14_gram212_right_eq box18909_14_gram213_checked box18909_14_gram214_checked

private def box18909_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram211_right.bind (run row18909Orientation.signs 32 0x4296615265326432a97142314321213032104296a195219363926432a971a951925192314231213032104296a19521936392a971a9519251923121303210a195649321936392a971a951925142519231438021303210a1952193a971a951925192316390213032106395a195219392519051))).map Grid.toRows)
private def box18909_14_gram215_run0 : Option (Grid 12) := box18909_14_gram215_run0Rows.map Grid.ofRows
private theorem box18909_14_gram215_run0_eq : (box18909_14_gram211_right.bind (run row18909Orientation.signs 32 0x4296615265326432a97142314321213032104296a195219363926432a971a951925192314231213032104296a19521936392a971a9519251923121303210a195649321936392a971a951925142519231438021303210a1952193a971a951925192316390213032106395a195219392519051)) = box18909_14_gram215_run0 := by decide +kernel

private def box18909_14_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram215_run0.bind (run row18909Orientation.signs 25 0x4296615265326432a97142314321213032104296a195219363926432a971a951925192314231213032104296a19521936392))).map Grid.toRows)
private def box18909_14_gram215_run32 : Option (Grid 12) := box18909_14_gram215_run32Rows.map Grid.ofRows
private theorem box18909_14_gram215_run32_eq : (box18909_14_gram215_run0.bind (run row18909Orientation.signs 25 0x4296615265326432a97142314321213032104296a195219363926432a971a951925192314231213032104296a19521936392)) = box18909_14_gram215_run32 := by decide +kernel

private theorem box18909_14_gram215_run : box18909_14_gram211_right.bind (run row18909Orientation.signs 57 0x4296615265326432a97142314321213032104296a195219363926432a971a951925192314231213032104296a19521936392a971a9519251923121303210a195649321936392a971a951925142519231438021303210a1952193a971a951925192316390213032106395a195219392519051) = box18909_14_gram215_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x4296615265326432a97142314321213032104296a195219363926432a971a951925192314231213032104296a19521936392a971a9519251923121303210a195649321936392a971a951925142519231438021303210a1952193a971a951925192316390213032106395a195219392519051 box18909_14_gram215_run0_eq (box18909_14_gram215_run32_eq)

private def box18909_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram215_run32 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram215_left : Option (Grid 12) := box18909_14_gram215_leftRows.map Grid.ofRows
private theorem box18909_14_gram215_left_eq : splitChild? row18909Orientation.signs box18909_14_gram215_run32 0 0 1 9 (43118503340639) false = box18909_14_gram215_left := by decide +kernel

private def box18909_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram215_run32 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram215_right : Option (Grid 12) := box18909_14_gram215_rightRows.map Grid.ofRows
private theorem box18909_14_gram215_right_eq : splitChild? row18909Orientation.signs box18909_14_gram215_run32 0 0 1 9 (43118503340639) true = box18909_14_gram215_right := by decide +kernel

private def box18909_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram215_left.bind (run row18909Orientation.signs 2 0x91529231))).map Grid.toRows)
private def box18909_14_gram216_run0 : Option (Grid 12) := box18909_14_gram216_run0Rows.map Grid.ofRows
private theorem box18909_14_gram216_run0_eq : (box18909_14_gram215_left.bind (run row18909Orientation.signs 2 0x91529231)) = box18909_14_gram216_run0 := by decide +kernel

private theorem box18909_14_gram216_run : box18909_14_gram215_left.bind (run row18909Orientation.signs 2 0x91529231) = box18909_14_gram216_run0 :=
  box18909_14_gram216_run0_eq

def box18909_14_gram216 : Tree 12 := .close 2 0x91529231
private theorem box18909_14_gram216_checked : box18909_14_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram215_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram216_run (by decide +kernel)

private def box18909_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram215_right.bind (run row18909Orientation.signs 32 0x40a8a8b686538543639243929362a0526532a691a491a2914291a9719261a951a841854192315031a621a4216321532143212130321042962196a495a1956194719364534253814363926192a69154915391a291a95192519231432121303210))).map Grid.toRows)
private def box18909_14_gram217_run0 : Option (Grid 12) := box18909_14_gram217_run0Rows.map Grid.ofRows
private theorem box18909_14_gram217_run0_eq : (box18909_14_gram215_right.bind (run row18909Orientation.signs 32 0x40a8a8b686538543639243929362a0526532a691a491a2914291a9719261a951a841854192315031a621a4216321532143212130321042962196a495a1956194719364534253814363926192a69154915391a291a95192519231432121303210)) = box18909_14_gram217_run0 := by decide +kernel

private def box18909_14_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram217_run0.bind (run row18909Orientation.signs 16 0x40a8a8b686538543639243929362a0526532a691a491a2914291a9719261a951))).map Grid.toRows)
private def box18909_14_gram217_run32 : Option (Grid 12) := box18909_14_gram217_run32Rows.map Grid.ofRows
private theorem box18909_14_gram217_run32_eq : (box18909_14_gram217_run0.bind (run row18909Orientation.signs 16 0x40a8a8b686538543639243929362a0526532a691a491a2914291a9719261a951)) = box18909_14_gram217_run32 := by decide +kernel

private theorem box18909_14_gram217_run : box18909_14_gram215_right.bind (run row18909Orientation.signs 48 0x40a8a8b686538543639243929362a0526532a691a491a2914291a9719261a951a841854192315031a621a4216321532143212130321042962196a495a1956194719364534253814363926192a69154915391a291a95192519231432121303210) = box18909_14_gram217_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x40a8a8b686538543639243929362a0526532a691a491a2914291a9719261a951a841854192315031a621a4216321532143212130321042962196a495a1956194719364534253814363926192a69154915391a291a95192519231432121303210 box18909_14_gram217_run0_eq (box18909_14_gram217_run32_eq)

def box18909_14_gram217 : Tree 12 := .close 48 0x40a8a8b686538543639243929362a0526532a691a491a2914291a9719261a951a841854192315031a621a4216321532143212130321042962196a495a1956194719364534253814363926192a69154915391a291a95192519231432121303210
private theorem box18909_14_gram217_checked : box18909_14_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram215_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram217_run (by decide +kernel)

def box18909_14_gram215 : Tree 12 := .split 57 0x4296615265326432a97142314321213032104296a195219363926432a971a951925192314231213032104296a19521936392a971a9519251923121303210a195649321936392a971a951925142519231438021303210a1952193a971a951925192316390213032106395a195219392519051 1 9 (43118503340639) box18909_14_gram216 box18909_14_gram217
private theorem box18909_14_gram215_checked : box18909_14_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram211_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram215_run box18909_14_gram215_left_eq box18909_14_gram215_right_eq box18909_14_gram216_checked box18909_14_gram217_checked

def box18909_14_gram211 : Tree 12 := .split 4 0x6593719390316390 5 9 (86603111182232) box18909_14_gram212 box18909_14_gram215
private theorem box18909_14_gram211_checked : box18909_14_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram203_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram211_run box18909_14_gram211_left_eq box18909_14_gram211_right_eq box18909_14_gram212_checked box18909_14_gram215_checked

def box18909_14_gram203 : Tree 12 := .split 2 0x43919031 3 9 (-96485009565134) box18909_14_gram204 box18909_14_gram211
theorem box18909_14_gram203_checked : box18909_14_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram202_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram203_run box18909_14_gram203_left_eq box18909_14_gram203_right_eq box18909_14_gram204_checked box18909_14_gram211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
