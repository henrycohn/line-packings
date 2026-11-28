module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_5_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram226_left.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
private def box18909_5_gram227_run0 : Option (Grid 12) := box18909_5_gram227_run0Rows.map Grid.ofRows
private theorem box18909_5_gram227_run0_eq : (box18909_5_gram226_left.bind (run row18909Orientation.signs 1 0x9532)) = box18909_5_gram227_run0 := by decide +kernel

private theorem box18909_5_gram227_run : box18909_5_gram226_left.bind (run row18909Orientation.signs 1 0x9532) = box18909_5_gram227_run0 :=
  box18909_5_gram227_run0_eq

private def box18909_5_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram227_run0 0 0 5 9 (162872794483211) false).map Grid.toRows)
private def box18909_5_gram227_left : Option (Grid 12) := box18909_5_gram227_leftRows.map Grid.ofRows
private theorem box18909_5_gram227_left_eq : splitChild? row18909Orientation.signs box18909_5_gram227_run0 0 0 5 9 (162872794483211) false = box18909_5_gram227_left := by decide +kernel

private def box18909_5_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram227_run0 0 0 5 9 (162872794483211) true).map Grid.toRows)
private def box18909_5_gram227_right : Option (Grid 12) := box18909_5_gram227_rightRows.map Grid.ofRows
private theorem box18909_5_gram227_right_eq : splitChild? row18909Orientation.signs box18909_5_gram227_run0 0 0 5 9 (162872794483211) true = box18909_5_gram227_right := by decide +kernel

private theorem box18909_5_gram228_run : box18909_5_gram227_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram227_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram227_left

private def box18909_5_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram227_left 0 0 1 9 (110426758263171) false).map Grid.toRows)
private def box18909_5_gram228_left : Option (Grid 12) := box18909_5_gram228_leftRows.map Grid.ofRows
private theorem box18909_5_gram228_left_eq : splitChild? row18909Orientation.signs box18909_5_gram227_left 0 0 1 9 (110426758263171) false = box18909_5_gram228_left := by decide +kernel

private def box18909_5_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram227_left 0 0 1 9 (110426758263171) true).map Grid.toRows)
private def box18909_5_gram228_right : Option (Grid 12) := box18909_5_gram228_rightRows.map Grid.ofRows
private theorem box18909_5_gram228_right_eq : splitChild? row18909Orientation.signs box18909_5_gram227_left 0 0 1 9 (110426758263171) true = box18909_5_gram228_right := by decide +kernel

private def box18909_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram228_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1957591))).map Grid.toRows)
private def box18909_5_gram229_run0 : Option (Grid 12) := box18909_5_gram229_run0Rows.map Grid.ofRows
private theorem box18909_5_gram229_run0_eq : (box18909_5_gram228_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1957591)) = box18909_5_gram229_run0 := by decide +kernel

private theorem box18909_5_gram229_run : box18909_5_gram228_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1957591) = box18909_5_gram229_run0 :=
  box18909_5_gram229_run0_eq

private def box18909_5_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram229_run0 0 0 3 9 (-89116408366095) false).map Grid.toRows)
private def box18909_5_gram229_left : Option (Grid 12) := box18909_5_gram229_leftRows.map Grid.ofRows
private theorem box18909_5_gram229_left_eq : splitChild? row18909Orientation.signs box18909_5_gram229_run0 0 0 3 9 (-89116408366095) false = box18909_5_gram229_left := by decide +kernel

private def box18909_5_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram229_run0 0 0 3 9 (-89116408366095) true).map Grid.toRows)
private def box18909_5_gram229_right : Option (Grid 12) := box18909_5_gram229_rightRows.map Grid.ofRows
private theorem box18909_5_gram229_right_eq : splitChild? row18909Orientation.signs box18909_5_gram229_run0 0 0 3 9 (-89116408366095) true = box18909_5_gram229_right := by decide +kernel

private def box18909_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram229_left.bind (run row18909Orientation.signs 15 0x312032a5a293a9539253a352a971a231a3975397a195759375a1a971a951))).map Grid.toRows)
private def box18909_5_gram230_run0 : Option (Grid 12) := box18909_5_gram230_run0Rows.map Grid.ofRows
private theorem box18909_5_gram230_run0_eq : (box18909_5_gram229_left.bind (run row18909Orientation.signs 15 0x312032a5a293a9539253a352a971a231a3975397a195759375a1a971a951)) = box18909_5_gram230_run0 := by decide +kernel

private theorem box18909_5_gram230_run : box18909_5_gram229_left.bind (run row18909Orientation.signs 15 0x312032a5a293a9539253a352a971a231a3975397a195759375a1a971a951) = box18909_5_gram230_run0 :=
  box18909_5_gram230_run0_eq

def box18909_5_gram230 : Tree 12 := .close 15 0x312032a5a293a9539253a352a971a231a3975397a195759375a1a971a951
private theorem box18909_5_gram230_checked : box18909_5_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram229_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram230_run (by decide +kernel)

private def box18909_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram229_right.bind (run row18909Orientation.signs 18 0xa397a05275a1a271a951a195a29372937291a971a9517251a397a19575939253a971a951))).map Grid.toRows)
private def box18909_5_gram231_run0 : Option (Grid 12) := box18909_5_gram231_run0Rows.map Grid.ofRows
private theorem box18909_5_gram231_run0_eq : (box18909_5_gram229_right.bind (run row18909Orientation.signs 18 0xa397a05275a1a271a951a195a29372937291a971a9517251a397a19575939253a971a951)) = box18909_5_gram231_run0 := by decide +kernel

private theorem box18909_5_gram231_run : box18909_5_gram229_right.bind (run row18909Orientation.signs 18 0xa397a05275a1a271a951a195a29372937291a971a9517251a397a19575939253a971a951) = box18909_5_gram231_run0 :=
  box18909_5_gram231_run0_eq

private def box18909_5_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram231_run0 0 0 5 9 (145845113346266) false).map Grid.toRows)
private def box18909_5_gram231_left : Option (Grid 12) := box18909_5_gram231_leftRows.map Grid.ofRows
private theorem box18909_5_gram231_left_eq : splitChild? row18909Orientation.signs box18909_5_gram231_run0 0 0 5 9 (145845113346266) false = box18909_5_gram231_left := by decide +kernel

private def box18909_5_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram231_run0 0 0 5 9 (145845113346266) true).map Grid.toRows)
private def box18909_5_gram231_right : Option (Grid 12) := box18909_5_gram231_rightRows.map Grid.ofRows
private theorem box18909_5_gram231_right_eq : splitChild? row18909Orientation.signs box18909_5_gram231_run0 0 0 5 9 (145845113346266) true = box18909_5_gram231_right := by decide +kernel

private def box18909_5_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram231_left.bind (run row18909Orientation.signs 32 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a97321536152a052653275a1a271a951a03164a06390a480a8402130a3103210a397539772a56395a19575937293a9732153a052605275a160a1a691a491a971a271a95190514051a0315031a3103210a397539792a572a5a195619521536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051))).map Grid.toRows)
private def box18909_5_gram232_run0 : Option (Grid 12) := box18909_5_gram232_run0Rows.map Grid.ofRows
private theorem box18909_5_gram232_run0_eq : (box18909_5_gram231_left.bind (run row18909Orientation.signs 32 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a97321536152a052653275a1a271a951a03164a06390a480a8402130a3103210a397539772a56395a19575937293a9732153a052605275a160a1a691a491a971a271a95190514051a0315031a3103210a397539792a572a5a195619521536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051)) = box18909_5_gram232_run0 := by decide +kernel

private def box18909_5_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram232_run0.bind (run row18909Orientation.signs 32 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a97321536152a052653275a1a271a951a03164a06390a480a8402130a3103210a397539772a56395a19575937293a9732153a052605275a160a1a691a491a971a271a951))).map Grid.toRows)
private def box18909_5_gram232_run32 : Option (Grid 12) := box18909_5_gram232_run32Rows.map Grid.ofRows
private theorem box18909_5_gram232_run32_eq : (box18909_5_gram232_run0.bind (run row18909Orientation.signs 32 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a97321536152a052653275a1a271a951a03164a06390a480a8402130a3103210a397539772a56395a19575937293a9732153a052605275a160a1a691a491a971a271a951)) = box18909_5_gram232_run32 := by decide +kernel

private def box18909_5_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram232_run32.bind (run row18909Orientation.signs 27 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a9732153))).map Grid.toRows)
private def box18909_5_gram232_run64 : Option (Grid 12) := box18909_5_gram232_run64Rows.map Grid.ofRows
private theorem box18909_5_gram232_run64_eq : (box18909_5_gram232_run32.bind (run row18909Orientation.signs 27 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a9732153)) = box18909_5_gram232_run64 := by decide +kernel

private theorem box18909_5_gram232_run : box18909_5_gram231_left.bind (run row18909Orientation.signs 91 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a97321536152a052653275a1a271a951a03164a06390a480a8402130a3103210a397539772a56395a19575937293a9732153a052605275a160a1a691a491a971a271a95190514051a0315031a3103210a397539792a572a5a195619521536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051) = box18909_5_gram232_run64 :=
  run_from_eq row18909Orientation.signs 32 59 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a97321536152a052653275a1a271a951a03164a06390a480a8402130a3103210a397539772a56395a19575937293a9732153a052605275a160a1a691a491a971a271a95190514051a0315031a3103210a397539792a572a5a195619521536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051 box18909_5_gram232_run0_eq (run_from_eq row18909Orientation.signs 32 27 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a97321536152a052653275a1a271a951a03164a06390a480a8402130a3103210a397539772a56395a19575937293a9732153a052605275a160a1a691a491a971a271a951 box18909_5_gram232_run32_eq (box18909_5_gram232_run64_eq))

def box18909_5_gram232 : Tree 12 := .close 91 0xa62161a021a0a610a1956194a9732153a0526052653263a1a691a95164516051a0315031a310a2103210a3975397a1956194a97321536152a052653275a1a271a951a03164a06390a480a8402130a3103210a397539772a56395a19575937293a9732153a052605275a160a1a691a491a971a271a95190514051a0315031a3103210a397539792a572a5a195619521536152a052653275a1a971a271a951a0316390539772a5a4956395a195a9757593a09354919051
private theorem box18909_5_gram232_checked : box18909_5_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram231_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram232_run (by decide +kernel)

private def box18909_5_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram231_right.bind (run row18909Orientation.signs 7 0x312032a52195a271a39772a5a951))).map Grid.toRows)
private def box18909_5_gram233_run0 : Option (Grid 12) := box18909_5_gram233_run0Rows.map Grid.ofRows
private theorem box18909_5_gram233_run0_eq : (box18909_5_gram231_right.bind (run row18909Orientation.signs 7 0x312032a52195a271a39772a5a951)) = box18909_5_gram233_run0 := by decide +kernel

private theorem box18909_5_gram233_run : box18909_5_gram231_right.bind (run row18909Orientation.signs 7 0x312032a52195a271a39772a5a951) = box18909_5_gram233_run0 :=
  box18909_5_gram233_run0_eq

def box18909_5_gram233 : Tree 12 := .close 7 0x312032a52195a271a39772a5a951
private theorem box18909_5_gram233_checked : box18909_5_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram231_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram233_run (by decide +kernel)

def box18909_5_gram231 : Tree 12 := .split 18 0xa397a05275a1a271a951a195a29372937291a971a9517251a397a19575939253a971a951 5 9 (145845113346266) box18909_5_gram232 box18909_5_gram233
private theorem box18909_5_gram231_checked : box18909_5_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram229_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram231_run box18909_5_gram231_left_eq box18909_5_gram231_right_eq box18909_5_gram232_checked box18909_5_gram233_checked

def box18909_5_gram229 : Tree 12 := .split 6 0xa195a971a195a971a1957591 3 9 (-89116408366095) box18909_5_gram230 box18909_5_gram231
private theorem box18909_5_gram229_checked : box18909_5_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram228_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram229_run box18909_5_gram229_left_eq box18909_5_gram229_right_eq box18909_5_gram230_checked box18909_5_gram231_checked

private def box18909_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram228_right.bind (run row18909Orientation.signs 32 0x2153759174914031a321213043914351905153413210a195619491742153749154914391a971a47153416395a1959174749154914391a971a19591747491a971a397a097a19581947194917470937491a9719051))).map Grid.toRows)
private def box18909_5_gram234_run0 : Option (Grid 12) := box18909_5_gram234_run0Rows.map Grid.ofRows
private theorem box18909_5_gram234_run0_eq : (box18909_5_gram228_right.bind (run row18909Orientation.signs 32 0x2153759174914031a321213043914351905153413210a195619491742153749154914391a971a47153416395a1959174749154914391a971a19591747491a971a397a097a19581947194917470937491a9719051)) = box18909_5_gram234_run0 := by decide +kernel

private def box18909_5_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram234_run0.bind (run row18909Orientation.signs 10 0x2153759174914031a32121304391435190515341))).map Grid.toRows)
private def box18909_5_gram234_run32 : Option (Grid 12) := box18909_5_gram234_run32Rows.map Grid.ofRows
private theorem box18909_5_gram234_run32_eq : (box18909_5_gram234_run0.bind (run row18909Orientation.signs 10 0x2153759174914031a32121304391435190515341)) = box18909_5_gram234_run32 := by decide +kernel

private theorem box18909_5_gram234_run : box18909_5_gram228_right.bind (run row18909Orientation.signs 42 0x2153759174914031a321213043914351905153413210a195619491742153749154914391a971a47153416395a1959174749154914391a971a19591747491a971a397a097a19581947194917470937491a9719051) = box18909_5_gram234_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x2153759174914031a321213043914351905153413210a195619491742153749154914391a971a47153416395a1959174749154914391a971a19591747491a971a397a097a19581947194917470937491a9719051 box18909_5_gram234_run0_eq (box18909_5_gram234_run32_eq)

private def box18909_5_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram234_run32 0 0 3 9 (-89116408366095) false).map Grid.toRows)
private def box18909_5_gram234_left : Option (Grid 12) := box18909_5_gram234_leftRows.map Grid.ofRows
private theorem box18909_5_gram234_left_eq : splitChild? row18909Orientation.signs box18909_5_gram234_run32 0 0 3 9 (-89116408366095) false = box18909_5_gram234_left := by decide +kernel

private def box18909_5_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram234_run32 0 0 3 9 (-89116408366095) true).map Grid.toRows)
private def box18909_5_gram234_right : Option (Grid 12) := box18909_5_gram234_rightRows.map Grid.ofRows
private theorem box18909_5_gram234_right_eq : splitChild? row18909Orientation.signs box18909_5_gram234_run32 0 0 3 9 (-89116408366095) true = box18909_5_gram234_right := by decide +kernel

private def box18909_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram234_left.bind (run row18909Orientation.signs 8 0x3120329772a57593a293925375a19531))).map Grid.toRows)
private def box18909_5_gram235_run0 : Option (Grid 12) := box18909_5_gram235_run0Rows.map Grid.ofRows
private theorem box18909_5_gram235_run0_eq : (box18909_5_gram234_left.bind (run row18909Orientation.signs 8 0x3120329772a57593a293925375a19531)) = box18909_5_gram235_run0 := by decide +kernel

private theorem box18909_5_gram235_run : box18909_5_gram234_left.bind (run row18909Orientation.signs 8 0x3120329772a57593a293925375a19531) = box18909_5_gram235_run0 :=
  box18909_5_gram235_run0_eq

def box18909_5_gram235 : Tree 12 := .close 8 0x3120329772a57593a293925375a19531
private theorem box18909_5_gram235_checked : box18909_5_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram234_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram235_run (by decide +kernel)

private def box18909_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram234_right.bind (run row18909Orientation.signs 32 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480a840a31072a5a195a9736152a0526052653275a1a691a491a971a271a07150716390a31072a5a195729392536152a0526052653275a1a971a271a0715071639021303210b49872a5a195a293729392532153a352605275a1a97150717290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210))).map Grid.toRows)
private def box18909_5_gram236_run0 : Option (Grid 12) := box18909_5_gram236_run0Rows.map Grid.ofRows
private theorem box18909_5_gram236_run0_eq : (box18909_5_gram234_right.bind (run row18909Orientation.signs 32 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480a840a31072a5a195a9736152a0526052653275a1a691a491a971a271a07150716390a31072a5a195729392536152a0526052653275a1a971a271a0715071639021303210b49872a5a195a293729392532153a352605275a1a97150717290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210)) = box18909_5_gram236_run0 := by decide +kernel

private def box18909_5_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram236_run0.bind (run row18909Orientation.signs 32 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480a840a31072a5a195a9736152a0526052653275a1a691a491a971a271a07150716390a31072a5a195729392536152a0526052653275a1a971a271a07150716390))).map Grid.toRows)
private def box18909_5_gram236_run32 : Option (Grid 12) := box18909_5_gram236_run32Rows.map Grid.ofRows
private theorem box18909_5_gram236_run32_eq : (box18909_5_gram236_run0.bind (run row18909Orientation.signs 32 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480a840a31072a5a195a9736152a0526052653275a1a691a491a971a271a07150716390a31072a5a195729392536152a0526052653275a1a971a271a07150716390)) = box18909_5_gram236_run32 := by decide +kernel

private def box18909_5_gram236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram236_run32.bind (run row18909Orientation.signs 32 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480))).map Grid.toRows)
private def box18909_5_gram236_run64 : Option (Grid 12) := box18909_5_gram236_run64Rows.map Grid.ofRows
private theorem box18909_5_gram236_run64_eq : (box18909_5_gram236_run32.bind (run row18909Orientation.signs 32 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480)) = box18909_5_gram236_run64 := by decide +kernel

private def box18909_5_gram236_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram236_run64.bind (run row18909Orientation.signs 32 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194))).map Grid.toRows)
private def box18909_5_gram236_run96 : Option (Grid 12) := box18909_5_gram236_run96Rows.map Grid.ofRows
private theorem box18909_5_gram236_run96_eq : (box18909_5_gram236_run64.bind (run row18909Orientation.signs 32 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194)) = box18909_5_gram236_run96 := by decide +kernel

private def box18909_5_gram236_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram236_run96.bind (run row18909Orientation.signs 26 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271))).map Grid.toRows)
private def box18909_5_gram236_run128 : Option (Grid 12) := box18909_5_gram236_run128Rows.map Grid.ofRows
private theorem box18909_5_gram236_run128_eq : (box18909_5_gram236_run96.bind (run row18909Orientation.signs 26 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271)) = box18909_5_gram236_run128 := by decide +kernel

private theorem box18909_5_gram236_run : box18909_5_gram234_right.bind (run row18909Orientation.signs 154 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480a840a31072a5a195a9736152a0526052653275a1a691a491a971a271a07150716390a31072a5a195729392536152a0526052653275a1a971a271a0715071639021303210b49872a5a195a293729392532153a352605275a1a97150717290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210) = box18909_5_gram236_run128 :=
  run_from_eq row18909Orientation.signs 32 122 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480a840a31072a5a195a9736152a0526052653275a1a691a491a971a271a07150716390a31072a5a195729392536152a0526052653275a1a971a271a0715071639021303210b49872a5a195a293729392532153a352605275a1a97150717290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210 box18909_5_gram236_run0_eq (run_from_eq row18909Orientation.signs 32 90 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480a840a31072a5a195a9736152a0526052653275a1a691a491a971a271a07150716390a31072a5a195729392536152a0526052653275a1a971a271a07150716390 box18909_5_gram236_run32_eq (run_from_eq row18909Orientation.signs 32 58 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480 box18909_5_gram236_run64_eq (run_from_eq row18909Orientation.signs 32 26 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194 box18909_5_gram236_run96_eq (box18909_5_gram236_run128_eq))))

def box18909_5_gram236 : Tree 12 := .close 154 0x40b8b496b073b062b7a160a1b7916471b271b761b9806194b184b4a37693b073b0626152653270a160a1a4916391a6716471b271b7617691b3a8a1956194647164a06390a480a8406194b184b4a3a97376926152a05260526532a691a491a271a071507164a06390a480a310b3a872a5a1956194a9736152a0526052653275a1a691a271a071507164a06390a480a840a31072a5a1956194a9736152a0526052653275a1a691a491a271a071507164a06390a480a840a31072a5a195a9736152a0526052653275a1a691a491a971a271a07150716390a31072a5a195729392536152a0526052653275a1a971a271a0715071639021303210b49872a5a195a293729392532153a352605275a1a97150717290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210
private theorem box18909_5_gram236_checked : box18909_5_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram234_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram236_run (by decide +kernel)

def box18909_5_gram234 : Tree 12 := .split 42 0x2153759174914031a321213043914351905153413210a195619491742153749154914391a971a47153416395a1959174749154914391a971a19591747491a971a397a097a19581947194917470937491a9719051 3 9 (-89116408366095) box18909_5_gram235 box18909_5_gram236
private theorem box18909_5_gram234_checked : box18909_5_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram228_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram234_run box18909_5_gram234_left_eq box18909_5_gram234_right_eq box18909_5_gram235_checked box18909_5_gram236_checked

def box18909_5_gram228 : Tree 12 := .split 0 0x0 1 9 (110426758263171) box18909_5_gram229 box18909_5_gram234
private theorem box18909_5_gram228_checked : box18909_5_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram227_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram228_run box18909_5_gram228_left_eq box18909_5_gram228_right_eq box18909_5_gram229_checked box18909_5_gram234_checked

private def box18909_5_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram227_right.bind (run row18909Orientation.signs 7 0xa195a95142966395a1959253a951))).map Grid.toRows)
private def box18909_5_gram237_run0 : Option (Grid 12) := box18909_5_gram237_run0Rows.map Grid.ofRows
private theorem box18909_5_gram237_run0_eq : (box18909_5_gram227_right.bind (run row18909Orientation.signs 7 0xa195a95142966395a1959253a951)) = box18909_5_gram237_run0 := by decide +kernel

private theorem box18909_5_gram237_run : box18909_5_gram227_right.bind (run row18909Orientation.signs 7 0xa195a95142966395a1959253a951) = box18909_5_gram237_run0 :=
  box18909_5_gram237_run0_eq

private def box18909_5_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram237_run0 0 0 1 9 (110426758263171) false).map Grid.toRows)
private def box18909_5_gram237_left : Option (Grid 12) := box18909_5_gram237_leftRows.map Grid.ofRows
private theorem box18909_5_gram237_left_eq : splitChild? row18909Orientation.signs box18909_5_gram237_run0 0 0 1 9 (110426758263171) false = box18909_5_gram237_left := by decide +kernel

private def box18909_5_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram237_run0 0 0 1 9 (110426758263171) true).map Grid.toRows)
private def box18909_5_gram237_right : Option (Grid 12) := box18909_5_gram237_rightRows.map Grid.ofRows
private theorem box18909_5_gram237_right_eq : splitChild? row18909Orientation.signs box18909_5_gram237_run0 0 0 1 9 (110426758263171) true = box18909_5_gram237_right := by decide +kernel

private def box18909_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram237_left.bind (run row18909Orientation.signs 10 0xa293a2535362925121303210a39721956592a951))).map Grid.toRows)
private def box18909_5_gram238_run0 : Option (Grid 12) := box18909_5_gram238_run0Rows.map Grid.ofRows
private theorem box18909_5_gram238_run0_eq : (box18909_5_gram237_left.bind (run row18909Orientation.signs 10 0xa293a2535362925121303210a39721956592a951)) = box18909_5_gram238_run0 := by decide +kernel

private theorem box18909_5_gram238_run : box18909_5_gram237_left.bind (run row18909Orientation.signs 10 0xa293a2535362925121303210a39721956592a951) = box18909_5_gram238_run0 :=
  box18909_5_gram238_run0_eq

def box18909_5_gram238 : Tree 12 := .close 10 0xa293a2535362925121303210a39721956592a951
private theorem box18909_5_gram238_checked : box18909_5_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram237_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram238_run (by decide +kernel)

private def box18909_5_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram237_right.bind (run row18909Orientation.signs 32 0x312032a521959174a29392539372953272a174917291725121303210a397a19521959174a2939253953275917491a971a95121303210a397a1952194917474914291a971a9514251a1957194917474915491a971))).map Grid.toRows)
private def box18909_5_gram239_run0 : Option (Grid 12) := box18909_5_gram239_run0Rows.map Grid.ofRows
private theorem box18909_5_gram239_run0_eq : (box18909_5_gram237_right.bind (run row18909Orientation.signs 32 0x312032a521959174a29392539372953272a174917291725121303210a397a19521959174a2939253953275917491a971a95121303210a397a1952194917474914291a971a9514251a1957194917474915491a971)) = box18909_5_gram239_run0 := by decide +kernel

private def box18909_5_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram239_run0.bind (run row18909Orientation.signs 10 0x312032a521959174a29392539372953272a17491))).map Grid.toRows)
private def box18909_5_gram239_run32 : Option (Grid 12) := box18909_5_gram239_run32Rows.map Grid.ofRows
private theorem box18909_5_gram239_run32_eq : (box18909_5_gram239_run0.bind (run row18909Orientation.signs 10 0x312032a521959174a29392539372953272a17491)) = box18909_5_gram239_run32 := by decide +kernel

private theorem box18909_5_gram239_run : box18909_5_gram237_right.bind (run row18909Orientation.signs 42 0x312032a521959174a29392539372953272a174917291725121303210a397a19521959174a2939253953275917491a971a95121303210a397a1952194917474914291a971a9514251a1957194917474915491a971) = box18909_5_gram239_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x312032a521959174a29392539372953272a174917291725121303210a397a19521959174a2939253953275917491a971a95121303210a397a1952194917474914291a971a9514251a1957194917474915491a971 box18909_5_gram239_run0_eq (box18909_5_gram239_run32_eq)

def box18909_5_gram239 : Tree 12 := .close 42 0x312032a521959174a29392539372953272a174917291725121303210a397a19521959174a2939253953275917491a971a95121303210a397a1952194917474914291a971a9514251a1957194917474915491a971
private theorem box18909_5_gram239_checked : box18909_5_gram239.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram237_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram239_run (by decide +kernel)

def box18909_5_gram237 : Tree 12 := .split 7 0xa195a95142966395a1959253a951 1 9 (110426758263171) box18909_5_gram238 box18909_5_gram239
private theorem box18909_5_gram237_checked : box18909_5_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram227_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram237_run box18909_5_gram237_left_eq box18909_5_gram237_right_eq box18909_5_gram238_checked box18909_5_gram239_checked

def box18909_5_gram227 : Tree 12 := .split 1 0x9532 5 9 (162872794483211) box18909_5_gram228 box18909_5_gram237
theorem box18909_5_gram227_checked : box18909_5_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram226_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram227_run box18909_5_gram227_left_eq box18909_5_gram227_right_eq box18909_5_gram228_checked box18909_5_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
