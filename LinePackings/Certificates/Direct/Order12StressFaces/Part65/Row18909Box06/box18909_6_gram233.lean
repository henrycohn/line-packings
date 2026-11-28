module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram232_left.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
private def box18909_6_gram233_run0 : Option (Grid 12) := box18909_6_gram233_run0Rows.map Grid.ofRows
private theorem box18909_6_gram233_run0_eq : (box18909_6_gram232_left.bind (run row18909Orientation.signs 1 0x9532)) = box18909_6_gram233_run0 := by decide +kernel

private theorem box18909_6_gram233_run : box18909_6_gram232_left.bind (run row18909Orientation.signs 1 0x9532) = box18909_6_gram233_run0 :=
  box18909_6_gram233_run0_eq

private def box18909_6_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram233_run0 0 0 5 9 (162656451967965) false).map Grid.toRows)
private def box18909_6_gram233_left : Option (Grid 12) := box18909_6_gram233_leftRows.map Grid.ofRows
private theorem box18909_6_gram233_left_eq : splitChild? row18909Orientation.signs box18909_6_gram233_run0 0 0 5 9 (162656451967965) false = box18909_6_gram233_left := by decide +kernel

private def box18909_6_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram233_run0 0 0 5 9 (162656451967965) true).map Grid.toRows)
private def box18909_6_gram233_right : Option (Grid 12) := box18909_6_gram233_rightRows.map Grid.ofRows
private theorem box18909_6_gram233_right_eq : splitChild? row18909Orientation.signs box18909_6_gram233_run0 0 0 5 9 (162656451967965) true = box18909_6_gram233_right := by decide +kernel

private theorem box18909_6_gram234_run : box18909_6_gram233_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram233_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram233_left

private def box18909_6_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram233_left 0 0 1 9 (110619794915045) false).map Grid.toRows)
private def box18909_6_gram234_left : Option (Grid 12) := box18909_6_gram234_leftRows.map Grid.ofRows
private theorem box18909_6_gram234_left_eq : splitChild? row18909Orientation.signs box18909_6_gram233_left 0 0 1 9 (110619794915045) false = box18909_6_gram234_left := by decide +kernel

private def box18909_6_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram233_left 0 0 1 9 (110619794915045) true).map Grid.toRows)
private def box18909_6_gram234_right : Option (Grid 12) := box18909_6_gram234_rightRows.map Grid.ofRows
private theorem box18909_6_gram234_right_eq : splitChild? row18909Orientation.signs box18909_6_gram233_left 0 0 1 9 (110619794915045) true = box18909_6_gram234_right := by decide +kernel

private def box18909_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram234_left.bind (run row18909Orientation.signs 13 0xa195a971a195a971a951a195a971a951a195a971a19575919051))).map Grid.toRows)
private def box18909_6_gram235_run0 : Option (Grid 12) := box18909_6_gram235_run0Rows.map Grid.ofRows
private theorem box18909_6_gram235_run0_eq : (box18909_6_gram234_left.bind (run row18909Orientation.signs 13 0xa195a971a195a971a951a195a971a951a195a971a19575919051)) = box18909_6_gram235_run0 := by decide +kernel

private theorem box18909_6_gram235_run : box18909_6_gram234_left.bind (run row18909Orientation.signs 13 0xa195a971a195a971a951a195a971a951a195a971a19575919051) = box18909_6_gram235_run0 :=
  box18909_6_gram235_run0_eq

private def box18909_6_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram235_run0 0 0 3 9 (-89930292986378) false).map Grid.toRows)
private def box18909_6_gram235_left : Option (Grid 12) := box18909_6_gram235_leftRows.map Grid.ofRows
private theorem box18909_6_gram235_left_eq : splitChild? row18909Orientation.signs box18909_6_gram235_run0 0 0 3 9 (-89930292986378) false = box18909_6_gram235_left := by decide +kernel

private def box18909_6_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram235_run0 0 0 3 9 (-89930292986378) true).map Grid.toRows)
private def box18909_6_gram235_right : Option (Grid 12) := box18909_6_gram235_rightRows.map Grid.ofRows
private theorem box18909_6_gram235_right_eq : splitChild? row18909Orientation.signs box18909_6_gram235_run0 0 0 3 9 (-89930292986378) true = box18909_6_gram235_right := by decide +kernel

private def box18909_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram235_left.bind (run row18909Orientation.signs 15 0x312032a5a293a9539253a352a971a231a3975397a195759375a1a971a951))).map Grid.toRows)
private def box18909_6_gram236_run0 : Option (Grid 12) := box18909_6_gram236_run0Rows.map Grid.ofRows
private theorem box18909_6_gram236_run0_eq : (box18909_6_gram235_left.bind (run row18909Orientation.signs 15 0x312032a5a293a9539253a352a971a231a3975397a195759375a1a971a951)) = box18909_6_gram236_run0 := by decide +kernel

private theorem box18909_6_gram236_run : box18909_6_gram235_left.bind (run row18909Orientation.signs 15 0x312032a5a293a9539253a352a971a231a3975397a195759375a1a971a951) = box18909_6_gram236_run0 :=
  box18909_6_gram236_run0_eq

def box18909_6_gram236 : Tree 12 := .close 15 0x312032a5a293a9539253a352a971a231a3975397a195759375a1a971a951
private theorem box18909_6_gram236_checked : box18909_6_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram235_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram236_run (by decide +kernel)

private def box18909_6_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram235_right.bind (run row18909Orientation.signs 6 0xa397a097a3956593709375a1))).map Grid.toRows)
private def box18909_6_gram237_run0 : Option (Grid 12) := box18909_6_gram237_run0Rows.map Grid.ofRows
private theorem box18909_6_gram237_run0_eq : (box18909_6_gram235_right.bind (run row18909Orientation.signs 6 0xa397a097a3956593709375a1)) = box18909_6_gram237_run0 := by decide +kernel

private theorem box18909_6_gram237_run : box18909_6_gram235_right.bind (run row18909Orientation.signs 6 0xa397a097a3956593709375a1) = box18909_6_gram237_run0 :=
  box18909_6_gram237_run0_eq

private def box18909_6_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram237_run0 0 0 5 9 (145987564691289) false).map Grid.toRows)
private def box18909_6_gram237_left : Option (Grid 12) := box18909_6_gram237_leftRows.map Grid.ofRows
private theorem box18909_6_gram237_left_eq : splitChild? row18909Orientation.signs box18909_6_gram237_run0 0 0 5 9 (145987564691289) false = box18909_6_gram237_left := by decide +kernel

private def box18909_6_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram237_run0 0 0 5 9 (145987564691289) true).map Grid.toRows)
private def box18909_6_gram237_right : Option (Grid 12) := box18909_6_gram237_rightRows.map Grid.ofRows
private theorem box18909_6_gram237_right_eq : splitChild? row18909Orientation.signs box18909_6_gram237_run0 0 0 5 9 (145987564691289) true = box18909_6_gram237_right := by decide +kernel

private def box18909_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram237_left.bind (run row18909Orientation.signs 32 0xa061a051a62161a0a250215350626052a6916051a031503121303210a3975397619475a1a9516451a1956194a97321536152653264a06390a310a0526052a691a491a971a271a95190514051a0315031a397539772a5a195619572939253615275a1a971a951a2517251a4956395a195a9757593a09354919051))).map Grid.toRows)
private def box18909_6_gram238_run0 : Option (Grid 12) := box18909_6_gram238_run0Rows.map Grid.ofRows
private theorem box18909_6_gram238_run0_eq : (box18909_6_gram237_left.bind (run row18909Orientation.signs 32 0xa061a051a62161a0a250215350626052a6916051a031503121303210a3975397619475a1a9516451a1956194a97321536152653264a06390a310a0526052a691a491a971a271a95190514051a0315031a397539772a5a195619572939253615275a1a971a951a2517251a4956395a195a9757593a09354919051)) = box18909_6_gram238_run0 := by decide +kernel

private def box18909_6_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram238_run0.bind (run row18909Orientation.signs 29 0xa061a051a62161a0a250215350626052a6916051a031503121303210a3975397619475a1a9516451a1956194a97321536152653264a06390a310))).map Grid.toRows)
private def box18909_6_gram238_run32 : Option (Grid 12) := box18909_6_gram238_run32Rows.map Grid.ofRows
private theorem box18909_6_gram238_run32_eq : (box18909_6_gram238_run0.bind (run row18909Orientation.signs 29 0xa061a051a62161a0a250215350626052a6916051a031503121303210a3975397619475a1a9516451a1956194a97321536152653264a06390a310)) = box18909_6_gram238_run32 := by decide +kernel

private theorem box18909_6_gram238_run : box18909_6_gram237_left.bind (run row18909Orientation.signs 61 0xa061a051a62161a0a250215350626052a6916051a031503121303210a3975397619475a1a9516451a1956194a97321536152653264a06390a310a0526052a691a491a971a271a95190514051a0315031a397539772a5a195619572939253615275a1a971a951a2517251a4956395a195a9757593a09354919051) = box18909_6_gram238_run32 :=
  run_from_eq row18909Orientation.signs 32 29 0xa061a051a62161a0a250215350626052a6916051a031503121303210a3975397619475a1a9516451a1956194a97321536152653264a06390a310a0526052a691a491a971a271a95190514051a0315031a397539772a5a195619572939253615275a1a971a951a2517251a4956395a195a9757593a09354919051 box18909_6_gram238_run0_eq (box18909_6_gram238_run32_eq)

def box18909_6_gram238 : Tree 12 := .close 61 0xa061a051a62161a0a250215350626052a6916051a031503121303210a3975397619475a1a9516451a1956194a97321536152653264a06390a310a0526052a691a491a971a271a95190514051a0315031a397539772a5a195619572939253615275a1a971a951a2517251a4956395a195a9757593a09354919051
private theorem box18909_6_gram238_checked : box18909_6_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram237_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram238_run (by decide +kernel)

private def box18909_6_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram237_right.bind (run row18909Orientation.signs 11 0x312032a5a2313210a3975397a19521957593a9519251))).map Grid.toRows)
private def box18909_6_gram239_run0 : Option (Grid 12) := box18909_6_gram239_run0Rows.map Grid.ofRows
private theorem box18909_6_gram239_run0_eq : (box18909_6_gram237_right.bind (run row18909Orientation.signs 11 0x312032a5a2313210a3975397a19521957593a9519251)) = box18909_6_gram239_run0 := by decide +kernel

private theorem box18909_6_gram239_run : box18909_6_gram237_right.bind (run row18909Orientation.signs 11 0x312032a5a2313210a3975397a19521957593a9519251) = box18909_6_gram239_run0 :=
  box18909_6_gram239_run0_eq

def box18909_6_gram239 : Tree 12 := .close 11 0x312032a5a2313210a3975397a19521957593a9519251
private theorem box18909_6_gram239_checked : box18909_6_gram239.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram237_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram239_run (by decide +kernel)

def box18909_6_gram237 : Tree 12 := .split 6 0xa397a097a3956593709375a1 5 9 (145987564691289) box18909_6_gram238 box18909_6_gram239
private theorem box18909_6_gram237_checked : box18909_6_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram235_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram237_run box18909_6_gram237_left_eq box18909_6_gram237_right_eq box18909_6_gram238_checked box18909_6_gram239_checked

def box18909_6_gram235 : Tree 12 := .split 13 0xa195a971a195a971a951a195a971a951a195a971a19575919051 3 9 (-89930292986378) box18909_6_gram236 box18909_6_gram237
private theorem box18909_6_gram235_checked : box18909_6_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram234_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram235_run box18909_6_gram235_left_eq box18909_6_gram235_right_eq box18909_6_gram236_checked box18909_6_gram237_checked

private def box18909_6_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram234_right.bind (run row18909Orientation.signs 32 0x6395a1956194917421536592605275917491a971905153415031403121303210a195917492532153749154914391a971a47143515341a1959174749154914391a971a19591747491a397a09781947194917470937491a9719051))).map Grid.toRows)
private def box18909_6_gram240_run0 : Option (Grid 12) := box18909_6_gram240_run0Rows.map Grid.ofRows
private theorem box18909_6_gram240_run0_eq : (box18909_6_gram234_right.bind (run row18909Orientation.signs 32 0x6395a1956194917421536592605275917491a971905153415031403121303210a195917492532153749154914391a971a47143515341a1959174749154914391a971a19591747491a397a09781947194917470937491a9719051)) = box18909_6_gram240_run0 := by decide +kernel

private def box18909_6_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram240_run0.bind (run row18909Orientation.signs 13 0x6395a1956194917421536592605275917491a971905153415031))).map Grid.toRows)
private def box18909_6_gram240_run32 : Option (Grid 12) := box18909_6_gram240_run32Rows.map Grid.ofRows
private theorem box18909_6_gram240_run32_eq : (box18909_6_gram240_run0.bind (run row18909Orientation.signs 13 0x6395a1956194917421536592605275917491a971905153415031)) = box18909_6_gram240_run32 := by decide +kernel

private theorem box18909_6_gram240_run : box18909_6_gram234_right.bind (run row18909Orientation.signs 45 0x6395a1956194917421536592605275917491a971905153415031403121303210a195917492532153749154914391a971a47143515341a1959174749154914391a971a19591747491a397a09781947194917470937491a9719051) = box18909_6_gram240_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x6395a1956194917421536592605275917491a971905153415031403121303210a195917492532153749154914391a971a47143515341a1959174749154914391a971a19591747491a397a09781947194917470937491a9719051 box18909_6_gram240_run0_eq (box18909_6_gram240_run32_eq)

private def box18909_6_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram240_run32 0 0 3 9 (-89930292986378) false).map Grid.toRows)
private def box18909_6_gram240_left : Option (Grid 12) := box18909_6_gram240_leftRows.map Grid.ofRows
private theorem box18909_6_gram240_left_eq : splitChild? row18909Orientation.signs box18909_6_gram240_run32 0 0 3 9 (-89930292986378) false = box18909_6_gram240_left := by decide +kernel

private def box18909_6_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram240_run32 0 0 3 9 (-89930292986378) true).map Grid.toRows)
private def box18909_6_gram240_right : Option (Grid 12) := box18909_6_gram240_rightRows.map Grid.ofRows
private theorem box18909_6_gram240_right_eq : splitChild? row18909Orientation.signs box18909_6_gram240_run32 0 0 3 9 (-89930292986378) true = box18909_6_gram240_right := by decide +kernel

private def box18909_6_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram240_left.bind (run row18909Orientation.signs 10 0x3210329772a521957593a2932193925375a19531))).map Grid.toRows)
private def box18909_6_gram241_run0 : Option (Grid 12) := box18909_6_gram241_run0Rows.map Grid.ofRows
private theorem box18909_6_gram241_run0_eq : (box18909_6_gram240_left.bind (run row18909Orientation.signs 10 0x3210329772a521957593a2932193925375a19531)) = box18909_6_gram241_run0 := by decide +kernel

private theorem box18909_6_gram241_run : box18909_6_gram240_left.bind (run row18909Orientation.signs 10 0x3210329772a521957593a2932193925375a19531) = box18909_6_gram241_run0 :=
  box18909_6_gram241_run0_eq

def box18909_6_gram241 : Tree 12 := .close 10 0x3210329772a521957593a2932193925375a19531
private theorem box18909_6_gram241_checked : box18909_6_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram240_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram241_run (by decide +kernel)

private def box18909_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram240_right.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152a0526052653275a1a691a491a971a271a071507164a06390a31072a5a195729392536152a0526052653275a1a691a491a971a271a0715071639021303210b49872a5a195a293729392532153a35261526052653275a1a971507163907290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210))).map Grid.toRows)
private def box18909_6_gram242_run0 : Option (Grid 12) := box18909_6_gram242_run0Rows.map Grid.ofRows
private theorem box18909_6_gram242_run0_eq : (box18909_6_gram240_right.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152a0526052653275a1a691a491a971a271a071507164a06390a31072a5a195729392536152a0526052653275a1a691a491a971a271a0715071639021303210b49872a5a195a293729392532153a35261526052653275a1a971507163907290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210)) = box18909_6_gram242_run0 := by decide +kernel

private def box18909_6_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram242_run0.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152a0526052653275a1a691a491a971a271a071507164a06390a31072a5a195729392536152a0526052653275a1a691a491a971a271a0715071639021303210b498))).map Grid.toRows)
private def box18909_6_gram242_run32 : Option (Grid 12) := box18909_6_gram242_run32Rows.map Grid.ofRows
private theorem box18909_6_gram242_run32_eq : (box18909_6_gram242_run0.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152a0526052653275a1a691a491a971a271a071507164a06390a31072a5a195729392536152a0526052653275a1a691a491a971a271a0715071639021303210b498)) = box18909_6_gram242_run32 := by decide +kernel

private def box18909_6_gram242_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram242_run32.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152))).map Grid.toRows)
private def box18909_6_gram242_run64 : Option (Grid 12) := box18909_6_gram242_run64Rows.map Grid.ofRows
private theorem box18909_6_gram242_run64_eq : (box18909_6_gram242_run32.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152)) = box18909_6_gram242_run64 := by decide +kernel

private def box18909_6_gram242_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram242_run64.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a5))).map Grid.toRows)
private def box18909_6_gram242_run96 : Option (Grid 12) := box18909_6_gram242_run96Rows.map Grid.ofRows
private theorem box18909_6_gram242_run96_eq : (box18909_6_gram242_run64.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a5)) = box18909_6_gram242_run96 := by decide +kernel

private def box18909_6_gram242_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram242_run96.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a973))).map Grid.toRows)
private def box18909_6_gram242_run128 : Option (Grid 12) := box18909_6_gram242_run128Rows.map Grid.ofRows
private theorem box18909_6_gram242_run128_eq : (box18909_6_gram242_run96.bind (run row18909Orientation.signs 32 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a973)) = box18909_6_gram242_run128 := by decide +kernel

private def box18909_6_gram242_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram242_run128.bind (run row18909Orientation.signs 12 0x40b8b496b062605260a1a6716471b2715071b761b980a195))).map Grid.toRows)
private def box18909_6_gram242_run160 : Option (Grid 12) := box18909_6_gram242_run160Rows.map Grid.ofRows
private theorem box18909_6_gram242_run160_eq : (box18909_6_gram242_run128.bind (run row18909Orientation.signs 12 0x40b8b496b062605260a1a6716471b2715071b761b980a195)) = box18909_6_gram242_run160 := by decide +kernel

private theorem box18909_6_gram242_run : box18909_6_gram240_right.bind (run row18909Orientation.signs 172 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152a0526052653275a1a691a491a971a271a071507164a06390a31072a5a195729392536152a0526052653275a1a691a491a971a271a0715071639021303210b49872a5a195a293729392532153a35261526052653275a1a971507163907290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210) = box18909_6_gram242_run160 :=
  run_from_eq row18909Orientation.signs 32 140 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152a0526052653275a1a691a491a971a271a071507164a06390a31072a5a195729392536152a0526052653275a1a691a491a971a271a0715071639021303210b49872a5a195a293729392532153a35261526052653275a1a971507163907290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210 box18909_6_gram242_run0_eq (run_from_eq row18909Orientation.signs 32 108 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152a0526052653275a1a691a491a971a271a071507164a06390a31072a5a195729392536152a0526052653275a1a691a491a971a271a0715071639021303210b498 box18909_6_gram242_run32_eq (run_from_eq row18909Orientation.signs 32 76 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152 box18909_6_gram242_run64_eq (run_from_eq row18909Orientation.signs 32 44 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a5 box18909_6_gram242_run96_eq (run_from_eq row18909Orientation.signs 32 12 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a973 box18909_6_gram242_run128_eq (box18909_6_gram242_run160_eq)))))

def box18909_6_gram242 : Tree 12 := .close 172 0x40b8b496b062605260a1a6716471b2715071b761b980a1956194b184b4a37693a973b0626152a0526052653275a160a17691a4916391a6716471b271a271a0715071b7616390a310b3a872a5a1956194b184b4a37693a97361526052653275a160a17691a4916391a671647150716390a840a310b3a8a195619460947693a9736152a0526052653275a1769163916471a271a840a31072a56194a4916471a0716071507164a06390a1956194a97376926152a0526052653275a170a1a6917691a491a271a071507164a06390a31072a5a1956194a9736152a0526052653275a1a691a491a971a271a071507164a06390a31072a5a195729392536152a0526052653275a1a691a491a971a271a0715071639021303210b49872a5a195a293729392532153a35261526052653275a1a971507163907290984021303210a1957593a293b1938193a09370939253215375a1a971903121303210
private theorem box18909_6_gram242_checked : box18909_6_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram240_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram242_run (by decide +kernel)

def box18909_6_gram240 : Tree 12 := .split 45 0x6395a1956194917421536592605275917491a971905153415031403121303210a195917492532153749154914391a971a47143515341a1959174749154914391a971a19591747491a397a09781947194917470937491a9719051 3 9 (-89930292986378) box18909_6_gram241 box18909_6_gram242
private theorem box18909_6_gram240_checked : box18909_6_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram234_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram240_run box18909_6_gram240_left_eq box18909_6_gram240_right_eq box18909_6_gram241_checked box18909_6_gram242_checked

def box18909_6_gram234 : Tree 12 := .split 0 0x0 1 9 (110619794915045) box18909_6_gram235 box18909_6_gram240
private theorem box18909_6_gram234_checked : box18909_6_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram233_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram234_run box18909_6_gram234_left_eq box18909_6_gram234_right_eq box18909_6_gram235_checked box18909_6_gram240_checked

private def box18909_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram233_right.bind (run row18909Orientation.signs 7 0xa195a951a195a9516395a1959253))).map Grid.toRows)
private def box18909_6_gram243_run0 : Option (Grid 12) := box18909_6_gram243_run0Rows.map Grid.ofRows
private theorem box18909_6_gram243_run0_eq : (box18909_6_gram233_right.bind (run row18909Orientation.signs 7 0xa195a951a195a9516395a1959253)) = box18909_6_gram243_run0 := by decide +kernel

private theorem box18909_6_gram243_run : box18909_6_gram233_right.bind (run row18909Orientation.signs 7 0xa195a951a195a9516395a1959253) = box18909_6_gram243_run0 :=
  box18909_6_gram243_run0_eq

private def box18909_6_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram243_run0 0 0 1 9 (110619794915045) false).map Grid.toRows)
private def box18909_6_gram243_left : Option (Grid 12) := box18909_6_gram243_leftRows.map Grid.ofRows
private theorem box18909_6_gram243_left_eq : splitChild? row18909Orientation.signs box18909_6_gram243_run0 0 0 1 9 (110619794915045) false = box18909_6_gram243_left := by decide +kernel

private def box18909_6_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram243_run0 0 0 1 9 (110619794915045) true).map Grid.toRows)
private def box18909_6_gram243_right : Option (Grid 12) := box18909_6_gram243_rightRows.map Grid.ofRows
private theorem box18909_6_gram243_right_eq : splitChild? row18909Orientation.signs box18909_6_gram243_run0 0 0 1 9 (110619794915045) true = box18909_6_gram243_right := by decide +kernel

private def box18909_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram243_left.bind (run row18909Orientation.signs 14 0xa2535362a3526532a291a9719251213063203210a397a1952195a951))).map Grid.toRows)
private def box18909_6_gram244_run0 : Option (Grid 12) := box18909_6_gram244_run0Rows.map Grid.ofRows
private theorem box18909_6_gram244_run0_eq : (box18909_6_gram243_left.bind (run row18909Orientation.signs 14 0xa2535362a3526532a291a9719251213063203210a397a1952195a951)) = box18909_6_gram244_run0 := by decide +kernel

private theorem box18909_6_gram244_run : box18909_6_gram243_left.bind (run row18909Orientation.signs 14 0xa2535362a3526532a291a9719251213063203210a397a1952195a951) = box18909_6_gram244_run0 :=
  box18909_6_gram244_run0_eq

def box18909_6_gram244 : Tree 12 := .close 14 0xa2535362a3526532a291a9719251213063203210a397a1952195a951
private theorem box18909_6_gram244_checked : box18909_6_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram243_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram244_run (by decide +kernel)

private def box18909_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram243_right.bind (run row18909Orientation.signs 32 0x52a3a2535362a352a2713210a397a19521959174729392536592953274917291a951725121303210a19521959174953275917491a97121303210a1952195719491747491))).map Grid.toRows)
private def box18909_6_gram245_run0 : Option (Grid 12) := box18909_6_gram245_run0Rows.map Grid.ofRows
private theorem box18909_6_gram245_run0_eq : (box18909_6_gram243_right.bind (run row18909Orientation.signs 32 0x52a3a2535362a352a2713210a397a19521959174729392536592953274917291a951725121303210a19521959174953275917491a97121303210a1952195719491747491)) = box18909_6_gram245_run0 := by decide +kernel

private def box18909_6_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram245_run0.bind (run row18909Orientation.signs 2 0x52a3a253))).map Grid.toRows)
private def box18909_6_gram245_run32 : Option (Grid 12) := box18909_6_gram245_run32Rows.map Grid.ofRows
private theorem box18909_6_gram245_run32_eq : (box18909_6_gram245_run0.bind (run row18909Orientation.signs 2 0x52a3a253)) = box18909_6_gram245_run32 := by decide +kernel

private theorem box18909_6_gram245_run : box18909_6_gram243_right.bind (run row18909Orientation.signs 34 0x52a3a2535362a352a2713210a397a19521959174729392536592953274917291a951725121303210a19521959174953275917491a97121303210a1952195719491747491) = box18909_6_gram245_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x52a3a2535362a352a2713210a397a19521959174729392536592953274917291a951725121303210a19521959174953275917491a97121303210a1952195719491747491 box18909_6_gram245_run0_eq (box18909_6_gram245_run32_eq)

def box18909_6_gram245 : Tree 12 := .close 34 0x52a3a2535362a352a2713210a397a19521959174729392536592953274917291a951725121303210a19521959174953275917491a97121303210a1952195719491747491
private theorem box18909_6_gram245_checked : box18909_6_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram243_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram245_run (by decide +kernel)

def box18909_6_gram243 : Tree 12 := .split 7 0xa195a951a195a9516395a1959253 1 9 (110619794915045) box18909_6_gram244 box18909_6_gram245
private theorem box18909_6_gram243_checked : box18909_6_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram233_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram243_run box18909_6_gram243_left_eq box18909_6_gram243_right_eq box18909_6_gram244_checked box18909_6_gram245_checked

def box18909_6_gram233 : Tree 12 := .split 1 0x9532 5 9 (162656451967965) box18909_6_gram234 box18909_6_gram243
theorem box18909_6_gram233_checked : box18909_6_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram232_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram233_run box18909_6_gram233_left_eq box18909_6_gram233_right_eq box18909_6_gram234_checked box18909_6_gram243_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
