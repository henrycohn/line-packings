module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram130_left.bind (run row18909Orientation.signs 2 0x63979083))).map Grid.toRows)
private def box18909_9_gram131_run0 : Option (Grid 12) := box18909_9_gram131_run0Rows.map Grid.ofRows
private theorem box18909_9_gram131_run0_eq : (box18909_9_gram130_left.bind (run row18909Orientation.signs 2 0x63979083)) = box18909_9_gram131_run0 := by decide +kernel

private theorem box18909_9_gram131_run : box18909_9_gram130_left.bind (run row18909Orientation.signs 2 0x63979083) = box18909_9_gram131_run0 :=
  box18909_9_gram131_run0_eq

private def box18909_9_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram131_run0 0 0 5 9 (127763644426160) false).map Grid.toRows)
private def box18909_9_gram131_left : Option (Grid 12) := box18909_9_gram131_leftRows.map Grid.ofRows
private theorem box18909_9_gram131_left_eq : splitChild? row18909Orientation.signs box18909_9_gram131_run0 0 0 5 9 (127763644426160) false = box18909_9_gram131_left := by decide +kernel

private def box18909_9_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram131_run0 0 0 5 9 (127763644426160) true).map Grid.toRows)
private def box18909_9_gram131_right : Option (Grid 12) := box18909_9_gram131_rightRows.map Grid.ofRows
private theorem box18909_9_gram131_right_eq : splitChild? row18909Orientation.signs box18909_9_gram131_run0 0 0 5 9 (127763644426160) true = box18909_9_gram131_right := by decide +kernel

private theorem box18909_9_gram132_run : box18909_9_gram131_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram131_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram131_left

private def box18909_9_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram131_left 0 0 1 9 (79409511784141) false).map Grid.toRows)
private def box18909_9_gram132_left : Option (Grid 12) := box18909_9_gram132_leftRows.map Grid.ofRows
private theorem box18909_9_gram132_left_eq : splitChild? row18909Orientation.signs box18909_9_gram131_left 0 0 1 9 (79409511784141) false = box18909_9_gram132_left := by decide +kernel

private def box18909_9_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram131_left 0 0 1 9 (79409511784141) true).map Grid.toRows)
private def box18909_9_gram132_right : Option (Grid 12) := box18909_9_gram132_rightRows.map Grid.ofRows
private theorem box18909_9_gram132_right_eq : splitChild? row18909Orientation.signs box18909_9_gram131_left 0 0 1 9 (79409511784141) true = box18909_9_gram132_right := by decide +kernel

private theorem box18909_9_gram133_run : box18909_9_gram132_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram132_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram132_left

private def box18909_9_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram132_left 0 0 3 9 (-161441033371360) false).map Grid.toRows)
private def box18909_9_gram133_left : Option (Grid 12) := box18909_9_gram133_leftRows.map Grid.ofRows
private theorem box18909_9_gram133_left_eq : splitChild? row18909Orientation.signs box18909_9_gram132_left 0 0 3 9 (-161441033371360) false = box18909_9_gram133_left := by decide +kernel

private def box18909_9_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram132_left 0 0 3 9 (-161441033371360) true).map Grid.toRows)
private def box18909_9_gram133_right : Option (Grid 12) := box18909_9_gram133_rightRows.map Grid.ofRows
private theorem box18909_9_gram133_right_eq : splitChild? row18909Orientation.signs box18909_9_gram132_left 0 0 3 9 (-161441033371360) true = box18909_9_gram133_right := by decide +kernel

private def box18909_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram133_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_9_gram134_run0 : Option (Grid 12) := box18909_9_gram134_run0Rows.map Grid.ofRows
private theorem box18909_9_gram134_run0_eq : (box18909_9_gram133_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_9_gram134_run0 := by decide +kernel

private theorem box18909_9_gram134_run : box18909_9_gram133_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_9_gram134_run0 :=
  box18909_9_gram134_run0_eq

def box18909_9_gram134 : Tree 12 := .close 1 0x9043
private theorem box18909_9_gram134_checked : box18909_9_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram133_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram134_run (by decide +kernel)

private theorem box18909_9_gram135_run : box18909_9_gram133_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram133_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram133_right

private def box18909_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram133_right 0 0 5 9 (95409565475327) false).map Grid.toRows)
private def box18909_9_gram135_left : Option (Grid 12) := box18909_9_gram135_leftRows.map Grid.ofRows
private theorem box18909_9_gram135_left_eq : splitChild? row18909Orientation.signs box18909_9_gram133_right 0 0 5 9 (95409565475327) false = box18909_9_gram135_left := by decide +kernel

private def box18909_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram133_right 0 0 5 9 (95409565475327) true).map Grid.toRows)
private def box18909_9_gram135_right : Option (Grid 12) := box18909_9_gram135_rightRows.map Grid.ofRows
private theorem box18909_9_gram135_right_eq : splitChild? row18909Orientation.signs box18909_9_gram133_right 0 0 5 9 (95409565475327) true = box18909_9_gram135_right := by decide +kernel

private theorem box18909_9_gram136_run : box18909_9_gram135_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram135_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram135_left

private def box18909_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram135_left 0 0 1 9 (51363459323027) false).map Grid.toRows)
private def box18909_9_gram136_left : Option (Grid 12) := box18909_9_gram136_leftRows.map Grid.ofRows
private theorem box18909_9_gram136_left_eq : splitChild? row18909Orientation.signs box18909_9_gram135_left 0 0 1 9 (51363459323027) false = box18909_9_gram136_left := by decide +kernel

private def box18909_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram135_left 0 0 1 9 (51363459323027) true).map Grid.toRows)
private def box18909_9_gram136_right : Option (Grid 12) := box18909_9_gram136_rightRows.map Grid.ofRows
private theorem box18909_9_gram136_right_eq : splitChild? row18909Orientation.signs box18909_9_gram135_left 0 0 1 9 (51363459323027) true = box18909_9_gram136_right := by decide +kernel

private def box18909_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram136_left.bind (run row18909Orientation.signs 32 0x5397a19521536152653276a175a1a9716390a1956152605265326591a971639061203210a195215360526591905150316120539775a17291a97192a572a5a19575a1a291a971a195a9718541a1956194725381437591549143919251))).map Grid.toRows)
private def box18909_9_gram137_run0 : Option (Grid 12) := box18909_9_gram137_run0Rows.map Grid.ofRows
private theorem box18909_9_gram137_run0_eq : (box18909_9_gram136_left.bind (run row18909Orientation.signs 32 0x5397a19521536152653276a175a1a9716390a1956152605265326591a971639061203210a195215360526591905150316120539775a17291a97192a572a5a19575a1a291a971a195a9718541a1956194725381437591549143919251)) = box18909_9_gram137_run0 := by decide +kernel

private def box18909_9_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram137_run0.bind (run row18909Orientation.signs 14 0x5397a19521536152653276a175a1a9716390a1956152605265326591))).map Grid.toRows)
private def box18909_9_gram137_run32 : Option (Grid 12) := box18909_9_gram137_run32Rows.map Grid.ofRows
private theorem box18909_9_gram137_run32_eq : (box18909_9_gram137_run0.bind (run row18909Orientation.signs 14 0x5397a19521536152653276a175a1a9716390a1956152605265326591)) = box18909_9_gram137_run32 := by decide +kernel

private theorem box18909_9_gram137_run : box18909_9_gram136_left.bind (run row18909Orientation.signs 46 0x5397a19521536152653276a175a1a9716390a1956152605265326591a971639061203210a195215360526591905150316120539775a17291a97192a572a5a19575a1a291a971a195a9718541a1956194725381437591549143919251) = box18909_9_gram137_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x5397a19521536152653276a175a1a9716390a1956152605265326591a971639061203210a195215360526591905150316120539775a17291a97192a572a5a19575a1a291a971a195a9718541a1956194725381437591549143919251 box18909_9_gram137_run0_eq (box18909_9_gram137_run32_eq)

private def box18909_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram137_run32 0 0 3 9 (-138420428953119) false).map Grid.toRows)
private def box18909_9_gram137_left : Option (Grid 12) := box18909_9_gram137_leftRows.map Grid.ofRows
private theorem box18909_9_gram137_left_eq : splitChild? row18909Orientation.signs box18909_9_gram137_run32 0 0 3 9 (-138420428953119) false = box18909_9_gram137_left := by decide +kernel

private def box18909_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram137_run32 0 0 3 9 (-138420428953119) true).map Grid.toRows)
private def box18909_9_gram137_right : Option (Grid 12) := box18909_9_gram137_rightRows.map Grid.ofRows
private theorem box18909_9_gram137_right_eq : splitChild? row18909Orientation.signs box18909_9_gram137_run32 0 0 3 9 (-138420428953119) true = box18909_9_gram137_right := by decide +kernel

private def box18909_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram137_left.bind (run row18909Orientation.signs 32 0xb096b084b05260526532b9a1b291b96190514051543180315031438061703240b498b19853974296b986869586948194b18485937593985364539253425363726532769160714051853154318031438061703210b4986397539792a572a575938193709390834083215380436372605272a176914391a291a97198319031503121303210))).map Grid.toRows)
private def box18909_9_gram138_run0 : Option (Grid 12) := box18909_9_gram138_run0Rows.map Grid.ofRows
private theorem box18909_9_gram138_run0_eq : (box18909_9_gram137_left.bind (run row18909Orientation.signs 32 0xb096b084b05260526532b9a1b291b96190514051543180315031438061703240b498b19853974296b986869586948194b18485937593985364539253425363726532769160714051853154318031438061703210b4986397539792a572a575938193709390834083215380436372605272a176914391a291a97198319031503121303210)) = box18909_9_gram138_run0 := by decide +kernel

private def box18909_9_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram138_run0.bind (run row18909Orientation.signs 32 0xb096b084b05260526532b9a1b291b96190514051543180315031438061703240b498b19853974296b986869586948194b184859375939853645392534253637265327691))).map Grid.toRows)
private def box18909_9_gram138_run32 : Option (Grid 12) := box18909_9_gram138_run32Rows.map Grid.ofRows
private theorem box18909_9_gram138_run32_eq : (box18909_9_gram138_run0.bind (run row18909Orientation.signs 32 0xb096b084b05260526532b9a1b291b96190514051543180315031438061703240b498b19853974296b986869586948194b184859375939853645392534253637265327691)) = box18909_9_gram138_run32 := by decide +kernel

private def box18909_9_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram138_run32.bind (run row18909Orientation.signs 2 0xb096b084))).map Grid.toRows)
private def box18909_9_gram138_run64 : Option (Grid 12) := box18909_9_gram138_run64Rows.map Grid.ofRows
private theorem box18909_9_gram138_run64_eq : (box18909_9_gram138_run32.bind (run row18909Orientation.signs 2 0xb096b084)) = box18909_9_gram138_run64 := by decide +kernel

private theorem box18909_9_gram138_run : box18909_9_gram137_left.bind (run row18909Orientation.signs 66 0xb096b084b05260526532b9a1b291b96190514051543180315031438061703240b498b19853974296b986869586948194b18485937593985364539253425363726532769160714051853154318031438061703210b4986397539792a572a575938193709390834083215380436372605272a176914391a291a97198319031503121303210) = box18909_9_gram138_run64 :=
  run_from_eq row18909Orientation.signs 32 34 0xb096b084b05260526532b9a1b291b96190514051543180315031438061703240b498b19853974296b986869586948194b18485937593985364539253425363726532769160714051853154318031438061703210b4986397539792a572a575938193709390834083215380436372605272a176914391a291a97198319031503121303210 box18909_9_gram138_run0_eq (run_from_eq row18909Orientation.signs 32 2 0xb096b084b05260526532b9a1b291b96190514051543180315031438061703240b498b19853974296b986869586948194b184859375939853645392534253637265327691 box18909_9_gram138_run32_eq (box18909_9_gram138_run64_eq))

def box18909_9_gram138 : Tree 12 := .close 66 0xb096b084b05260526532b9a1b291b96190514051543180315031438061703240b498b19853974296b986869586948194b18485937593985364539253425363726532769160714051853154318031438061703210b4986397539792a572a575938193709390834083215380436372605272a176914391a291a97198319031503121303210
private theorem box18909_9_gram138_checked : box18909_9_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram138_run (by decide +kernel)

private def box18909_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram137_right.bind (run row18909Orientation.signs 7 0x639565329853637272a17691a291))).map Grid.toRows)
private def box18909_9_gram139_run0 : Option (Grid 12) := box18909_9_gram139_run0Rows.map Grid.ofRows
private theorem box18909_9_gram139_run0_eq : (box18909_9_gram137_right.bind (run row18909Orientation.signs 7 0x639565329853637272a17691a291)) = box18909_9_gram139_run0 := by decide +kernel

private theorem box18909_9_gram139_run : box18909_9_gram137_right.bind (run row18909Orientation.signs 7 0x639565329853637272a17691a291) = box18909_9_gram139_run0 :=
  box18909_9_gram139_run0_eq

private def box18909_9_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram139_run0 0 0 5 9 (79232525999911) false).map Grid.toRows)
private def box18909_9_gram139_left : Option (Grid 12) := box18909_9_gram139_leftRows.map Grid.ofRows
private theorem box18909_9_gram139_left_eq : splitChild? row18909Orientation.signs box18909_9_gram139_run0 0 0 5 9 (79232525999911) false = box18909_9_gram139_left := by decide +kernel

private def box18909_9_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram139_run0 0 0 5 9 (79232525999911) true).map Grid.toRows)
private def box18909_9_gram139_right : Option (Grid 12) := box18909_9_gram139_rightRows.map Grid.ofRows
private theorem box18909_9_gram139_right_eq : splitChild? row18909Orientation.signs box18909_9_gram139_run0 0 0 5 9 (79232525999911) true = box18909_9_gram139_right := by decide +kernel

private def box18909_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram139_left.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895a695869598656532a97185418531321086baa6b85397a8b65496a69586956395a195985321538143653275a1a6918591a971a95143518541a83121303210a397539754966495a3956395a19561957593985364532153653275a1a8918591a971a9512130321053976395a1959853215365328591549121303210))).map Grid.toRows)
private def box18909_9_gram140_run0 : Option (Grid 12) := box18909_9_gram140_run0Rows.map Grid.ofRows
private theorem box18909_9_gram140_run0_eq : (box18909_9_gram139_left.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895a695869598656532a97185418531321086baa6b85397a8b65496a69586956395a195985321538143653275a1a6918591a971a95143518541a83121303210a397539754966495a3956395a19561957593985364532153653275a1a8918591a971a9512130321053976395a1959853215365328591549121303210)) = box18909_9_gram140_run0 := by decide +kernel

private def box18909_9_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram140_run0.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895a695869598656532a97185418531321086baa6b85397a8b65496a69586956395a195985321538143653275a1a6918591a971a95143518541a831))).map Grid.toRows)
private def box18909_9_gram140_run32 : Option (Grid 12) := box18909_9_gram140_run32Rows.map Grid.ofRows
private theorem box18909_9_gram140_run32_eq : (box18909_9_gram140_run0.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895a695869598656532a97185418531321086baa6b85397a8b65496a69586956395a195985321538143653275a1a6918591a971a95143518541a831)) = box18909_9_gram140_run32 := by decide +kernel

private def box18909_9_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram140_run32.bind (run row18909Orientation.signs 1 0x86ba))).map Grid.toRows)
private def box18909_9_gram140_run64 : Option (Grid 12) := box18909_9_gram140_run64Rows.map Grid.ofRows
private theorem box18909_9_gram140_run64_eq : (box18909_9_gram140_run32.bind (run row18909Orientation.signs 1 0x86ba)) = box18909_9_gram140_run64 := by decide +kernel

private theorem box18909_9_gram140_run : box18909_9_gram139_left.bind (run row18909Orientation.signs 65 0x86baa6b8a8b6a895a695869598656532a97185418531321086baa6b85397a8b65496a69586956395a195985321538143653275a1a6918591a971a95143518541a83121303210a397539754966495a3956395a19561957593985364532153653275a1a8918591a971a9512130321053976395a1959853215365328591549121303210) = box18909_9_gram140_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0x86baa6b8a8b6a895a695869598656532a97185418531321086baa6b85397a8b65496a69586956395a195985321538143653275a1a6918591a971a95143518541a83121303210a397539754966495a3956395a19561957593985364532153653275a1a8918591a971a9512130321053976395a1959853215365328591549121303210 box18909_9_gram140_run0_eq (run_from_eq row18909Orientation.signs 32 1 0x86baa6b8a8b6a895a695869598656532a97185418531321086baa6b85397a8b65496a69586956395a195985321538143653275a1a6918591a971a95143518541a831 box18909_9_gram140_run32_eq (box18909_9_gram140_run64_eq))

def box18909_9_gram140 : Tree 12 := .close 65 0x86baa6b8a8b6a895a695869598656532a97185418531321086baa6b85397a8b65496a69586956395a195985321538143653275a1a6918591a971a95143518541a83121303210a397539754966495a3956395a19561957593985364532153653275a1a8918591a971a9512130321053976395a1959853215365328591549121303210
private theorem box18909_9_gram140_checked : box18909_9_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram139_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram140_run (by decide +kernel)

private def box18909_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram139_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951))).map Grid.toRows)
private def box18909_9_gram141_run0 : Option (Grid 12) := box18909_9_gram141_run0Rows.map Grid.ofRows
private theorem box18909_9_gram141_run0_eq : (box18909_9_gram139_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951)) = box18909_9_gram141_run0 := by decide +kernel

private theorem box18909_9_gram141_run : box18909_9_gram139_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951) = box18909_9_gram141_run0 :=
  box18909_9_gram141_run0_eq

def box18909_9_gram141 : Tree 12 := .close 9 0x10a3a352a052a231a031a397a195a052a951
private theorem box18909_9_gram141_checked : box18909_9_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram139_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram141_run (by decide +kernel)

def box18909_9_gram139 : Tree 12 := .split 7 0x639565329853637272a17691a291 5 9 (79232525999911) box18909_9_gram140 box18909_9_gram141
private theorem box18909_9_gram139_checked : box18909_9_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram137_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram139_run box18909_9_gram139_left_eq box18909_9_gram139_right_eq box18909_9_gram140_checked box18909_9_gram141_checked

def box18909_9_gram137 : Tree 12 := .split 46 0x5397a19521536152653276a175a1a9716390a1956152605265326591a971639061203210a195215360526591905150316120539775a17291a97192a572a5a19575a1a291a971a195a9718541a1956194725381437591549143919251 3 9 (-138420428953119) box18909_9_gram138 box18909_9_gram139
private theorem box18909_9_gram137_checked : box18909_9_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram136_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram137_run box18909_9_gram137_left_eq box18909_9_gram137_right_eq box18909_9_gram138_checked box18909_9_gram139_checked

private def box18909_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram136_right.bind (run row18909Orientation.signs 11 0x21302153605250313210215353415491439190519031))).map Grid.toRows)
private def box18909_9_gram142_run0 : Option (Grid 12) := box18909_9_gram142_run0Rows.map Grid.ofRows
private theorem box18909_9_gram142_run0_eq : (box18909_9_gram136_right.bind (run row18909Orientation.signs 11 0x21302153605250313210215353415491439190519031)) = box18909_9_gram142_run0 := by decide +kernel

private theorem box18909_9_gram142_run : box18909_9_gram136_right.bind (run row18909Orientation.signs 11 0x21302153605250313210215353415491439190519031) = box18909_9_gram142_run0 :=
  box18909_9_gram142_run0_eq

private def box18909_9_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram142_run0 0 0 3 9 (-138420428953119) false).map Grid.toRows)
private def box18909_9_gram142_left : Option (Grid 12) := box18909_9_gram142_leftRows.map Grid.ofRows
private theorem box18909_9_gram142_left_eq : splitChild? row18909Orientation.signs box18909_9_gram142_run0 0 0 3 9 (-138420428953119) false = box18909_9_gram142_left := by decide +kernel

private def box18909_9_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram142_run0 0 0 3 9 (-138420428953119) true).map Grid.toRows)
private def box18909_9_gram142_right : Option (Grid 12) := box18909_9_gram142_rightRows.map Grid.ofRows
private theorem box18909_9_gram142_right_eq : splitChild? row18909Orientation.signs box18909_9_gram142_run0 0 0 3 9 (-138420428953119) true = box18909_9_gram142_right := by decide +kernel

private def box18909_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram142_left.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_9_gram143_run0 : Option (Grid 12) := box18909_9_gram143_run0Rows.map Grid.ofRows
private theorem box18909_9_gram143_run0_eq : (box18909_9_gram142_left.bind (run row18909Orientation.signs 1 0x9531)) = box18909_9_gram143_run0 := by decide +kernel

private theorem box18909_9_gram143_run : box18909_9_gram142_left.bind (run row18909Orientation.signs 1 0x9531) = box18909_9_gram143_run0 :=
  box18909_9_gram143_run0_eq

def box18909_9_gram143 : Tree 12 := .close 1 0x9531
private theorem box18909_9_gram143_checked : box18909_9_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram142_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram143_run (by decide +kernel)

private def box18909_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram142_right.bind (run row18909Orientation.signs 32 0x219621656194925391535362615265326591639121303210219663956195619464539253653263919261213032106395619561946453925321536152653263912130321063956194645365325391639021303210))).map Grid.toRows)
private def box18909_9_gram144_run0 : Option (Grid 12) := box18909_9_gram144_run0Rows.map Grid.ofRows
private theorem box18909_9_gram144_run0_eq : (box18909_9_gram142_right.bind (run row18909Orientation.signs 32 0x219621656194925391535362615265326591639121303210219663956195619464539253653263919261213032106395619561946453925321536152653263912130321063956194645365325391639021303210)) = box18909_9_gram144_run0 := by decide +kernel

private def box18909_9_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram144_run0.bind (run row18909Orientation.signs 10 0x2196216561949253915353626152653265916391))).map Grid.toRows)
private def box18909_9_gram144_run32 : Option (Grid 12) := box18909_9_gram144_run32Rows.map Grid.ofRows
private theorem box18909_9_gram144_run32_eq : (box18909_9_gram144_run0.bind (run row18909Orientation.signs 10 0x2196216561949253915353626152653265916391)) = box18909_9_gram144_run32 := by decide +kernel

private theorem box18909_9_gram144_run : box18909_9_gram142_right.bind (run row18909Orientation.signs 42 0x219621656194925391535362615265326591639121303210219663956195619464539253653263919261213032106395619561946453925321536152653263912130321063956194645365325391639021303210) = box18909_9_gram144_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x219621656194925391535362615265326591639121303210219663956195619464539253653263919261213032106395619561946453925321536152653263912130321063956194645365325391639021303210 box18909_9_gram144_run0_eq (box18909_9_gram144_run32_eq)

def box18909_9_gram144 : Tree 12 := .close 42 0x219621656194925391535362615265326591639121303210219663956195619464539253653263919261213032106395619561946453925321536152653263912130321063956194645365325391639021303210
private theorem box18909_9_gram144_checked : box18909_9_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram142_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram144_run (by decide +kernel)

def box18909_9_gram142 : Tree 12 := .split 11 0x21302153605250313210215353415491439190519031 3 9 (-138420428953119) box18909_9_gram143 box18909_9_gram144
private theorem box18909_9_gram142_checked : box18909_9_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram136_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram142_run box18909_9_gram142_left_eq box18909_9_gram142_right_eq box18909_9_gram143_checked box18909_9_gram144_checked

def box18909_9_gram136 : Tree 12 := .split 0 0x0 1 9 (51363459323027) box18909_9_gram137 box18909_9_gram142
private theorem box18909_9_gram136_checked : box18909_9_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram135_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram136_run box18909_9_gram136_left_eq box18909_9_gram136_right_eq box18909_9_gram137_checked box18909_9_gram142_checked

private def box18909_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram135_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195a971a951a195a971a195))).map Grid.toRows)
private def box18909_9_gram145_run0 : Option (Grid 12) := box18909_9_gram145_run0Rows.map Grid.ofRows
private theorem box18909_9_gram145_run0_eq : (box18909_9_gram135_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195a971a951a195a971a195)) = box18909_9_gram145_run0 := by decide +kernel

private theorem box18909_9_gram145_run : box18909_9_gram135_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195a971a951a195a971a195) = box18909_9_gram145_run0 :=
  box18909_9_gram145_run0_eq

private def box18909_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram145_run0 0 0 1 9 (51363459323027) false).map Grid.toRows)
private def box18909_9_gram145_left : Option (Grid 12) := box18909_9_gram145_leftRows.map Grid.ofRows
private theorem box18909_9_gram145_left_eq : splitChild? row18909Orientation.signs box18909_9_gram145_run0 0 0 1 9 (51363459323027) false = box18909_9_gram145_left := by decide +kernel

private def box18909_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram145_run0 0 0 1 9 (51363459323027) true).map Grid.toRows)
private def box18909_9_gram145_right : Option (Grid 12) := box18909_9_gram145_rightRows.map Grid.ofRows
private theorem box18909_9_gram145_right_eq : splitChild? row18909Orientation.signs box18909_9_gram145_run0 0 0 1 9 (51363459323027) true = box18909_9_gram145_right := by decide +kernel

private def box18909_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram145_left.bind (run row18909Orientation.signs 9 0x10a3a031a397a352a052a291a971a9519251))).map Grid.toRows)
private def box18909_9_gram146_run0 : Option (Grid 12) := box18909_9_gram146_run0Rows.map Grid.ofRows
private theorem box18909_9_gram146_run0_eq : (box18909_9_gram145_left.bind (run row18909Orientation.signs 9 0x10a3a031a397a352a052a291a971a9519251)) = box18909_9_gram146_run0 := by decide +kernel

private theorem box18909_9_gram146_run : box18909_9_gram145_left.bind (run row18909Orientation.signs 9 0x10a3a031a397a352a052a291a971a9519251) = box18909_9_gram146_run0 :=
  box18909_9_gram146_run0_eq

def box18909_9_gram146 : Tree 12 := .close 9 0x10a3a031a397a352a052a291a971a9519251
private theorem box18909_9_gram146_checked : box18909_9_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram145_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram146_run (by decide +kernel)

private def box18909_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram145_right.bind (run row18909Orientation.signs 31 0x312032a5a210a3975397a1952153a05275a1a971a951a231a03121303210a3975397a195215375a1a971a9515397a097a195709375a17591a971a9519031))).map Grid.toRows)
private def box18909_9_gram147_run0 : Option (Grid 12) := box18909_9_gram147_run0Rows.map Grid.ofRows
private theorem box18909_9_gram147_run0_eq : (box18909_9_gram145_right.bind (run row18909Orientation.signs 31 0x312032a5a210a3975397a1952153a05275a1a971a951a231a03121303210a3975397a195215375a1a971a9515397a097a195709375a17591a971a9519031)) = box18909_9_gram147_run0 := by decide +kernel

private theorem box18909_9_gram147_run : box18909_9_gram145_right.bind (run row18909Orientation.signs 31 0x312032a5a210a3975397a1952153a05275a1a971a951a231a03121303210a3975397a195215375a1a971a9515397a097a195709375a17591a971a9519031) = box18909_9_gram147_run0 :=
  box18909_9_gram147_run0_eq

def box18909_9_gram147 : Tree 12 := .close 31 0x312032a5a210a3975397a1952153a05275a1a971a951a231a03121303210a3975397a195215375a1a971a9515397a097a195709375a17591a971a9519031
private theorem box18909_9_gram147_checked : box18909_9_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram145_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram147_run (by decide +kernel)

def box18909_9_gram145 : Tree 12 := .split 10 0xa195a971a195a971a195a971a951a195a971a195 1 9 (51363459323027) box18909_9_gram146 box18909_9_gram147
private theorem box18909_9_gram145_checked : box18909_9_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram135_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram145_run box18909_9_gram145_left_eq box18909_9_gram145_right_eq box18909_9_gram146_checked box18909_9_gram147_checked

def box18909_9_gram135 : Tree 12 := .split 0 0x0 5 9 (95409565475327) box18909_9_gram136 box18909_9_gram145
private theorem box18909_9_gram135_checked : box18909_9_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram133_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram135_run box18909_9_gram135_left_eq box18909_9_gram135_right_eq box18909_9_gram136_checked box18909_9_gram145_checked

def box18909_9_gram133 : Tree 12 := .split 0 0x0 3 9 (-161441033371360) box18909_9_gram134 box18909_9_gram135
private theorem box18909_9_gram133_checked : box18909_9_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram132_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram133_run box18909_9_gram133_left_eq box18909_9_gram133_right_eq box18909_9_gram134_checked box18909_9_gram135_checked

private def box18909_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram132_right.bind (run row18909Orientation.signs 21 0x10a3a352a052a231a031a195a97575939153215375a15391a397a097a19570939153a971935195319031))).map Grid.toRows)
private def box18909_9_gram148_run0 : Option (Grid 12) := box18909_9_gram148_run0Rows.map Grid.ofRows
private theorem box18909_9_gram148_run0_eq : (box18909_9_gram132_right.bind (run row18909Orientation.signs 21 0x10a3a352a052a231a031a195a97575939153215375a15391a397a097a19570939153a971935195319031)) = box18909_9_gram148_run0 := by decide +kernel

private theorem box18909_9_gram148_run : box18909_9_gram132_right.bind (run row18909Orientation.signs 21 0x10a3a352a052a231a031a195a97575939153215375a15391a397a097a19570939153a971935195319031) = box18909_9_gram148_run0 :=
  box18909_9_gram148_run0_eq

def box18909_9_gram148 : Tree 12 := .close 21 0x10a3a352a052a231a031a195a97575939153215375a15391a397a097a19570939153a971935195319031
private theorem box18909_9_gram148_checked : box18909_9_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram132_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram148_run (by decide +kernel)

def box18909_9_gram132 : Tree 12 := .split 0 0x0 1 9 (79409511784141) box18909_9_gram133 box18909_9_gram148
private theorem box18909_9_gram132_checked : box18909_9_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram131_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram132_run box18909_9_gram132_left_eq box18909_9_gram132_right_eq box18909_9_gram133_checked box18909_9_gram148_checked

private theorem box18909_9_gram149_run : box18909_9_gram131_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram131_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram131_right

private def box18909_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram131_right 0 0 1 9 (73491075603621) false).map Grid.toRows)
private def box18909_9_gram149_left : Option (Grid 12) := box18909_9_gram149_leftRows.map Grid.ofRows
private theorem box18909_9_gram149_left_eq : splitChild? row18909Orientation.signs box18909_9_gram131_right 0 0 1 9 (73491075603621) false = box18909_9_gram149_left := by decide +kernel

private def box18909_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram131_right 0 0 1 9 (73491075603621) true).map Grid.toRows)
private def box18909_9_gram149_right : Option (Grid 12) := box18909_9_gram149_rightRows.map Grid.ofRows
private theorem box18909_9_gram149_right_eq : splitChild? row18909Orientation.signs box18909_9_gram131_right 0 0 1 9 (73491075603621) true = box18909_9_gram149_right := by decide +kernel

private theorem box18909_9_gram150_run : box18909_9_gram149_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram149_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram149_left

private def box18909_9_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram149_left 0 0 3 9 (-161441033371360) false).map Grid.toRows)
private def box18909_9_gram150_left : Option (Grid 12) := box18909_9_gram150_leftRows.map Grid.ofRows
private theorem box18909_9_gram150_left_eq : splitChild? row18909Orientation.signs box18909_9_gram149_left 0 0 3 9 (-161441033371360) false = box18909_9_gram150_left := by decide +kernel

private def box18909_9_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram149_left 0 0 3 9 (-161441033371360) true).map Grid.toRows)
private def box18909_9_gram150_right : Option (Grid 12) := box18909_9_gram150_rightRows.map Grid.ofRows
private theorem box18909_9_gram150_right_eq : splitChild? row18909Orientation.signs box18909_9_gram149_left 0 0 3 9 (-161441033371360) true = box18909_9_gram150_right := by decide +kernel

private def box18909_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram150_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_9_gram151_run0 : Option (Grid 12) := box18909_9_gram151_run0Rows.map Grid.ofRows
private theorem box18909_9_gram151_run0_eq : (box18909_9_gram150_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_9_gram151_run0 := by decide +kernel

private theorem box18909_9_gram151_run : box18909_9_gram150_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_9_gram151_run0 :=
  box18909_9_gram151_run0_eq

def box18909_9_gram151 : Tree 12 := .close 1 0x9043
private theorem box18909_9_gram151_checked : box18909_9_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram150_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram151_run (by decide +kernel)

private def box18909_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram150_right.bind (run row18909Orientation.signs 2 0xa951a175))).map Grid.toRows)
private def box18909_9_gram152_run0 : Option (Grid 12) := box18909_9_gram152_run0Rows.map Grid.ofRows
private theorem box18909_9_gram152_run0_eq : (box18909_9_gram150_right.bind (run row18909Orientation.signs 2 0xa951a175)) = box18909_9_gram152_run0 := by decide +kernel

private theorem box18909_9_gram152_run : box18909_9_gram150_right.bind (run row18909Orientation.signs 2 0xa951a175) = box18909_9_gram152_run0 :=
  box18909_9_gram152_run0_eq

private def box18909_9_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram152_run0 0 0 5 9 (157398683039444) false).map Grid.toRows)
private def box18909_9_gram152_left : Option (Grid 12) := box18909_9_gram152_leftRows.map Grid.ofRows
private theorem box18909_9_gram152_left_eq : splitChild? row18909Orientation.signs box18909_9_gram152_run0 0 0 5 9 (157398683039444) false = box18909_9_gram152_left := by decide +kernel

private def box18909_9_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram152_run0 0 0 5 9 (157398683039444) true).map Grid.toRows)
private def box18909_9_gram152_right : Option (Grid 12) := box18909_9_gram152_rightRows.map Grid.ofRows
private theorem box18909_9_gram152_right_eq : splitChild? row18909Orientation.signs box18909_9_gram152_run0 0 0 5 9 (157398683039444) true = box18909_9_gram152_right := by decide +kernel

private def box18909_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram152_left.bind (run row18909Orientation.signs 10 0xa253a352a2313210a397a195a971a951a1952195))).map Grid.toRows)
private def box18909_9_gram153_run0 : Option (Grid 12) := box18909_9_gram153_run0Rows.map Grid.ofRows
private theorem box18909_9_gram153_run0_eq : (box18909_9_gram152_left.bind (run row18909Orientation.signs 10 0xa253a352a2313210a397a195a971a951a1952195)) = box18909_9_gram153_run0 := by decide +kernel

private theorem box18909_9_gram153_run : box18909_9_gram152_left.bind (run row18909Orientation.signs 10 0xa253a352a2313210a397a195a971a951a1952195) = box18909_9_gram153_run0 :=
  box18909_9_gram153_run0_eq

def box18909_9_gram153 : Tree 12 := .close 10 0xa253a352a2313210a397a195a971a951a1952195
private theorem box18909_9_gram153_checked : box18909_9_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram152_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram153_run (by decide +kernel)

private def box18909_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram152_right.bind (run row18909Orientation.signs 3 0x321032952195))).map Grid.toRows)
private def box18909_9_gram154_run0 : Option (Grid 12) := box18909_9_gram154_run0Rows.map Grid.ofRows
private theorem box18909_9_gram154_run0_eq : (box18909_9_gram152_right.bind (run row18909Orientation.signs 3 0x321032952195)) = box18909_9_gram154_run0 := by decide +kernel

private theorem box18909_9_gram154_run : box18909_9_gram152_right.bind (run row18909Orientation.signs 3 0x321032952195) = box18909_9_gram154_run0 :=
  box18909_9_gram154_run0_eq

def box18909_9_gram154 : Tree 12 := .close 3 0x321032952195
private theorem box18909_9_gram154_checked : box18909_9_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram152_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram154_run (by decide +kernel)

def box18909_9_gram152 : Tree 12 := .split 2 0xa951a175 5 9 (157398683039444) box18909_9_gram153 box18909_9_gram154
private theorem box18909_9_gram152_checked : box18909_9_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram150_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram152_run box18909_9_gram152_left_eq box18909_9_gram152_right_eq box18909_9_gram153_checked box18909_9_gram154_checked

def box18909_9_gram150 : Tree 12 := .split 0 0x0 3 9 (-161441033371360) box18909_9_gram151 box18909_9_gram152
private theorem box18909_9_gram150_checked : box18909_9_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram149_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram150_run box18909_9_gram150_left_eq box18909_9_gram150_right_eq box18909_9_gram151_checked box18909_9_gram152_checked

private def box18909_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram149_right.bind (run row18909Orientation.signs 1 0xa971))).map Grid.toRows)
private def box18909_9_gram155_run0 : Option (Grid 12) := box18909_9_gram155_run0Rows.map Grid.ofRows
private theorem box18909_9_gram155_run0_eq : (box18909_9_gram149_right.bind (run row18909Orientation.signs 1 0xa971)) = box18909_9_gram155_run0 := by decide +kernel

private theorem box18909_9_gram155_run : box18909_9_gram149_right.bind (run row18909Orientation.signs 1 0xa971) = box18909_9_gram155_run0 :=
  box18909_9_gram155_run0_eq

private def box18909_9_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram155_run0 0 0 3 9 (-149560640736132) false).map Grid.toRows)
private def box18909_9_gram155_left : Option (Grid 12) := box18909_9_gram155_leftRows.map Grid.ofRows
private theorem box18909_9_gram155_left_eq : splitChild? row18909Orientation.signs box18909_9_gram155_run0 0 0 3 9 (-149560640736132) false = box18909_9_gram155_left := by decide +kernel

private def box18909_9_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram155_run0 0 0 3 9 (-149560640736132) true).map Grid.toRows)
private def box18909_9_gram155_right : Option (Grid 12) := box18909_9_gram155_rightRows.map Grid.ofRows
private theorem box18909_9_gram155_right_eq : splitChild? row18909Orientation.signs box18909_9_gram155_run0 0 0 3 9 (-149560640736132) true = box18909_9_gram155_right := by decide +kernel

private def box18909_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram155_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_9_gram156_run0 : Option (Grid 12) := box18909_9_gram156_run0Rows.map Grid.ofRows
private theorem box18909_9_gram156_run0_eq : (box18909_9_gram155_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_9_gram156_run0 := by decide +kernel

private theorem box18909_9_gram156_run : box18909_9_gram155_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_9_gram156_run0 :=
  box18909_9_gram156_run0_eq

def box18909_9_gram156 : Tree 12 := .close 1 0x9031
private theorem box18909_9_gram156_checked : box18909_9_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram155_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram156_run (by decide +kernel)

private def box18909_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram155_right.bind (run row18909Orientation.signs 6 0x913090319130903191309031))).map Grid.toRows)
private def box18909_9_gram157_run0 : Option (Grid 12) := box18909_9_gram157_run0Rows.map Grid.ofRows
private theorem box18909_9_gram157_run0_eq : (box18909_9_gram155_right.bind (run row18909Orientation.signs 6 0x913090319130903191309031)) = box18909_9_gram157_run0 := by decide +kernel

private theorem box18909_9_gram157_run : box18909_9_gram155_right.bind (run row18909Orientation.signs 6 0x913090319130903191309031) = box18909_9_gram157_run0 :=
  box18909_9_gram157_run0_eq

private def box18909_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram157_run0 0 0 5 9 (156697066648010) false).map Grid.toRows)
private def box18909_9_gram157_left : Option (Grid 12) := box18909_9_gram157_leftRows.map Grid.ofRows
private theorem box18909_9_gram157_left_eq : splitChild? row18909Orientation.signs box18909_9_gram157_run0 0 0 5 9 (156697066648010) false = box18909_9_gram157_left := by decide +kernel

private def box18909_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram157_run0 0 0 5 9 (156697066648010) true).map Grid.toRows)
private def box18909_9_gram157_right : Option (Grid 12) := box18909_9_gram157_rightRows.map Grid.ofRows
private theorem box18909_9_gram157_right_eq : splitChild? row18909Orientation.signs box18909_9_gram157_run0 0 0 5 9 (156697066648010) true = box18909_9_gram157_right := by decide +kernel

private def box18909_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram157_left.bind (run row18909Orientation.signs 17 0x312032a5a231a195a973a352a231a397a195a971a951a195a971a195a971a951a195))).map Grid.toRows)
private def box18909_9_gram158_run0 : Option (Grid 12) := box18909_9_gram158_run0Rows.map Grid.ofRows
private theorem box18909_9_gram158_run0_eq : (box18909_9_gram157_left.bind (run row18909Orientation.signs 17 0x312032a5a231a195a973a352a231a397a195a971a951a195a971a195a971a951a195)) = box18909_9_gram158_run0 := by decide +kernel

private theorem box18909_9_gram158_run : box18909_9_gram157_left.bind (run row18909Orientation.signs 17 0x312032a5a231a195a973a352a231a397a195a971a951a195a971a195a971a951a195) = box18909_9_gram158_run0 :=
  box18909_9_gram158_run0_eq

def box18909_9_gram158 : Tree 12 := .close 17 0x312032a5a231a195a973a352a231a397a195a971a951a195a971a195a971a951a195
private theorem box18909_9_gram158_checked : box18909_9_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram157_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram158_run (by decide +kernel)

private def box18909_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram157_right.bind (run row18909Orientation.signs 3 0x312032952195))).map Grid.toRows)
private def box18909_9_gram159_run0 : Option (Grid 12) := box18909_9_gram159_run0Rows.map Grid.ofRows
private theorem box18909_9_gram159_run0_eq : (box18909_9_gram157_right.bind (run row18909Orientation.signs 3 0x312032952195)) = box18909_9_gram159_run0 := by decide +kernel

private theorem box18909_9_gram159_run : box18909_9_gram157_right.bind (run row18909Orientation.signs 3 0x312032952195) = box18909_9_gram159_run0 :=
  box18909_9_gram159_run0_eq

def box18909_9_gram159 : Tree 12 := .close 3 0x312032952195
private theorem box18909_9_gram159_checked : box18909_9_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram159_run (by decide +kernel)

def box18909_9_gram157 : Tree 12 := .split 6 0x913090319130903191309031 5 9 (156697066648010) box18909_9_gram158 box18909_9_gram159
private theorem box18909_9_gram157_checked : box18909_9_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram155_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram157_run box18909_9_gram157_left_eq box18909_9_gram157_right_eq box18909_9_gram158_checked box18909_9_gram159_checked

def box18909_9_gram155 : Tree 12 := .split 1 0xa971 3 9 (-149560640736132) box18909_9_gram156 box18909_9_gram157
private theorem box18909_9_gram155_checked : box18909_9_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram149_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram155_run box18909_9_gram155_left_eq box18909_9_gram155_right_eq box18909_9_gram156_checked box18909_9_gram157_checked

def box18909_9_gram149 : Tree 12 := .split 0 0x0 1 9 (73491075603621) box18909_9_gram150 box18909_9_gram155
private theorem box18909_9_gram149_checked : box18909_9_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram131_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram149_run box18909_9_gram149_left_eq box18909_9_gram149_right_eq box18909_9_gram150_checked box18909_9_gram155_checked

def box18909_9_gram131 : Tree 12 := .split 2 0x63979083 5 9 (127763644426160) box18909_9_gram132 box18909_9_gram149
theorem box18909_9_gram131_checked : box18909_9_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram130_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram131_run box18909_9_gram131_left_eq box18909_9_gram131_right_eq box18909_9_gram132_checked box18909_9_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
