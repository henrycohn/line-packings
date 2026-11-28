module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_12_gram248_run : box18909_12_gram247_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram247_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram247_left

private def box18909_12_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram247_left 0 0 5 9 (100258742898591) false).map Grid.toRows)
private def box18909_12_gram248_left : Option (Grid 12) := box18909_12_gram248_leftRows.map Grid.ofRows
private theorem box18909_12_gram248_left_eq : splitChild? row18909Orientation.signs box18909_12_gram247_left 0 0 5 9 (100258742898591) false = box18909_12_gram248_left := by decide +kernel

private def box18909_12_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram247_left 0 0 5 9 (100258742898591) true).map Grid.toRows)
private def box18909_12_gram248_right : Option (Grid 12) := box18909_12_gram248_rightRows.map Grid.ofRows
private theorem box18909_12_gram248_right_eq : splitChild? row18909Orientation.signs box18909_12_gram247_left 0 0 5 9 (100258742898591) true = box18909_12_gram248_right := by decide +kernel

private theorem box18909_12_gram249_run : box18909_12_gram248_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram248_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram248_left

private def box18909_12_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram248_left 0 0 1 9 (110756941707435) false).map Grid.toRows)
private def box18909_12_gram249_left : Option (Grid 12) := box18909_12_gram249_leftRows.map Grid.ofRows
private theorem box18909_12_gram249_left_eq : splitChild? row18909Orientation.signs box18909_12_gram248_left 0 0 1 9 (110756941707435) false = box18909_12_gram249_left := by decide +kernel

private def box18909_12_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram248_left 0 0 1 9 (110756941707435) true).map Grid.toRows)
private def box18909_12_gram249_right : Option (Grid 12) := box18909_12_gram249_rightRows.map Grid.ofRows
private theorem box18909_12_gram249_right_eq : splitChild? row18909Orientation.signs box18909_12_gram248_left 0 0 1 9 (110756941707435) true = box18909_12_gram249_right := by decide +kernel

private def box18909_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram249_left.bind (run row18909Orientation.signs 32 0x653265916391639561959165619464536152653263916395619464536532639161946453653263903210659321536052639021303210659321536052905150316390213032106395659321539351435153416390549143919051))).map Grid.toRows)
private def box18909_12_gram250_run0 : Option (Grid 12) := box18909_12_gram250_run0Rows.map Grid.ofRows
private theorem box18909_12_gram250_run0_eq : (box18909_12_gram249_left.bind (run row18909Orientation.signs 32 0x653265916391639561959165619464536152653263916395619464536532639161946453653263903210659321536052639021303210659321536052905150316390213032106395659321539351435153416390549143919051)) = box18909_12_gram250_run0 := by decide +kernel

private def box18909_12_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram250_run0.bind (run row18909Orientation.signs 13 0x6532659163916395619591656194645361526532639163956194))).map Grid.toRows)
private def box18909_12_gram250_run32 : Option (Grid 12) := box18909_12_gram250_run32Rows.map Grid.ofRows
private theorem box18909_12_gram250_run32_eq : (box18909_12_gram250_run0.bind (run row18909Orientation.signs 13 0x6532659163916395619591656194645361526532639163956194)) = box18909_12_gram250_run32 := by decide +kernel

private theorem box18909_12_gram250_run : box18909_12_gram249_left.bind (run row18909Orientation.signs 45 0x653265916391639561959165619464536152653263916395619464536532639161946453653263903210659321536052639021303210659321536052905150316390213032106395659321539351435153416390549143919051) = box18909_12_gram250_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x653265916391639561959165619464536152653263916395619464536532639161946453653263903210659321536052639021303210659321536052905150316390213032106395659321539351435153416390549143919051 box18909_12_gram250_run0_eq (box18909_12_gram250_run32_eq)

def box18909_12_gram250 : Tree 12 := .close 45 0x653265916391639561959165619464536152653263916395619464536532639161946453653263903210659321536052639021303210659321536052905150316390213032106395659321539351435153416390549143919051
private theorem box18909_12_gram250_checked : box18909_12_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram249_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram250_run (by decide +kernel)

private def box18909_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram249_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_12_gram251_run0 : Option (Grid 12) := box18909_12_gram251_run0Rows.map Grid.ofRows
private theorem box18909_12_gram251_run0_eq : (box18909_12_gram249_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_12_gram251_run0 := by decide +kernel

private theorem box18909_12_gram251_run : box18909_12_gram249_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_12_gram251_run0 :=
  box18909_12_gram251_run0_eq

def box18909_12_gram251 : Tree 12 := .close 1 0x9531
private theorem box18909_12_gram251_checked : box18909_12_gram251.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram249_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram251_run (by decide +kernel)

def box18909_12_gram249 : Tree 12 := .split 0 0x0 1 9 (110756941707435) box18909_12_gram250 box18909_12_gram251
private theorem box18909_12_gram249_checked : box18909_12_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram248_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram249_run box18909_12_gram249_left_eq box18909_12_gram249_right_eq box18909_12_gram250_checked box18909_12_gram251_checked

private theorem box18909_12_gram252_run : box18909_12_gram248_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram248_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram248_right

private def box18909_12_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram248_right 0 0 1 9 (111603389561265) false).map Grid.toRows)
private def box18909_12_gram252_left : Option (Grid 12) := box18909_12_gram252_leftRows.map Grid.ofRows
private theorem box18909_12_gram252_left_eq : splitChild? row18909Orientation.signs box18909_12_gram248_right 0 0 1 9 (111603389561265) false = box18909_12_gram252_left := by decide +kernel

private def box18909_12_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram248_right 0 0 1 9 (111603389561265) true).map Grid.toRows)
private def box18909_12_gram252_right : Option (Grid 12) := box18909_12_gram252_rightRows.map Grid.ofRows
private theorem box18909_12_gram252_right_eq : splitChild? row18909Orientation.signs box18909_12_gram248_right 0 0 1 9 (111603389561265) true = box18909_12_gram252_right := by decide +kernel

private def box18909_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram252_left.bind (run row18909Orientation.signs 6 0x905143517541659454914391))).map Grid.toRows)
private def box18909_12_gram253_run0 : Option (Grid 12) := box18909_12_gram253_run0Rows.map Grid.ofRows
private theorem box18909_12_gram253_run0_eq : (box18909_12_gram252_left.bind (run row18909Orientation.signs 6 0x905143517541659454914391)) = box18909_12_gram253_run0 := by decide +kernel

private theorem box18909_12_gram253_run : box18909_12_gram252_left.bind (run row18909Orientation.signs 6 0x905143517541659454914391) = box18909_12_gram253_run0 :=
  box18909_12_gram253_run0_eq

private def box18909_12_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram253_run0 0 0 3 9 (-94839057151027) false).map Grid.toRows)
private def box18909_12_gram253_left : Option (Grid 12) := box18909_12_gram253_leftRows.map Grid.ofRows
private theorem box18909_12_gram253_left_eq : splitChild? row18909Orientation.signs box18909_12_gram253_run0 0 0 3 9 (-94839057151027) false = box18909_12_gram253_left := by decide +kernel

private def box18909_12_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram253_run0 0 0 3 9 (-94839057151027) true).map Grid.toRows)
private def box18909_12_gram253_right : Option (Grid 12) := box18909_12_gram253_rightRows.map Grid.ofRows
private theorem box18909_12_gram253_right_eq : splitChild? row18909Orientation.signs box18909_12_gram253_run0 0 0 3 9 (-94839057151027) true = box18909_12_gram253_right := by decide +kernel

private def box18909_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram253_left.bind (run row18909Orientation.signs 32 0x619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619460936391645161946453215361526532639021303210215360525031534154317230a3976395709343919031))).map Grid.toRows)
private def box18909_12_gram254_run0 : Option (Grid 12) := box18909_12_gram254_run0Rows.map Grid.ofRows
private theorem box18909_12_gram254_run0_eq : (box18909_12_gram253_left.bind (run row18909Orientation.signs 32 0x619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619460936391645161946453215361526532639021303210215360525031534154317230a3976395709343919031)) = box18909_12_gram254_run0 := by decide +kernel

private def box18909_12_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram254_run0.bind (run row18909Orientation.signs 27 0x619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210))).map Grid.toRows)
private def box18909_12_gram254_run32 : Option (Grid 12) := box18909_12_gram254_run32Rows.map Grid.ofRows
private theorem box18909_12_gram254_run32_eq : (box18909_12_gram254_run0.bind (run row18909Orientation.signs 27 0x619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210)) = box18909_12_gram254_run32 := by decide +kernel

private theorem box18909_12_gram254_run : box18909_12_gram253_left.bind (run row18909Orientation.signs 59 0x619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619460936391645161946453215361526532639021303210215360525031534154317230a3976395709343919031) = box18909_12_gram254_run32 :=
  run_from_eq row18909Orientation.signs 32 27 0x619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619460936391645161946453215361526532639021303210215360525031534154317230a3976395709343919031 box18909_12_gram254_run0_eq (box18909_12_gram254_run32_eq)

private def box18909_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram254_run32 0 0 5 9 (116260583546955) false).map Grid.toRows)
private def box18909_12_gram254_left : Option (Grid 12) := box18909_12_gram254_leftRows.map Grid.ofRows
private theorem box18909_12_gram254_left_eq : splitChild? row18909Orientation.signs box18909_12_gram254_run32 0 0 5 9 (116260583546955) false = box18909_12_gram254_left := by decide +kernel

private def box18909_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram254_run32 0 0 5 9 (116260583546955) true).map Grid.toRows)
private def box18909_12_gram254_right : Option (Grid 12) := box18909_12_gram254_rightRows.map Grid.ofRows
private theorem box18909_12_gram254_right_eq : splitChild? row18909Orientation.signs box18909_12_gram254_run32 0 0 5 9 (116260583546955) true = box18909_12_gram254_right := by decide +kernel

private def box18909_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram254_left.bind (run row18909Orientation.signs 32 0x3120219692a532a561959165a2939263a9536532635053103210a975215350626052653275a16051639021303210a1956195a975215350626052653275a1639160516390613021303210a395a195a9756194645321536052653263916051754150316390213032106194759360932153653254916391539164519051639021303210))).map Grid.toRows)
private def box18909_12_gram255_run0 : Option (Grid 12) := box18909_12_gram255_run0Rows.map Grid.ofRows
private theorem box18909_12_gram255_run0_eq : (box18909_12_gram254_left.bind (run row18909Orientation.signs 32 0x3120219692a532a561959165a2939263a9536532635053103210a975215350626052653275a16051639021303210a1956195a975215350626052653275a1639160516390613021303210a395a195a9756194645321536052653263916051754150316390213032106194759360932153653254916391539164519051639021303210)) = box18909_12_gram255_run0 := by decide +kernel

private def box18909_12_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram255_run0.bind (run row18909Orientation.signs 32 0x3120219692a532a561959165a2939263a9536532635053103210a975215350626052653275a16051639021303210a1956195a975215350626052653275a163916051))).map Grid.toRows)
private def box18909_12_gram255_run32 : Option (Grid 12) := box18909_12_gram255_run32Rows.map Grid.ofRows
private theorem box18909_12_gram255_run32_eq : (box18909_12_gram255_run0.bind (run row18909Orientation.signs 32 0x3120219692a532a561959165a2939263a9536532635053103210a975215350626052653275a16051639021303210a1956195a975215350626052653275a163916051)) = box18909_12_gram255_run32 := by decide +kernel

private def box18909_12_gram255_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram255_run32.bind (run row18909Orientation.signs 1 0x3120))).map Grid.toRows)
private def box18909_12_gram255_run64 : Option (Grid 12) := box18909_12_gram255_run64Rows.map Grid.ofRows
private theorem box18909_12_gram255_run64_eq : (box18909_12_gram255_run32.bind (run row18909Orientation.signs 1 0x3120)) = box18909_12_gram255_run64 := by decide +kernel

private theorem box18909_12_gram255_run : box18909_12_gram254_left.bind (run row18909Orientation.signs 65 0x3120219692a532a561959165a2939263a9536532635053103210a975215350626052653275a16051639021303210a1956195a975215350626052653275a1639160516390613021303210a395a195a9756194645321536052653263916051754150316390213032106194759360932153653254916391539164519051639021303210) = box18909_12_gram255_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0x3120219692a532a561959165a2939263a9536532635053103210a975215350626052653275a16051639021303210a1956195a975215350626052653275a1639160516390613021303210a395a195a9756194645321536052653263916051754150316390213032106194759360932153653254916391539164519051639021303210 box18909_12_gram255_run0_eq (run_from_eq row18909Orientation.signs 32 1 0x3120219692a532a561959165a2939263a9536532635053103210a975215350626052653275a16051639021303210a1956195a975215350626052653275a163916051 box18909_12_gram255_run32_eq (box18909_12_gram255_run64_eq))

def box18909_12_gram255 : Tree 12 := .close 65 0x3120219692a532a561959165a2939263a9536532635053103210a975215350626052653275a16051639021303210a1956195a975215350626052653275a1639160516390613021303210a395a195a9756194645321536052653263916051754150316390213032106194759360932153653254916391539164519051639021303210
private theorem box18909_12_gram255_checked : box18909_12_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram254_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram255_run (by decide +kernel)

private def box18909_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram254_right.bind (run row18909Orientation.signs 32 0x6530631050626052653263916051503163506130321053976194215350626052653275a1639164516051503163905397a195a95361526052653275a150316390a3105397a195a9756194605275a164516051a03150315397a195a9756194a3526152a052653275a1a2716451639072a5a195a975a2937293925375a1a195a97575939051))).map Grid.toRows)
private def box18909_12_gram256_run0 : Option (Grid 12) := box18909_12_gram256_run0Rows.map Grid.ofRows
private theorem box18909_12_gram256_run0_eq : (box18909_12_gram254_right.bind (run row18909Orientation.signs 32 0x6530631050626052653263916051503163506130321053976194215350626052653275a1639164516051503163905397a195a95361526052653275a150316390a3105397a195a9756194605275a164516051a03150315397a195a9756194a3526152a052653275a1a2716451639072a5a195a975a2937293925375a1a195a97575939051)) = box18909_12_gram256_run0 := by decide +kernel

private def box18909_12_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram256_run0.bind (run row18909Orientation.signs 32 0x6530631050626052653263916051503163506130321053976194215350626052653275a1639164516051503163905397a195a95361526052653275a150316390a3105397))).map Grid.toRows)
private def box18909_12_gram256_run32 : Option (Grid 12) := box18909_12_gram256_run32Rows.map Grid.ofRows
private theorem box18909_12_gram256_run32_eq : (box18909_12_gram256_run0.bind (run row18909Orientation.signs 32 0x6530631050626052653263916051503163506130321053976194215350626052653275a1639164516051503163905397a195a95361526052653275a150316390a3105397)) = box18909_12_gram256_run32 := by decide +kernel

private def box18909_12_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram256_run32.bind (run row18909Orientation.signs 2 0x65306310))).map Grid.toRows)
private def box18909_12_gram256_run64 : Option (Grid 12) := box18909_12_gram256_run64Rows.map Grid.ofRows
private theorem box18909_12_gram256_run64_eq : (box18909_12_gram256_run32.bind (run row18909Orientation.signs 2 0x65306310)) = box18909_12_gram256_run64 := by decide +kernel

private theorem box18909_12_gram256_run : box18909_12_gram254_right.bind (run row18909Orientation.signs 66 0x6530631050626052653263916051503163506130321053976194215350626052653275a1639164516051503163905397a195a95361526052653275a150316390a3105397a195a9756194605275a164516051a03150315397a195a9756194a3526152a052653275a1a2716451639072a5a195a975a2937293925375a1a195a97575939051) = box18909_12_gram256_run64 :=
  run_from_eq row18909Orientation.signs 32 34 0x6530631050626052653263916051503163506130321053976194215350626052653275a1639164516051503163905397a195a95361526052653275a150316390a3105397a195a9756194605275a164516051a03150315397a195a9756194a3526152a052653275a1a2716451639072a5a195a975a2937293925375a1a195a97575939051 box18909_12_gram256_run0_eq (run_from_eq row18909Orientation.signs 32 2 0x6530631050626052653263916051503163506130321053976194215350626052653275a1639164516051503163905397a195a95361526052653275a150316390a3105397 box18909_12_gram256_run32_eq (box18909_12_gram256_run64_eq))

def box18909_12_gram256 : Tree 12 := .close 66 0x6530631050626052653263916051503163506130321053976194215350626052653275a1639164516051503163905397a195a95361526052653275a150316390a3105397a195a9756194605275a164516051a03150315397a195a9756194a3526152a052653275a1a2716451639072a5a195a975a2937293925375a1a195a97575939051
private theorem box18909_12_gram256_checked : box18909_12_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram254_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram256_run (by decide +kernel)

def box18909_12_gram254 : Tree 12 := .split 59 0x619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619421536152653264516051639021303210619460936391645161946453215361526532639021303210215360525031534154317230a3976395709343919031 5 9 (116260583546955) box18909_12_gram255 box18909_12_gram256
private theorem box18909_12_gram254_checked : box18909_12_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram253_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram254_run box18909_12_gram254_left_eq box18909_12_gram254_right_eq box18909_12_gram255_checked box18909_12_gram256_checked

private theorem box18909_12_gram257_run : box18909_12_gram253_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram253_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram253_right

private def box18909_12_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram253_right 0 0 5 9 (116260583546955) false).map Grid.toRows)
private def box18909_12_gram257_left : Option (Grid 12) := box18909_12_gram257_leftRows.map Grid.ofRows
private theorem box18909_12_gram257_left_eq : splitChild? row18909Orientation.signs box18909_12_gram253_right 0 0 5 9 (116260583546955) false = box18909_12_gram257_left := by decide +kernel

private def box18909_12_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram253_right 0 0 5 9 (116260583546955) true).map Grid.toRows)
private def box18909_12_gram257_right : Option (Grid 12) := box18909_12_gram257_rightRows.map Grid.ofRows
private theorem box18909_12_gram257_right_eq : splitChild? row18909Orientation.signs box18909_12_gram253_right 0 0 5 9 (116260583546955) true = box18909_12_gram257_right := by decide +kernel

private def box18909_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram257_left.bind (run row18909Orientation.signs 22 0x6194645365323210215321303210215363902130321021536052503121303210639521534351534154919051))).map Grid.toRows)
private def box18909_12_gram258_run0 : Option (Grid 12) := box18909_12_gram258_run0Rows.map Grid.ofRows
private theorem box18909_12_gram258_run0_eq : (box18909_12_gram257_left.bind (run row18909Orientation.signs 22 0x6194645365323210215321303210215363902130321021536052503121303210639521534351534154919051)) = box18909_12_gram258_run0 := by decide +kernel

private theorem box18909_12_gram258_run : box18909_12_gram257_left.bind (run row18909Orientation.signs 22 0x6194645365323210215321303210215363902130321021536052503121303210639521534351534154919051) = box18909_12_gram258_run0 :=
  box18909_12_gram258_run0_eq

private def box18909_12_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram258_run0 0 0 1 9 (98337512378572) false).map Grid.toRows)
private def box18909_12_gram258_left : Option (Grid 12) := box18909_12_gram258_leftRows.map Grid.ofRows
private theorem box18909_12_gram258_left_eq : splitChild? row18909Orientation.signs box18909_12_gram258_run0 0 0 1 9 (98337512378572) false = box18909_12_gram258_left := by decide +kernel

private def box18909_12_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram258_run0 0 0 1 9 (98337512378572) true).map Grid.toRows)
private def box18909_12_gram258_right : Option (Grid 12) := box18909_12_gram258_rightRows.map Grid.ofRows
private theorem box18909_12_gram258_right_eq : splitChild? row18909Orientation.signs box18909_12_gram258_run0 0 0 1 9 (98337512378572) true = box18909_12_gram258_right := by decide +kernel

private def box18909_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram258_left.bind (run row18909Orientation.signs 32 0x61526532659163212130321021966395619561949253653263919261645121303210639561946453925321536152653263914351534163902130321061946453215365325491639153914391905190312130))).map Grid.toRows)
private def box18909_12_gram259_run0 : Option (Grid 12) := box18909_12_gram259_run0Rows.map Grid.ofRows
private theorem box18909_12_gram259_run0_eq : (box18909_12_gram258_left.bind (run row18909Orientation.signs 32 0x61526532659163212130321021966395619561949253653263919261645121303210639561946453925321536152653263914351534163902130321061946453215365325491639153914391905190312130)) = box18909_12_gram259_run0 := by decide +kernel

private def box18909_12_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram259_run0.bind (run row18909Orientation.signs 9 0x615265326591632121303210219663956195))).map Grid.toRows)
private def box18909_12_gram259_run32 : Option (Grid 12) := box18909_12_gram259_run32Rows.map Grid.ofRows
private theorem box18909_12_gram259_run32_eq : (box18909_12_gram259_run0.bind (run row18909Orientation.signs 9 0x615265326591632121303210219663956195)) = box18909_12_gram259_run32 := by decide +kernel

private theorem box18909_12_gram259_run : box18909_12_gram258_left.bind (run row18909Orientation.signs 41 0x61526532659163212130321021966395619561949253653263919261645121303210639561946453925321536152653263914351534163902130321061946453215365325491639153914391905190312130) = box18909_12_gram259_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x61526532659163212130321021966395619561949253653263919261645121303210639561946453925321536152653263914351534163902130321061946453215365325491639153914391905190312130 box18909_12_gram259_run0_eq (box18909_12_gram259_run32_eq)

def box18909_12_gram259 : Tree 12 := .close 41 0x61526532659163212130321021966395619561949253653263919261645121303210639561946453925321536152653263914351534163902130321061946453215365325491639153914391905190312130
private theorem box18909_12_gram259_checked : box18909_12_gram259.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram258_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram259_run (by decide +kernel)

private def box18909_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram258_right.bind (run row18909Orientation.signs 23 0x60526591603150316390619561946453615260526532639163903210619450936453215354915391439190519031))).map Grid.toRows)
private def box18909_12_gram260_run0 : Option (Grid 12) := box18909_12_gram260_run0Rows.map Grid.ofRows
private theorem box18909_12_gram260_run0_eq : (box18909_12_gram258_right.bind (run row18909Orientation.signs 23 0x60526591603150316390619561946453615260526532639163903210619450936453215354915391439190519031)) = box18909_12_gram260_run0 := by decide +kernel

private theorem box18909_12_gram260_run : box18909_12_gram258_right.bind (run row18909Orientation.signs 23 0x60526591603150316390619561946453615260526532639163903210619450936453215354915391439190519031) = box18909_12_gram260_run0 :=
  box18909_12_gram260_run0_eq

def box18909_12_gram260 : Tree 12 := .close 23 0x60526591603150316390619561946453615260526532639163903210619450936453215354915391439190519031
private theorem box18909_12_gram260_checked : box18909_12_gram260.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram258_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram260_run (by decide +kernel)

def box18909_12_gram258 : Tree 12 := .split 22 0x6194645365323210215321303210215363902130321021536052503121303210639521534351534154919051 1 9 (98337512378572) box18909_12_gram259 box18909_12_gram260
private theorem box18909_12_gram258_checked : box18909_12_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram257_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram258_run box18909_12_gram258_left_eq box18909_12_gram258_right_eq box18909_12_gram259_checked box18909_12_gram260_checked

private def box18909_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram257_right.bind (run row18909Orientation.signs 1 0x6395))).map Grid.toRows)
private def box18909_12_gram261_run0 : Option (Grid 12) := box18909_12_gram261_run0Rows.map Grid.ofRows
private theorem box18909_12_gram261_run0_eq : (box18909_12_gram257_right.bind (run row18909Orientation.signs 1 0x6395)) = box18909_12_gram261_run0 := by decide +kernel

private theorem box18909_12_gram261_run : box18909_12_gram257_right.bind (run row18909Orientation.signs 1 0x6395) = box18909_12_gram261_run0 :=
  box18909_12_gram261_run0_eq

private def box18909_12_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram261_run0 0 0 1 9 (98337512378572) false).map Grid.toRows)
private def box18909_12_gram261_left : Option (Grid 12) := box18909_12_gram261_leftRows.map Grid.ofRows
private theorem box18909_12_gram261_left_eq : splitChild? row18909Orientation.signs box18909_12_gram261_run0 0 0 1 9 (98337512378572) false = box18909_12_gram261_left := by decide +kernel

private def box18909_12_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram261_run0 0 0 1 9 (98337512378572) true).map Grid.toRows)
private def box18909_12_gram261_right : Option (Grid 12) := box18909_12_gram261_rightRows.map Grid.ofRows
private theorem box18909_12_gram261_right_eq : splitChild? row18909Orientation.signs box18909_12_gram261_run0 0 0 1 9 (98337512378572) true = box18909_12_gram261_right := by decide +kernel

private def box18909_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram261_left.bind (run row18909Orientation.signs 28 0xa1956194a97164516051a1956194a9716451a19561946052a97164515031a195619464539253215361526532534163905491439190519031))).map Grid.toRows)
private def box18909_12_gram262_run0 : Option (Grid 12) := box18909_12_gram262_run0Rows.map Grid.ofRows
private theorem box18909_12_gram262_run0_eq : (box18909_12_gram261_left.bind (run row18909Orientation.signs 28 0xa1956194a97164516051a1956194a9716451a19561946052a97164515031a195619464539253215361526532534163905491439190519031)) = box18909_12_gram262_run0 := by decide +kernel

private theorem box18909_12_gram262_run : box18909_12_gram261_left.bind (run row18909Orientation.signs 28 0xa1956194a97164516051a1956194a9716451a19561946052a97164515031a195619464539253215361526532534163905491439190519031) = box18909_12_gram262_run0 :=
  box18909_12_gram262_run0_eq

private def box18909_12_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram262_run0 0 0 3 9 (-83463907873266) false).map Grid.toRows)
private def box18909_12_gram262_left : Option (Grid 12) := box18909_12_gram262_leftRows.map Grid.ofRows
private theorem box18909_12_gram262_left_eq : splitChild? row18909Orientation.signs box18909_12_gram262_run0 0 0 3 9 (-83463907873266) false = box18909_12_gram262_left := by decide +kernel

private def box18909_12_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram262_run0 0 0 3 9 (-83463907873266) true).map Grid.toRows)
private def box18909_12_gram262_right : Option (Grid 12) := box18909_12_gram262_rightRows.map Grid.ofRows
private theorem box18909_12_gram262_right_eq : splitChild? row18909Orientation.signs box18909_12_gram262_run0 0 0 3 9 (-83463907873266) true = box18909_12_gram262_right := by decide +kernel

private def box18909_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram262_left.bind (run row18909Orientation.signs 29 0x63106152605265326051503163903290213053976052653275a1926160515031639032905397a195a975759371936152653275a1639190316390))).map Grid.toRows)
private def box18909_12_gram263_run0 : Option (Grid 12) := box18909_12_gram263_run0Rows.map Grid.ofRows
private theorem box18909_12_gram263_run0_eq : (box18909_12_gram262_left.bind (run row18909Orientation.signs 29 0x63106152605265326051503163903290213053976052653275a1926160515031639032905397a195a975759371936152653275a1639190316390)) = box18909_12_gram263_run0 := by decide +kernel

private theorem box18909_12_gram263_run : box18909_12_gram262_left.bind (run row18909Orientation.signs 29 0x63106152605265326051503163903290213053976052653275a1926160515031639032905397a195a975759371936152653275a1639190316390) = box18909_12_gram263_run0 :=
  box18909_12_gram263_run0_eq

def box18909_12_gram263 : Tree 12 := .close 29 0x63106152605265326051503163903290213053976052653275a1926160515031639032905397a195a975759371936152653275a1639190316390
private theorem box18909_12_gram263_checked : box18909_12_gram263.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram262_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram263_run (by decide +kernel)

private def box18909_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram262_right.bind (run row18909Orientation.signs 32 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a6219692a59263b06250626152a0526052653275a160a1a691a4916391a291a971a07192615031a62163213290a84021305397219692a5a195b2659263b56250626152a052653275a1a691a491a291a971a471607192614031639032902130a495a195a975769375937193709360936152653275a17691639143919261903163903290))).map Grid.toRows)
private def box18909_12_gram264_run0 : Option (Grid 12) := box18909_12_gram264_run0Rows.map Grid.ofRows
private theorem box18909_12_gram264_run0_eq : (box18909_12_gram262_right.bind (run row18909Orientation.signs 32 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a6219692a59263b06250626152a0526052653275a160a1a691a4916391a291a971a07192615031a62163213290a84021305397219692a5a195b2659263b56250626152a052653275a1a691a491a291a971a471607192614031639032902130a495a195a975769375937193709360936152653275a17691639143919261903163903290)) = box18909_12_gram264_run0 := by decide +kernel

private def box18909_12_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram264_run0.bind (run row18909Orientation.signs 32 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a6219692a59263b06250626152a0526052653275a160a1a691a4916391a291a971a07192615031a62163213290a84021305397219692a5a195b2659263b56250626152))).map Grid.toRows)
private def box18909_12_gram264_run32 : Option (Grid 12) := box18909_12_gram264_run32Rows.map Grid.ofRows
private theorem box18909_12_gram264_run32_eq : (box18909_12_gram264_run0.bind (run row18909Orientation.signs 32 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a6219692a59263b06250626152a0526052653275a160a1a691a4916391a291a971a07192615031a62163213290a84021305397219692a5a195b2659263b56250626152)) = box18909_12_gram264_run32 := by decide +kernel

private def box18909_12_gram264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram264_run32.bind (run row18909Orientation.signs 19 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a62196))).map Grid.toRows)
private def box18909_12_gram264_run64 : Option (Grid 12) := box18909_12_gram264_run64Rows.map Grid.ofRows
private theorem box18909_12_gram264_run64_eq : (box18909_12_gram264_run32.bind (run row18909Orientation.signs 19 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a62196)) = box18909_12_gram264_run64 := by decide +kernel

private theorem box18909_12_gram264_run : box18909_12_gram262_right.bind (run row18909Orientation.signs 83 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a6219692a59263b06250626152a0526052653275a160a1a691a4916391a291a971a07192615031a62163213290a84021305397219692a5a195b2659263b56250626152a052653275a1a691a491a291a971a471607192614031639032902130a495a195a975769375937193709360936152653275a17691639143919261903163903290) = box18909_12_gram264_run64 :=
  run_from_eq row18909Orientation.signs 32 51 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a6219692a59263b06250626152a0526052653275a160a1a691a4916391a291a971a07192615031a62163213290a84021305397219692a5a195b2659263b56250626152a052653275a1a691a491a291a971a471607192614031639032902130a495a195a975769375937193709360936152653275a17691639143919261903163903290 box18909_12_gram264_run0_eq (run_from_eq row18909Orientation.signs 32 19 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a6219692a59263b06250626152a0526052653275a160a1a691a4916391a291a971a07192615031a62163213290a84021305397219692a5a195b2659263b56250626152 box18909_12_gram264_run32_eq (box18909_12_gram264_run64_eq))

def box18909_12_gram264 : Tree 12 := .close 83 0xb084b483b362b062605260a16391a0515031a621b4a021303210b3a8a3975397b2a6b0a6219692a59263b06250626152a0526052653275a160a1a691a4916391a291a971a07192615031a62163213290a84021305397219692a5a195b2659263b56250626152a052653275a1a691a491a291a971a471607192614031639032902130a495a195a975769375937193709360936152653275a17691639143919261903163903290
private theorem box18909_12_gram264_checked : box18909_12_gram264.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram262_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram264_run (by decide +kernel)

def box18909_12_gram262 : Tree 12 := .split 28 0xa1956194a97164516051a1956194a9716451a19561946052a97164515031a195619464539253215361526532534163905491439190519031 3 9 (-83463907873266) box18909_12_gram263 box18909_12_gram264
private theorem box18909_12_gram262_checked : box18909_12_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram261_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram262_run box18909_12_gram262_left_eq box18909_12_gram262_right_eq box18909_12_gram263_checked box18909_12_gram264_checked

private def box18909_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram261_right.bind (run row18909Orientation.signs 32 0x9165653232906350531092635062905160515062653263916051639061946453615260526532639150316390619464536052653253415031639054915391439190519031))).map Grid.toRows)
private def box18909_12_gram265_run0 : Option (Grid 12) := box18909_12_gram265_run0Rows.map Grid.ofRows
private theorem box18909_12_gram265_run0_eq : (box18909_12_gram261_right.bind (run row18909Orientation.signs 32 0x9165653232906350531092635062905160515062653263916051639061946453615260526532639150316390619464536052653253415031639054915391439190519031)) = box18909_12_gram265_run0 := by decide +kernel

private def box18909_12_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram265_run0.bind (run row18909Orientation.signs 2 0x91656532))).map Grid.toRows)
private def box18909_12_gram265_run32 : Option (Grid 12) := box18909_12_gram265_run32Rows.map Grid.ofRows
private theorem box18909_12_gram265_run32_eq : (box18909_12_gram265_run0.bind (run row18909Orientation.signs 2 0x91656532)) = box18909_12_gram265_run32 := by decide +kernel

private theorem box18909_12_gram265_run : box18909_12_gram261_right.bind (run row18909Orientation.signs 34 0x9165653232906350531092635062905160515062653263916051639061946453615260526532639150316390619464536052653253415031639054915391439190519031) = box18909_12_gram265_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x9165653232906350531092635062905160515062653263916051639061946453615260526532639150316390619464536052653253415031639054915391439190519031 box18909_12_gram265_run0_eq (box18909_12_gram265_run32_eq)

def box18909_12_gram265 : Tree 12 := .close 34 0x9165653232906350531092635062905160515062653263916051639061946453615260526532639150316390619464536052653253415031639054915391439190519031
private theorem box18909_12_gram265_checked : box18909_12_gram265.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram261_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram265_run (by decide +kernel)

def box18909_12_gram261 : Tree 12 := .split 1 0x6395 1 9 (98337512378572) box18909_12_gram262 box18909_12_gram265
private theorem box18909_12_gram261_checked : box18909_12_gram261.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram257_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram261_run box18909_12_gram261_left_eq box18909_12_gram261_right_eq box18909_12_gram262_checked box18909_12_gram265_checked

def box18909_12_gram257 : Tree 12 := .split 0 0x0 5 9 (116260583546955) box18909_12_gram258 box18909_12_gram261
private theorem box18909_12_gram257_checked : box18909_12_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram253_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram257_run box18909_12_gram257_left_eq box18909_12_gram257_right_eq box18909_12_gram258_checked box18909_12_gram261_checked

def box18909_12_gram253 : Tree 12 := .split 6 0x905143517541659454914391 3 9 (-94839057151027) box18909_12_gram254 box18909_12_gram257
private theorem box18909_12_gram253_checked : box18909_12_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram252_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram253_run box18909_12_gram253_left_eq box18909_12_gram253_right_eq box18909_12_gram254_checked box18909_12_gram257_checked

private def box18909_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram252_right.bind (run row18909Orientation.signs 32 0x6052651061946094917464536152605265327491549143919051903150314031639063959174605274915391935143515341503171949174659274915491539143919251905195319031))).map Grid.toRows)
private def box18909_12_gram266_run0 : Option (Grid 12) := box18909_12_gram266_run0Rows.map Grid.ofRows
private theorem box18909_12_gram266_run0_eq : (box18909_12_gram252_right.bind (run row18909Orientation.signs 32 0x6052651061946094917464536152605265327491549143919051903150314031639063959174605274915391935143515341503171949174659274915491539143919251905195319031)) = box18909_12_gram266_run0 := by decide +kernel

private def box18909_12_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram266_run0.bind (run row18909Orientation.signs 5 0x60526510619460949174))).map Grid.toRows)
private def box18909_12_gram266_run32 : Option (Grid 12) := box18909_12_gram266_run32Rows.map Grid.ofRows
private theorem box18909_12_gram266_run32_eq : (box18909_12_gram266_run0.bind (run row18909Orientation.signs 5 0x60526510619460949174)) = box18909_12_gram266_run32 := by decide +kernel

private theorem box18909_12_gram266_run : box18909_12_gram252_right.bind (run row18909Orientation.signs 37 0x6052651061946094917464536152605265327491549143919051903150314031639063959174605274915391935143515341503171949174659274915491539143919251905195319031) = box18909_12_gram266_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x6052651061946094917464536152605265327491549143919051903150314031639063959174605274915391935143515341503171949174659274915491539143919251905195319031 box18909_12_gram266_run0_eq (box18909_12_gram266_run32_eq)

def box18909_12_gram266 : Tree 12 := .close 37 0x6052651061946094917464536152605265327491549143919051903150314031639063959174605274915391935143515341503171949174659274915491539143919251905195319031
private theorem box18909_12_gram266_checked : box18909_12_gram266.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram252_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram266_run (by decide +kernel)

def box18909_12_gram252 : Tree 12 := .split 0 0x0 1 9 (111603389561265) box18909_12_gram253 box18909_12_gram266
private theorem box18909_12_gram252_checked : box18909_12_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram248_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram252_run box18909_12_gram252_left_eq box18909_12_gram252_right_eq box18909_12_gram253_checked box18909_12_gram266_checked

def box18909_12_gram248 : Tree 12 := .split 0 0x0 5 9 (100258742898591) box18909_12_gram249 box18909_12_gram252
theorem box18909_12_gram248_checked : box18909_12_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram247_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram248_run box18909_12_gram248_left_eq box18909_12_gram248_right_eq box18909_12_gram249_checked box18909_12_gram252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
