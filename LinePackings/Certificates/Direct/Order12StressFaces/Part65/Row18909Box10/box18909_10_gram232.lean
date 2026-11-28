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
private def box18909_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram231_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_10_gram232_run0 : Option (Grid 12) := box18909_10_gram232_run0Rows.map Grid.ofRows
private theorem box18909_10_gram232_run0_eq : (box18909_10_gram231_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_10_gram232_run0 := by decide +kernel

private theorem box18909_10_gram232_run : box18909_10_gram231_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_10_gram232_run0 :=
  box18909_10_gram232_run0_eq

private def box18909_10_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram232_run0 0 0 5 9 (98237588357326) false).map Grid.toRows)
private def box18909_10_gram232_left : Option (Grid 12) := box18909_10_gram232_leftRows.map Grid.ofRows
private theorem box18909_10_gram232_left_eq : splitChild? row18909Orientation.signs box18909_10_gram232_run0 0 0 5 9 (98237588357326) false = box18909_10_gram232_left := by decide +kernel

private def box18909_10_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram232_run0 0 0 5 9 (98237588357326) true).map Grid.toRows)
private def box18909_10_gram232_right : Option (Grid 12) := box18909_10_gram232_rightRows.map Grid.ofRows
private theorem box18909_10_gram232_right_eq : splitChild? row18909Orientation.signs box18909_10_gram232_run0 0 0 5 9 (98237588357326) true = box18909_10_gram232_right := by decide +kernel

private theorem box18909_10_gram233_run : box18909_10_gram232_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram232_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram232_left

private def box18909_10_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram232_left 0 0 1 9 (110583741564417) false).map Grid.toRows)
private def box18909_10_gram233_left : Option (Grid 12) := box18909_10_gram233_leftRows.map Grid.ofRows
private theorem box18909_10_gram233_left_eq : splitChild? row18909Orientation.signs box18909_10_gram232_left 0 0 1 9 (110583741564417) false = box18909_10_gram233_left := by decide +kernel

private def box18909_10_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram232_left 0 0 1 9 (110583741564417) true).map Grid.toRows)
private def box18909_10_gram233_right : Option (Grid 12) := box18909_10_gram233_rightRows.map Grid.ofRows
private theorem box18909_10_gram233_right_eq : splitChild? row18909Orientation.signs box18909_10_gram232_left 0 0 1 9 (110583741564417) true = box18909_10_gram233_right := by decide +kernel

private def box18909_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram233_left.bind (run row18909Orientation.signs 10 0x2153639060529051503143515341619454914391))).map Grid.toRows)
private def box18909_10_gram234_run0 : Option (Grid 12) := box18909_10_gram234_run0Rows.map Grid.ofRows
private theorem box18909_10_gram234_run0_eq : (box18909_10_gram233_left.bind (run row18909Orientation.signs 10 0x2153639060529051503143515341619454914391)) = box18909_10_gram234_run0 := by decide +kernel

private theorem box18909_10_gram234_run : box18909_10_gram233_left.bind (run row18909Orientation.signs 10 0x2153639060529051503143515341619454914391) = box18909_10_gram234_run0 :=
  box18909_10_gram234_run0_eq

private def box18909_10_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram234_run0 0 0 3 9 (-92138562205682) false).map Grid.toRows)
private def box18909_10_gram234_left : Option (Grid 12) := box18909_10_gram234_leftRows.map Grid.ofRows
private theorem box18909_10_gram234_left_eq : splitChild? row18909Orientation.signs box18909_10_gram234_run0 0 0 3 9 (-92138562205682) false = box18909_10_gram234_left := by decide +kernel

private def box18909_10_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram234_run0 0 0 3 9 (-92138562205682) true).map Grid.toRows)
private def box18909_10_gram234_right : Option (Grid 12) := box18909_10_gram234_rightRows.map Grid.ofRows
private theorem box18909_10_gram234_right_eq : splitChild? row18909Orientation.signs box18909_10_gram234_run0 0 0 3 9 (-92138562205682) true = box18909_10_gram234_right := by decide +kernel

private def box18909_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram234_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210))).map Grid.toRows)
private def box18909_10_gram235_run0 : Option (Grid 12) := box18909_10_gram235_run0Rows.map Grid.ofRows
private theorem box18909_10_gram235_run0_eq : (box18909_10_gram234_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210)) = box18909_10_gram235_run0 := by decide +kernel

private theorem box18909_10_gram235_run : box18909_10_gram234_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210) = box18909_10_gram235_run0 :=
  box18909_10_gram235_run0_eq

def box18909_10_gram235 : Tree 12 := .close 14 0x50425031403142966453925342536532639153914391935195313210
private theorem box18909_10_gram235_checked : box18909_10_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram234_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram235_run (by decide +kernel)

private def box18909_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram234_right.bind (run row18909Orientation.signs 21 0x653265916321321021966395619561946453925361526532639163903210619464536052653263906593))).map Grid.toRows)
private def box18909_10_gram236_run0 : Option (Grid 12) := box18909_10_gram236_run0Rows.map Grid.ofRows
private theorem box18909_10_gram236_run0_eq : (box18909_10_gram234_right.bind (run row18909Orientation.signs 21 0x653265916321321021966395619561946453925361526532639163903210619464536052653263906593)) = box18909_10_gram236_run0 := by decide +kernel

private theorem box18909_10_gram236_run : box18909_10_gram234_right.bind (run row18909Orientation.signs 21 0x653265916321321021966395619561946453925361526532639163903210619464536052653263906593) = box18909_10_gram236_run0 :=
  box18909_10_gram236_run0_eq

def box18909_10_gram236 : Tree 12 := .close 21 0x653265916321321021966395619561946453925361526532639163903210619464536052653263906593
private theorem box18909_10_gram236_checked : box18909_10_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram234_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram236_run (by decide +kernel)

def box18909_10_gram234 : Tree 12 := .split 10 0x2153639060529051503143515341619454914391 3 9 (-92138562205682) box18909_10_gram235 box18909_10_gram236
private theorem box18909_10_gram234_checked : box18909_10_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram233_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram234_run box18909_10_gram234_left_eq box18909_10_gram234_right_eq box18909_10_gram235_checked box18909_10_gram236_checked

private def box18909_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram233_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_10_gram237_run0 : Option (Grid 12) := box18909_10_gram237_run0Rows.map Grid.ofRows
private theorem box18909_10_gram237_run0_eq : (box18909_10_gram233_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_10_gram237_run0 := by decide +kernel

private theorem box18909_10_gram237_run : box18909_10_gram233_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_10_gram237_run0 :=
  box18909_10_gram237_run0_eq

def box18909_10_gram237 : Tree 12 := .close 1 0x9531
private theorem box18909_10_gram237_checked : box18909_10_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram233_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram237_run (by decide +kernel)

def box18909_10_gram233 : Tree 12 := .split 0 0x0 1 9 (110583741564417) box18909_10_gram234 box18909_10_gram237
private theorem box18909_10_gram233_checked : box18909_10_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram232_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram233_run box18909_10_gram233_left_eq box18909_10_gram233_right_eq box18909_10_gram234_checked box18909_10_gram237_checked

private theorem box18909_10_gram238_run : box18909_10_gram232_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram232_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram232_right

private def box18909_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram232_right 0 0 1 9 (111310876229380) false).map Grid.toRows)
private def box18909_10_gram238_left : Option (Grid 12) := box18909_10_gram238_leftRows.map Grid.ofRows
private theorem box18909_10_gram238_left_eq : splitChild? row18909Orientation.signs box18909_10_gram232_right 0 0 1 9 (111310876229380) false = box18909_10_gram238_left := by decide +kernel

private def box18909_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram232_right 0 0 1 9 (111310876229380) true).map Grid.toRows)
private def box18909_10_gram238_right : Option (Grid 12) := box18909_10_gram238_rightRows.map Grid.ofRows
private theorem box18909_10_gram238_right_eq : splitChild? row18909Orientation.signs box18909_10_gram232_right 0 0 1 9 (111310876229380) true = box18909_10_gram238_right := by decide +kernel

private def box18909_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram238_left.bind (run row18909Orientation.signs 8 0x21534351754153416594549143919051))).map Grid.toRows)
private def box18909_10_gram239_run0 : Option (Grid 12) := box18909_10_gram239_run0Rows.map Grid.ofRows
private theorem box18909_10_gram239_run0_eq : (box18909_10_gram238_left.bind (run row18909Orientation.signs 8 0x21534351754153416594549143919051)) = box18909_10_gram239_run0 := by decide +kernel

private theorem box18909_10_gram239_run : box18909_10_gram238_left.bind (run row18909Orientation.signs 8 0x21534351754153416594549143919051) = box18909_10_gram239_run0 :=
  box18909_10_gram239_run0_eq

private def box18909_10_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram239_run0 0 0 3 9 (-93197953583197) false).map Grid.toRows)
private def box18909_10_gram239_left : Option (Grid 12) := box18909_10_gram239_leftRows.map Grid.ofRows
private theorem box18909_10_gram239_left_eq : splitChild? row18909Orientation.signs box18909_10_gram239_run0 0 0 3 9 (-93197953583197) false = box18909_10_gram239_left := by decide +kernel

private def box18909_10_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram239_run0 0 0 3 9 (-93197953583197) true).map Grid.toRows)
private def box18909_10_gram239_right : Option (Grid 12) := box18909_10_gram239_rightRows.map Grid.ofRows
private theorem box18909_10_gram239_right_eq : splitChild? row18909Orientation.signs box18909_10_gram239_run0 0 0 3 9 (-93197953583197) true = box18909_10_gram239_right := by decide +kernel

private def box18909_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram239_left.bind (run row18909Orientation.signs 32 0x6194215361526532639021303210645160516194215361526532645163902130605132106194215361526532645163902130321061946093215363916451321061946453615265326390213032102153605250315341543140317230a3976395709343919031))).map Grid.toRows)
private def box18909_10_gram240_run0 : Option (Grid 12) := box18909_10_gram240_run0Rows.map Grid.ofRows
private theorem box18909_10_gram240_run0_eq : (box18909_10_gram239_left.bind (run row18909Orientation.signs 32 0x6194215361526532639021303210645160516194215361526532645163902130605132106194215361526532645163902130321061946093215363916451321061946453615265326390213032102153605250315341543140317230a3976395709343919031)) = box18909_10_gram240_run0 := by decide +kernel

private def box18909_10_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram240_run0.bind (run row18909Orientation.signs 19 0x6194215361526532639021303210645160516194215361526532645163902130605132106194))).map Grid.toRows)
private def box18909_10_gram240_run32 : Option (Grid 12) := box18909_10_gram240_run32Rows.map Grid.ofRows
private theorem box18909_10_gram240_run32_eq : (box18909_10_gram240_run0.bind (run row18909Orientation.signs 19 0x6194215361526532639021303210645160516194215361526532645163902130605132106194)) = box18909_10_gram240_run32 := by decide +kernel

private theorem box18909_10_gram240_run : box18909_10_gram239_left.bind (run row18909Orientation.signs 51 0x6194215361526532639021303210645160516194215361526532645163902130605132106194215361526532645163902130321061946093215363916451321061946453615265326390213032102153605250315341543140317230a3976395709343919031) = box18909_10_gram240_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x6194215361526532639021303210645160516194215361526532645163902130605132106194215361526532645163902130321061946093215363916451321061946453615265326390213032102153605250315341543140317230a3976395709343919031 box18909_10_gram240_run0_eq (box18909_10_gram240_run32_eq)

private def box18909_10_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram240_run32 0 0 5 9 (114852909680595) false).map Grid.toRows)
private def box18909_10_gram240_left : Option (Grid 12) := box18909_10_gram240_leftRows.map Grid.ofRows
private theorem box18909_10_gram240_left_eq : splitChild? row18909Orientation.signs box18909_10_gram240_run32 0 0 5 9 (114852909680595) false = box18909_10_gram240_left := by decide +kernel

private def box18909_10_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram240_run32 0 0 5 9 (114852909680595) true).map Grid.toRows)
private def box18909_10_gram240_right : Option (Grid 12) := box18909_10_gram240_rightRows.map Grid.ofRows
private theorem box18909_10_gram240_right_eq : splitChild? row18909Orientation.signs box18909_10_gram240_run32 0 0 5 9 (114852909680595) true = box18909_10_gram240_right := by decide +kernel

private def box18909_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram240_left.bind (run row18909Orientation.signs 19 0x6053536250626052659160516195653263906194645360526532503163905491639153919051))).map Grid.toRows)
private def box18909_10_gram241_run0 : Option (Grid 12) := box18909_10_gram241_run0Rows.map Grid.ofRows
private theorem box18909_10_gram241_run0_eq : (box18909_10_gram240_left.bind (run row18909Orientation.signs 19 0x6053536250626052659160516195653263906194645360526532503163905491639153919051)) = box18909_10_gram241_run0 := by decide +kernel

private theorem box18909_10_gram241_run : box18909_10_gram240_left.bind (run row18909Orientation.signs 19 0x6053536250626052659160516195653263906194645360526532503163905491639153919051) = box18909_10_gram241_run0 :=
  box18909_10_gram241_run0_eq

def box18909_10_gram241 : Tree 12 := .close 19 0x6053536250626052659160516195653263906194645360526532503163905491639153919051
private theorem box18909_10_gram241_checked : box18909_10_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram240_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram241_run (by decide +kernel)

private def box18909_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram240_right.bind (run row18909Orientation.signs 32 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a57495a195769375937293a9539253215350626052653275a16391a27160515031639021303210539772a5a195a975619475937293925321536152a0526052653275a164516051a2315031639032105397a395a195a97561946152653275a164516051639021303210a195a9756194759321536152653264519051605121303210))).map Grid.toRows)
private def box18909_10_gram242_run0 : Option (Grid 12) := box18909_10_gram242_run0Rows.map Grid.ofRows
private theorem box18909_10_gram242_run0_eq : (box18909_10_gram240_right.bind (run row18909Orientation.signs 32 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a57495a195769375937293a9539253215350626052653275a16391a27160515031639021303210539772a5a195a975619475937293925321536152a0526052653275a164516051a2315031639032105397a395a195a97561946152653275a164516051639021303210a195a9756194759321536152653264519051605121303210)) = box18909_10_gram242_run0 := by decide +kernel

private def box18909_10_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram242_run0.bind (run row18909Orientation.signs 32 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a57495a195769375937293a9539253215350626052653275a16391a27160515031639021303210539772a5a195a975619475937293925321536152a05260526532))).map Grid.toRows)
private def box18909_10_gram242_run32 : Option (Grid 12) := box18909_10_gram242_run32Rows.map Grid.ofRows
private theorem box18909_10_gram242_run32_eq : (box18909_10_gram242_run0.bind (run row18909Orientation.signs 32 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a57495a195769375937293a9539253215350626052653275a16391a27160515031639021303210539772a5a195a975619475937293925321536152a05260526532)) = box18909_10_gram242_run32 := by decide +kernel

private def box18909_10_gram242_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram242_run32.bind (run row18909Orientation.signs 22 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a5))).map Grid.toRows)
private def box18909_10_gram242_run64 : Option (Grid 12) := box18909_10_gram242_run64Rows.map Grid.ofRows
private theorem box18909_10_gram242_run64_eq : (box18909_10_gram242_run32.bind (run row18909Orientation.signs 22 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a5)) = box18909_10_gram242_run64 := by decide +kernel

private theorem box18909_10_gram242_run : box18909_10_gram240_right.bind (run row18909Orientation.signs 86 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a57495a195769375937293a9539253215350626052653275a16391a27160515031639021303210539772a5a195a975619475937293925321536152a0526052653275a164516051a2315031639032105397a395a195a97561946152653275a164516051639021303210a195a9756194759321536152653264519051605121303210) = box18909_10_gram242_run64 :=
  run_from_eq row18909Orientation.signs 32 54 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a57495a195769375937293a9539253215350626052653275a16391a27160515031639021303210539772a5a195a975619475937293925321536152a0526052653275a164516051a2315031639032105397a395a195a97561946152653275a164516051639021303210a195a9756194759321536152653264519051605121303210 box18909_10_gram242_run0_eq (run_from_eq row18909Orientation.signs 32 22 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a57495a195769375937293a9539253215350626052653275a16391a27160515031639021303210539772a5a195a975619475937293925321536152a05260526532 box18909_10_gram242_run32_eq (box18909_10_gram242_run64_eq))

def box18909_10_gram242 : Tree 12 := .close 86 0x10a3a062a2616051a610a31061946152a05260526532a691a2716051a03150316390647021303210539772a57495a195769375937293a9539253215350626052653275a16391a27160515031639021303210539772a5a195a975619475937293925321536152a0526052653275a164516051a2315031639032105397a395a195a97561946152653275a164516051639021303210a195a9756194759321536152653264519051605121303210
private theorem box18909_10_gram242_checked : box18909_10_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram240_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram242_run (by decide +kernel)

def box18909_10_gram240 : Tree 12 := .split 51 0x6194215361526532639021303210645160516194215361526532645163902130605132106194215361526532645163902130321061946093215363916451321061946453615265326390213032102153605250315341543140317230a3976395709343919031 5 9 (114852909680595) box18909_10_gram241 box18909_10_gram242
private theorem box18909_10_gram240_checked : box18909_10_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram239_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram240_run box18909_10_gram240_left_eq box18909_10_gram240_right_eq box18909_10_gram241_checked box18909_10_gram242_checked

private def box18909_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram239_right.bind (run row18909Orientation.signs 5 0x60529031502121303210))).map Grid.toRows)
private def box18909_10_gram243_run0 : Option (Grid 12) := box18909_10_gram243_run0Rows.map Grid.ofRows
private theorem box18909_10_gram243_run0_eq : (box18909_10_gram239_right.bind (run row18909Orientation.signs 5 0x60529031502121303210)) = box18909_10_gram243_run0 := by decide +kernel

private theorem box18909_10_gram243_run : box18909_10_gram239_right.bind (run row18909Orientation.signs 5 0x60529031502121303210) = box18909_10_gram243_run0 :=
  box18909_10_gram243_run0_eq

private def box18909_10_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram243_run0 0 0 5 9 (114852909680595) false).map Grid.toRows)
private def box18909_10_gram243_left : Option (Grid 12) := box18909_10_gram243_leftRows.map Grid.ofRows
private theorem box18909_10_gram243_left_eq : splitChild? row18909Orientation.signs box18909_10_gram243_run0 0 0 5 9 (114852909680595) false = box18909_10_gram243_left := by decide +kernel

private def box18909_10_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram243_run0 0 0 5 9 (114852909680595) true).map Grid.toRows)
private def box18909_10_gram243_right : Option (Grid 12) := box18909_10_gram243_rightRows.map Grid.ofRows
private theorem box18909_10_gram243_right_eq : splitChild? row18909Orientation.signs box18909_10_gram243_run0 0 0 5 9 (114852909680595) true = box18909_10_gram243_right := by decide +kernel

private def box18909_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram243_left.bind (run row18909Orientation.signs 29 0x61946453215360526532639161946453653263915021639021303210619464532153605265325021213032106395215343515341639054919051))).map Grid.toRows)
private def box18909_10_gram244_run0 : Option (Grid 12) := box18909_10_gram244_run0Rows.map Grid.ofRows
private theorem box18909_10_gram244_run0_eq : (box18909_10_gram243_left.bind (run row18909Orientation.signs 29 0x61946453215360526532639161946453653263915021639021303210619464532153605265325021213032106395215343515341639054919051)) = box18909_10_gram244_run0 := by decide +kernel

private theorem box18909_10_gram244_run : box18909_10_gram243_left.bind (run row18909Orientation.signs 29 0x61946453215360526532639161946453653263915021639021303210619464532153605265325021213032106395215343515341639054919051) = box18909_10_gram244_run0 :=
  box18909_10_gram244_run0_eq

private def box18909_10_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram244_run0 0 0 1 9 (97648398053122) false).map Grid.toRows)
private def box18909_10_gram244_left : Option (Grid 12) := box18909_10_gram244_leftRows.map Grid.ofRows
private theorem box18909_10_gram244_left_eq : splitChild? row18909Orientation.signs box18909_10_gram244_run0 0 0 1 9 (97648398053122) false = box18909_10_gram244_left := by decide +kernel

private def box18909_10_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram244_run0 0 0 1 9 (97648398053122) true).map Grid.toRows)
private def box18909_10_gram244_right : Option (Grid 12) := box18909_10_gram244_rightRows.map Grid.ofRows
private theorem box18909_10_gram244_right_eq : splitChild? row18909Orientation.signs box18909_10_gram244_run0 0 0 1 9 (97648398053122) true = box18909_10_gram244_right := by decide +kernel

private def box18909_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram244_left.bind (run row18909Orientation.signs 31 0x6152653265916321213032102196639561956194645392536152653263915341639032106194645360526532549163914391905190315021639021303210))).map Grid.toRows)
private def box18909_10_gram245_run0 : Option (Grid 12) := box18909_10_gram245_run0Rows.map Grid.ofRows
private theorem box18909_10_gram245_run0_eq : (box18909_10_gram244_left.bind (run row18909Orientation.signs 31 0x6152653265916321213032102196639561956194645392536152653263915341639032106194645360526532549163914391905190315021639021303210)) = box18909_10_gram245_run0 := by decide +kernel

private theorem box18909_10_gram245_run : box18909_10_gram244_left.bind (run row18909Orientation.signs 31 0x6152653265916321213032102196639561956194645392536152653263915341639032106194645360526532549163914391905190315021639021303210) = box18909_10_gram245_run0 :=
  box18909_10_gram245_run0_eq

def box18909_10_gram245 : Tree 12 := .close 31 0x6152653265916321213032102196639561956194645392536152653263915341639032106194645360526532549163914391905190315021639021303210
private theorem box18909_10_gram245_checked : box18909_10_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram244_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram245_run (by decide +kernel)

private def box18909_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram244_right.bind (run row18909Orientation.signs 32 0x3061603163216390213061203210219661956194659364539253605265326391926160515341503163902130321061946093645392532153615265325491639153914391905190316390))).map Grid.toRows)
private def box18909_10_gram246_run0 : Option (Grid 12) := box18909_10_gram246_run0Rows.map Grid.ofRows
private theorem box18909_10_gram246_run0_eq : (box18909_10_gram244_right.bind (run row18909Orientation.signs 32 0x3061603163216390213061203210219661956194659364539253605265326391926160515341503163902130321061946093645392532153615265325491639153914391905190316390)) = box18909_10_gram246_run0 := by decide +kernel

private def box18909_10_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram246_run0.bind (run row18909Orientation.signs 5 0x30616031632163902130))).map Grid.toRows)
private def box18909_10_gram246_run32 : Option (Grid 12) := box18909_10_gram246_run32Rows.map Grid.ofRows
private theorem box18909_10_gram246_run32_eq : (box18909_10_gram246_run0.bind (run row18909Orientation.signs 5 0x30616031632163902130)) = box18909_10_gram246_run32 := by decide +kernel

private theorem box18909_10_gram246_run : box18909_10_gram244_right.bind (run row18909Orientation.signs 37 0x3061603163216390213061203210219661956194659364539253605265326391926160515341503163902130321061946093645392532153615265325491639153914391905190316390) = box18909_10_gram246_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x3061603163216390213061203210219661956194659364539253605265326391926160515341503163902130321061946093645392532153615265325491639153914391905190316390 box18909_10_gram246_run0_eq (box18909_10_gram246_run32_eq)

def box18909_10_gram246 : Tree 12 := .close 37 0x3061603163216390213061203210219661956194659364539253605265326391926160515341503163902130321061946093645392532153615265325491639153914391905190316390
private theorem box18909_10_gram246_checked : box18909_10_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram244_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram246_run (by decide +kernel)

def box18909_10_gram244 : Tree 12 := .split 29 0x61946453215360526532639161946453653263915021639021303210619464532153605265325021213032106395215343515341639054919051 1 9 (97648398053122) box18909_10_gram245 box18909_10_gram246
private theorem box18909_10_gram244_checked : box18909_10_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram243_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram244_run box18909_10_gram244_left_eq box18909_10_gram244_right_eq box18909_10_gram245_checked box18909_10_gram246_checked

private def box18909_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram243_right.bind (run row18909Orientation.signs 11 0xa195a9756152653275a1725163906395a19575939051))).map Grid.toRows)
private def box18909_10_gram247_run0 : Option (Grid 12) := box18909_10_gram247_run0Rows.map Grid.ofRows
private theorem box18909_10_gram247_run0_eq : (box18909_10_gram243_right.bind (run row18909Orientation.signs 11 0xa195a9756152653275a1725163906395a19575939051)) = box18909_10_gram247_run0 := by decide +kernel

private theorem box18909_10_gram247_run : box18909_10_gram243_right.bind (run row18909Orientation.signs 11 0xa195a9756152653275a1725163906395a19575939051) = box18909_10_gram247_run0 :=
  box18909_10_gram247_run0_eq

private def box18909_10_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram247_run0 0 0 1 9 (97648398053122) false).map Grid.toRows)
private def box18909_10_gram247_left : Option (Grid 12) := box18909_10_gram247_leftRows.map Grid.ofRows
private theorem box18909_10_gram247_left_eq : splitChild? row18909Orientation.signs box18909_10_gram247_run0 0 0 1 9 (97648398053122) false = box18909_10_gram247_left := by decide +kernel

private def box18909_10_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram247_run0 0 0 1 9 (97648398053122) true).map Grid.toRows)
private def box18909_10_gram247_right : Option (Grid 12) := box18909_10_gram247_rightRows.map Grid.ofRows
private theorem box18909_10_gram247_right_eq : splitChild? row18909Orientation.signs box18909_10_gram247_run0 0 0 1 9 (97648398053122) true = box18909_10_gram247_right := by decide +kernel

private def box18909_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram247_left.bind (run row18909Orientation.signs 32 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691a49164916391a291a9719261a95190514231a0315031639021303210a3975397a395a195619421536152a0526052653275a164a1a691a4916391a971a2716071a951605150312130321072a5a195619472936453925321536152653276a175a1a971a471a451a2515341403163907210a1957193709354914391a97190519031))).map Grid.toRows)
private def box18909_10_gram248_run0 : Option (Grid 12) := box18909_10_gram248_run0Rows.map Grid.ofRows
private theorem box18909_10_gram248_run0_eq : (box18909_10_gram247_left.bind (run row18909Orientation.signs 32 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691a49164916391a291a9719261a95190514231a0315031639021303210a3975397a395a195619421536152a0526052653275a164a1a691a4916391a971a2716071a951605150312130321072a5a195619472936453925321536152653276a175a1a971a471a451a2515341403163907210a1957193709354914391a97190519031)) = box18909_10_gram248_run0 := by decide +kernel

private def box18909_10_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram248_run0.bind (run row18909Orientation.signs 32 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691a49164916391a291a9719261a95190514231a0315031639021303210a3975397a395a195619421536152a0526052653275a164a1a691a4916391a971a2716071))).map Grid.toRows)
private def box18909_10_gram248_run32 : Option (Grid 12) := box18909_10_gram248_run32Rows.map Grid.ofRows
private theorem box18909_10_gram248_run32_eq : (box18909_10_gram248_run0.bind (run row18909Orientation.signs 32 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691a49164916391a291a9719261a95190514231a0315031639021303210a3975397a395a195619421536152a0526052653275a164a1a691a4916391a971a2716071)) = box18909_10_gram248_run32 := by decide +kernel

private def box18909_10_gram248_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram248_run32.bind (run row18909Orientation.signs 32 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691))).map Grid.toRows)
private def box18909_10_gram248_run64 : Option (Grid 12) := box18909_10_gram248_run64Rows.map Grid.ofRows
private theorem box18909_10_gram248_run64_eq : (box18909_10_gram248_run32.bind (run row18909Orientation.signs 32 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691)) = box18909_10_gram248_run64 := by decide +kernel

private def box18909_10_gram248_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram248_run64.bind (run row18909Orientation.signs 32 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195))).map Grid.toRows)
private def box18909_10_gram248_run96 : Option (Grid 12) := box18909_10_gram248_run96Rows.map Grid.ofRows
private theorem box18909_10_gram248_run96_eq : (box18909_10_gram248_run64.bind (run row18909Orientation.signs 32 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195)) = box18909_10_gram248_run96 := by decide +kernel

private def box18909_10_gram248_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram248_run96.bind (run row18909Orientation.signs 3 0x40b8b0626052))).map Grid.toRows)
private def box18909_10_gram248_run128 : Option (Grid 12) := box18909_10_gram248_run128Rows.map Grid.ofRows
private theorem box18909_10_gram248_run128_eq : (box18909_10_gram248_run96.bind (run row18909Orientation.signs 3 0x40b8b0626052)) = box18909_10_gram248_run128 := by decide +kernel

private theorem box18909_10_gram248_run : box18909_10_gram247_left.bind (run row18909Orientation.signs 131 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691a49164916391a291a9719261a95190514231a0315031639021303210a3975397a395a195619421536152a0526052653275a164a1a691a4916391a971a2716071a951605150312130321072a5a195619472936453925321536152653276a175a1a971a471a451a2515341403163907210a1957193709354914391a97190519031) = box18909_10_gram248_run128 :=
  run_from_eq row18909Orientation.signs 32 99 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691a49164916391a291a9719261a95190514231a0315031639021303210a3975397a395a195619421536152a0526052653275a164a1a691a4916391a971a2716071a951605150312130321072a5a195619472936453925321536152653276a175a1a971a471a451a2515341403163907210a1957193709354914391a97190519031 box18909_10_gram248_run0_eq (run_from_eq row18909Orientation.signs 32 67 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691a49164916391a291a9719261a95190514231a0315031639021303210a3975397a395a195619421536152a0526052653275a164a1a691a4916391a971a2716071 box18909_10_gram248_run32_eq (run_from_eq row18909Orientation.signs 32 35 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691 box18909_10_gram248_run64_eq (run_from_eq row18909Orientation.signs 32 3 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195 box18909_10_gram248_run96_eq (box18909_10_gram248_run128_eq))))

def box18909_10_gram248 : Tree 12 := .close 131 0x40b8b062605260a1a0515031a621b4a0213032105397b2a6b0a621962194b06250626152a052605275a160a1a691a491a971a261a0315031a621a2402130a39753974296a195b265219450626152a052653275a1a691a9719261a9516051503163903290a240213032105397429692a5a1956194215350626152a0526052653275a160a1a691a49164916391a291a9719261a95190514231a0315031639021303210a3975397a395a195619421536152a0526052653275a164a1a691a4916391a971a2716071a951605150312130321072a5a195619472936453925321536152653276a175a1a971a471a451a2515341403163907210a1957193709354914391a97190519031
private theorem box18909_10_gram248_checked : box18909_10_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram247_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram248_run (by decide +kernel)

private def box18909_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram247_right.bind (run row18909Orientation.signs 32 0x431040966495905340535362506260526532659160513290926350626152653263916051639021303210619460526491645160515031619464532153615265326391435153416390321061946453215354915391439190519031))).map Grid.toRows)
private def box18909_10_gram249_run0 : Option (Grid 12) := box18909_10_gram249_run0Rows.map Grid.ofRows
private theorem box18909_10_gram249_run0_eq : (box18909_10_gram247_right.bind (run row18909Orientation.signs 32 0x431040966495905340535362506260526532659160513290926350626152653263916051639021303210619460526491645160515031619464532153615265326391435153416390321061946453215354915391439190519031)) = box18909_10_gram249_run0 := by decide +kernel

private def box18909_10_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram249_run0.bind (run row18909Orientation.signs 13 0x4310409664959053405353625062605265326591605132909263))).map Grid.toRows)
private def box18909_10_gram249_run32 : Option (Grid 12) := box18909_10_gram249_run32Rows.map Grid.ofRows
private theorem box18909_10_gram249_run32_eq : (box18909_10_gram249_run0.bind (run row18909Orientation.signs 13 0x4310409664959053405353625062605265326591605132909263)) = box18909_10_gram249_run32 := by decide +kernel

private theorem box18909_10_gram249_run : box18909_10_gram247_right.bind (run row18909Orientation.signs 45 0x431040966495905340535362506260526532659160513290926350626152653263916051639021303210619460526491645160515031619464532153615265326391435153416390321061946453215354915391439190519031) = box18909_10_gram249_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x431040966495905340535362506260526532659160513290926350626152653263916051639021303210619460526491645160515031619464532153615265326391435153416390321061946453215354915391439190519031 box18909_10_gram249_run0_eq (box18909_10_gram249_run32_eq)

def box18909_10_gram249 : Tree 12 := .close 45 0x431040966495905340535362506260526532659160513290926350626152653263916051639021303210619460526491645160515031619464532153615265326391435153416390321061946453215354915391439190519031
private theorem box18909_10_gram249_checked : box18909_10_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram247_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram249_run (by decide +kernel)

def box18909_10_gram247 : Tree 12 := .split 11 0xa195a9756152653275a1725163906395a19575939051 1 9 (97648398053122) box18909_10_gram248 box18909_10_gram249
private theorem box18909_10_gram247_checked : box18909_10_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram243_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram247_run box18909_10_gram247_left_eq box18909_10_gram247_right_eq box18909_10_gram248_checked box18909_10_gram249_checked

def box18909_10_gram243 : Tree 12 := .split 5 0x60529031502121303210 5 9 (114852909680595) box18909_10_gram244 box18909_10_gram247
private theorem box18909_10_gram243_checked : box18909_10_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram239_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram243_run box18909_10_gram243_left_eq box18909_10_gram243_right_eq box18909_10_gram244_checked box18909_10_gram247_checked

def box18909_10_gram239 : Tree 12 := .split 8 0x21534351754153416594549143919051 3 9 (-93197953583197) box18909_10_gram240 box18909_10_gram243
private theorem box18909_10_gram239_checked : box18909_10_gram239.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram238_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram239_run box18909_10_gram239_left_eq box18909_10_gram239_right_eq box18909_10_gram240_checked box18909_10_gram243_checked

private def box18909_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram238_right.bind (run row18909Orientation.signs 32 0x63106194609491746052653274916391503140316490639061946094645360526532539143919351435190515341903150314031639063959174605274915491439193514351905153415031659471949174749154915391439193519531))).map Grid.toRows)
private def box18909_10_gram250_run0 : Option (Grid 12) := box18909_10_gram250_run0Rows.map Grid.ofRows
private theorem box18909_10_gram250_run0_eq : (box18909_10_gram238_right.bind (run row18909Orientation.signs 32 0x63106194609491746052653274916391503140316490639061946094645360526532539143919351435190515341903150314031639063959174605274915491439193514351905153415031659471949174749154915391439193519531)) = box18909_10_gram250_run0 := by decide +kernel

private def box18909_10_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram250_run0.bind (run row18909Orientation.signs 15 0x631061946094917460526532749163915031403164906390619460946453))).map Grid.toRows)
private def box18909_10_gram250_run32 : Option (Grid 12) := box18909_10_gram250_run32Rows.map Grid.ofRows
private theorem box18909_10_gram250_run32_eq : (box18909_10_gram250_run0.bind (run row18909Orientation.signs 15 0x631061946094917460526532749163915031403164906390619460946453)) = box18909_10_gram250_run32 := by decide +kernel

private theorem box18909_10_gram250_run : box18909_10_gram238_right.bind (run row18909Orientation.signs 47 0x63106194609491746052653274916391503140316490639061946094645360526532539143919351435190515341903150314031639063959174605274915491439193514351905153415031659471949174749154915391439193519531) = box18909_10_gram250_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x63106194609491746052653274916391503140316490639061946094645360526532539143919351435190515341903150314031639063959174605274915491439193514351905153415031659471949174749154915391439193519531 box18909_10_gram250_run0_eq (box18909_10_gram250_run32_eq)

def box18909_10_gram250 : Tree 12 := .close 47 0x63106194609491746052653274916391503140316490639061946094645360526532539143919351435190515341903150314031639063959174605274915491439193514351905153415031659471949174749154915391439193519531
private theorem box18909_10_gram250_checked : box18909_10_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram238_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram250_run (by decide +kernel)

def box18909_10_gram238 : Tree 12 := .split 0 0x0 1 9 (111310876229380) box18909_10_gram239 box18909_10_gram250
private theorem box18909_10_gram238_checked : box18909_10_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram232_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram238_run box18909_10_gram238_left_eq box18909_10_gram238_right_eq box18909_10_gram239_checked box18909_10_gram250_checked

def box18909_10_gram232 : Tree 12 := .split 1 0x6397 5 9 (98237588357326) box18909_10_gram233 box18909_10_gram238
theorem box18909_10_gram232_checked : box18909_10_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram231_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram232_run box18909_10_gram232_left_eq box18909_10_gram232_right_eq box18909_10_gram233_checked box18909_10_gram238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
