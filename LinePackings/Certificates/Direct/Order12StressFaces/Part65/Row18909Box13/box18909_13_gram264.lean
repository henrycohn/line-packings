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
private theorem box18909_13_gram264_run : box18909_13_gram263_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram263_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram263_left

private def box18909_13_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram263_left 0 0 5 9 (101132797984009) false).map Grid.toRows)
private def box18909_13_gram264_left : Option (Grid 12) := box18909_13_gram264_leftRows.map Grid.ofRows
private theorem box18909_13_gram264_left_eq : splitChild? row18909Orientation.signs box18909_13_gram263_left 0 0 5 9 (101132797984009) false = box18909_13_gram264_left := by decide +kernel

private def box18909_13_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram263_left 0 0 5 9 (101132797984009) true).map Grid.toRows)
private def box18909_13_gram264_right : Option (Grid 12) := box18909_13_gram264_rightRows.map Grid.ofRows
private theorem box18909_13_gram264_right_eq : splitChild? row18909Orientation.signs box18909_13_gram263_left 0 0 5 9 (101132797984009) true = box18909_13_gram264_right := by decide +kernel

private theorem box18909_13_gram265_run : box18909_13_gram264_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram264_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram264_left

private def box18909_13_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram264_left 0 0 1 9 (110794781932448) false).map Grid.toRows)
private def box18909_13_gram265_left : Option (Grid 12) := box18909_13_gram265_leftRows.map Grid.ofRows
private theorem box18909_13_gram265_left_eq : splitChild? row18909Orientation.signs box18909_13_gram264_left 0 0 1 9 (110794781932448) false = box18909_13_gram265_left := by decide +kernel

private def box18909_13_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram264_left 0 0 1 9 (110794781932448) true).map Grid.toRows)
private def box18909_13_gram265_right : Option (Grid 12) := box18909_13_gram265_rightRows.map Grid.ofRows
private theorem box18909_13_gram265_right_eq : splitChild? row18909Orientation.signs box18909_13_gram264_left 0 0 1 9 (110794781932448) true = box18909_13_gram265_right := by decide +kernel

private def box18909_13_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram265_left.bind (run row18909Orientation.signs 32 0x605265916031639561959165619464536152653263916395619464536532639161946453653263903210659321536052905150316390639565936052935143515341503163905491539143919051))).map Grid.toRows)
private def box18909_13_gram266_run0 : Option (Grid 12) := box18909_13_gram266_run0Rows.map Grid.ofRows
private theorem box18909_13_gram266_run0_eq : (box18909_13_gram265_left.bind (run row18909Orientation.signs 32 0x605265916031639561959165619464536152653263916395619464536532639161946453653263903210659321536052905150316390639565936052935143515341503163905491539143919051)) = box18909_13_gram266_run0 := by decide +kernel

private def box18909_13_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram266_run0.bind (run row18909Orientation.signs 7 0x6052659160316395619591656194))).map Grid.toRows)
private def box18909_13_gram266_run32 : Option (Grid 12) := box18909_13_gram266_run32Rows.map Grid.ofRows
private theorem box18909_13_gram266_run32_eq : (box18909_13_gram266_run0.bind (run row18909Orientation.signs 7 0x6052659160316395619591656194)) = box18909_13_gram266_run32 := by decide +kernel

private theorem box18909_13_gram266_run : box18909_13_gram265_left.bind (run row18909Orientation.signs 39 0x605265916031639561959165619464536152653263916395619464536532639161946453653263903210659321536052905150316390639565936052935143515341503163905491539143919051) = box18909_13_gram266_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x605265916031639561959165619464536152653263916395619464536532639161946453653263903210659321536052905150316390639565936052935143515341503163905491539143919051 box18909_13_gram266_run0_eq (box18909_13_gram266_run32_eq)

def box18909_13_gram266 : Tree 12 := .close 39 0x605265916031639561959165619464536152653263916395619464536532639161946453653263903210659321536052905150316390639565936052935143515341503163905491539143919051
private theorem box18909_13_gram266_checked : box18909_13_gram266.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram265_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram266_run (by decide +kernel)

private def box18909_13_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram265_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_13_gram267_run0 : Option (Grid 12) := box18909_13_gram267_run0Rows.map Grid.ofRows
private theorem box18909_13_gram267_run0_eq : (box18909_13_gram265_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_13_gram267_run0 := by decide +kernel

private theorem box18909_13_gram267_run : box18909_13_gram265_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_13_gram267_run0 :=
  box18909_13_gram267_run0_eq

def box18909_13_gram267 : Tree 12 := .close 1 0x9531
private theorem box18909_13_gram267_checked : box18909_13_gram267.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram265_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram267_run (by decide +kernel)

def box18909_13_gram265 : Tree 12 := .split 0 0x0 1 9 (110794781932448) box18909_13_gram266 box18909_13_gram267
private theorem box18909_13_gram265_checked : box18909_13_gram265.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram264_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram265_run box18909_13_gram265_left_eq box18909_13_gram265_right_eq box18909_13_gram266_checked box18909_13_gram267_checked

private theorem box18909_13_gram268_run : box18909_13_gram264_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram264_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram264_right

private def box18909_13_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram264_right 0 0 1 9 (111735222669427) false).map Grid.toRows)
private def box18909_13_gram268_left : Option (Grid 12) := box18909_13_gram268_leftRows.map Grid.ofRows
private theorem box18909_13_gram268_left_eq : splitChild? row18909Orientation.signs box18909_13_gram264_right 0 0 1 9 (111735222669427) false = box18909_13_gram268_left := by decide +kernel

private def box18909_13_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram264_right 0 0 1 9 (111735222669427) true).map Grid.toRows)
private def box18909_13_gram268_right : Option (Grid 12) := box18909_13_gram268_rightRows.map Grid.ofRows
private theorem box18909_13_gram268_right_eq : splitChild? row18909Orientation.signs box18909_13_gram264_right 0 0 1 9 (111735222669427) true = box18909_13_gram268_right := by decide +kernel

private def box18909_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram268_left.bind (run row18909Orientation.signs 10 0x2153321021534351754153416594549143919051))).map Grid.toRows)
private def box18909_13_gram269_run0 : Option (Grid 12) := box18909_13_gram269_run0Rows.map Grid.ofRows
private theorem box18909_13_gram269_run0_eq : (box18909_13_gram268_left.bind (run row18909Orientation.signs 10 0x2153321021534351754153416594549143919051)) = box18909_13_gram269_run0 := by decide +kernel

private theorem box18909_13_gram269_run : box18909_13_gram268_left.bind (run row18909Orientation.signs 10 0x2153321021534351754153416594549143919051) = box18909_13_gram269_run0 :=
  box18909_13_gram269_run0_eq

private def box18909_13_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram269_run0 0 0 3 9 (-95661427252296) false).map Grid.toRows)
private def box18909_13_gram269_left : Option (Grid 12) := box18909_13_gram269_leftRows.map Grid.ofRows
private theorem box18909_13_gram269_left_eq : splitChild? row18909Orientation.signs box18909_13_gram269_run0 0 0 3 9 (-95661427252296) false = box18909_13_gram269_left := by decide +kernel

private def box18909_13_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram269_run0 0 0 3 9 (-95661427252296) true).map Grid.toRows)
private def box18909_13_gram269_right : Option (Grid 12) := box18909_13_gram269_rightRows.map Grid.ofRows
private theorem box18909_13_gram269_right_eq : splitChild? row18909Orientation.signs box18909_13_gram269_run0 0 0 3 9 (-95661427252296) true = box18909_13_gram269_right := by decide +kernel

private def box18909_13_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram269_left.bind (run row18909Orientation.signs 32 0x61946094215361526532645160512130321061946453215361526532639021303210215360525031534154314031723021303210a39763957093539143919031))).map Grid.toRows)
private def box18909_13_gram270_run0 : Option (Grid 12) := box18909_13_gram270_run0Rows.map Grid.ofRows
private theorem box18909_13_gram270_run0_eq : (box18909_13_gram269_left.bind (run row18909Orientation.signs 32 0x61946094215361526532645160512130321061946453215361526532639021303210215360525031534154314031723021303210a39763957093539143919031)) = box18909_13_gram270_run0 := by decide +kernel

private theorem box18909_13_gram270_run : box18909_13_gram269_left.bind (run row18909Orientation.signs 32 0x61946094215361526532645160512130321061946453215361526532639021303210215360525031534154314031723021303210a39763957093539143919031) = box18909_13_gram270_run0 :=
  box18909_13_gram270_run0_eq

private def box18909_13_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram270_run0 0 0 5 9 (116851091298813) false).map Grid.toRows)
private def box18909_13_gram270_left : Option (Grid 12) := box18909_13_gram270_leftRows.map Grid.ofRows
private theorem box18909_13_gram270_left_eq : splitChild? row18909Orientation.signs box18909_13_gram270_run0 0 0 5 9 (116851091298813) false = box18909_13_gram270_left := by decide +kernel

private def box18909_13_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram270_run0 0 0 5 9 (116851091298813) true).map Grid.toRows)
private def box18909_13_gram270_right : Option (Grid 12) := box18909_13_gram270_rightRows.map Grid.ofRows
private theorem box18909_13_gram270_right_eq : splitChild? row18909Orientation.signs box18909_13_gram270_run0 0 0 5 9 (116851091298813) true = box18909_13_gram270_right := by decide +kernel

private def box18909_13_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram270_left.bind (run row18909Orientation.signs 28 0x6530631050626052653260516130321021535062605265326391605163906130321061946453215360526532639150316390539190516051))).map Grid.toRows)
private def box18909_13_gram271_run0 : Option (Grid 12) := box18909_13_gram271_run0Rows.map Grid.ofRows
private theorem box18909_13_gram271_run0_eq : (box18909_13_gram270_left.bind (run row18909Orientation.signs 28 0x6530631050626052653260516130321021535062605265326391605163906130321061946453215360526532639150316390539190516051)) = box18909_13_gram271_run0 := by decide +kernel

private theorem box18909_13_gram271_run : box18909_13_gram270_left.bind (run row18909Orientation.signs 28 0x6530631050626052653260516130321021535062605265326391605163906130321061946453215360526532639150316390539190516051) = box18909_13_gram271_run0 :=
  box18909_13_gram271_run0_eq

def box18909_13_gram271 : Tree 12 := .close 28 0x6530631050626052653260516130321021535062605265326391605163906130321061946453215360526532639150316390539190516051
private theorem box18909_13_gram271_checked : box18909_13_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram270_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram271_run (by decide +kernel)

private def box18909_13_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram270_right.bind (run row18909Orientation.signs 32 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a1605150316390213032105397a195a9732153605275a160515031a3105397a195a975a052653275a16391a271a031639072a5a195a97561947293925375a1a271645160512130321072a5a195a9756194a2937293925321536152653275a16451639021303210a097a395a195a97561947593215361526532645190516051639021303210))).map Grid.toRows)
private def box18909_13_gram272_run0 : Option (Grid 12) := box18909_13_gram272_run0Rows.map Grid.ofRows
private theorem box18909_13_gram272_run0_eq : (box18909_13_gram270_right.bind (run row18909Orientation.signs 32 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a1605150316390213032105397a195a9732153605275a160515031a3105397a195a975a052653275a16391a271a031639072a5a195a97561947293925375a1a271645160512130321072a5a195a9756194a2937293925321536152653275a16451639021303210a097a395a195a97561947593215361526532645190516051639021303210)) = box18909_13_gram272_run0 := by decide +kernel

private def box18909_13_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram272_run0.bind (run row18909Orientation.signs 32 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a1605150316390213032105397a195a9732153605275a160515031a3105397a195a975a052653275a16391a271a031639072a5a195a97561947293925375a1a27164516051))).map Grid.toRows)
private def box18909_13_gram272_run32 : Option (Grid 12) := box18909_13_gram272_run32Rows.map Grid.ofRows
private theorem box18909_13_gram272_run32_eq : (box18909_13_gram272_run0.bind (run row18909Orientation.signs 32 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a1605150316390213032105397a195a9732153605275a160515031a3105397a195a975a052653275a16391a271a031639072a5a195a97561947293925375a1a27164516051)) = box18909_13_gram272_run32 := by decide +kernel

private def box18909_13_gram272_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram272_run32.bind (run row18909Orientation.signs 32 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a160515031))).map Grid.toRows)
private def box18909_13_gram272_run64 : Option (Grid 12) := box18909_13_gram272_run64Rows.map Grid.ofRows
private theorem box18909_13_gram272_run64_eq : (box18909_13_gram272_run32.bind (run row18909Orientation.signs 32 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a160515031)) = box18909_13_gram272_run64 := by decide +kernel

private def box18909_13_gram272_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram272_run64.bind (run row18909Orientation.signs 32 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a69160515031))).map Grid.toRows)
private def box18909_13_gram272_run96 : Option (Grid 12) := box18909_13_gram272_run96Rows.map Grid.ofRows
private theorem box18909_13_gram272_run96_eq : (box18909_13_gram272_run64.bind (run row18909Orientation.signs 32 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a69160515031)) = box18909_13_gram272_run96 := by decide +kernel

private def box18909_13_gram272_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram272_run96.bind (run row18909Orientation.signs 1 0xa061))).map Grid.toRows)
private def box18909_13_gram272_run128 : Option (Grid 12) := box18909_13_gram272_run128Rows.map Grid.ofRows
private theorem box18909_13_gram272_run128_eq : (box18909_13_gram272_run96.bind (run row18909Orientation.signs 1 0xa061)) = box18909_13_gram272_run128 := by decide +kernel

private theorem box18909_13_gram272_run : box18909_13_gram270_right.bind (run row18909Orientation.signs 129 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a1605150316390213032105397a195a9732153605275a160515031a3105397a195a975a052653275a16391a271a031639072a5a195a97561947293925375a1a271645160512130321072a5a195a9756194a2937293925321536152653275a16451639021303210a097a395a195a97561947593215361526532645190516051639021303210) = box18909_13_gram272_run128 :=
  run_from_eq row18909Orientation.signs 32 97 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a1605150316390213032105397a195a9732153605275a160515031a3105397a195a975a052653275a16391a271a031639072a5a195a97561947293925375a1a271645160512130321072a5a195a9756194a2937293925321536152653275a16451639021303210a097a395a195a97561947593215361526532645190516051639021303210 box18909_13_gram272_run0_eq (run_from_eq row18909Orientation.signs 32 65 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a1605150316390213032105397a195a9732153605275a160515031a3105397a195a975a052653275a16391a271a031639072a5a195a97561947293925375a1a27164516051 box18909_13_gram272_run32_eq (run_from_eq row18909Orientation.signs 32 33 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a160515031 box18909_13_gram272_run64_eq (run_from_eq row18909Orientation.signs 32 1 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a69160515031 box18909_13_gram272_run96_eq (box18909_13_gram272_run128_eq))))

def box18909_13_gram272 : Tree 12 := .close 129 0xa061a031a62161a021a0a195a9732153a652a0526052653260a1a031a62161a063502130a620a310321032a5a195a973a25321535062a05260526532a6916051503163906130a310a2103210539721535062a0526052653275a1a2716051a0315031639021303210539772a5a19575937293a953925321536052653275a1605150316390213032105397a195a9732153605275a160515031a3105397a195a975a052653275a16391a271a031639072a5a195a97561947293925375a1a271645160512130321072a5a195a9756194a2937293925321536152653275a16451639021303210a097a395a195a97561947593215361526532645190516051639021303210
private theorem box18909_13_gram272_checked : box18909_13_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram270_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram272_run (by decide +kernel)

def box18909_13_gram270 : Tree 12 := .split 32 0x61946094215361526532645160512130321061946453215361526532639021303210215360525031534154314031723021303210a39763957093539143919031 5 9 (116851091298813) box18909_13_gram271 box18909_13_gram272
private theorem box18909_13_gram270_checked : box18909_13_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram269_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram270_run box18909_13_gram270_left_eq box18909_13_gram270_right_eq box18909_13_gram271_checked box18909_13_gram272_checked

private def box18909_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram269_right.bind (run row18909Orientation.signs 8 0x60525021213032102153903121303210))).map Grid.toRows)
private def box18909_13_gram273_run0 : Option (Grid 12) := box18909_13_gram273_run0Rows.map Grid.ofRows
private theorem box18909_13_gram273_run0_eq : (box18909_13_gram269_right.bind (run row18909Orientation.signs 8 0x60525021213032102153903121303210)) = box18909_13_gram273_run0 := by decide +kernel

private theorem box18909_13_gram273_run : box18909_13_gram269_right.bind (run row18909Orientation.signs 8 0x60525021213032102153903121303210) = box18909_13_gram273_run0 :=
  box18909_13_gram273_run0_eq

private def box18909_13_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram273_run0 0 0 5 9 (116851091298813) false).map Grid.toRows)
private def box18909_13_gram273_left : Option (Grid 12) := box18909_13_gram273_leftRows.map Grid.ofRows
private theorem box18909_13_gram273_left_eq : splitChild? row18909Orientation.signs box18909_13_gram273_run0 0 0 5 9 (116851091298813) false = box18909_13_gram273_left := by decide +kernel

private def box18909_13_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram273_run0 0 0 5 9 (116851091298813) true).map Grid.toRows)
private def box18909_13_gram273_right : Option (Grid 12) := box18909_13_gram273_rightRows.map Grid.ofRows
private theorem box18909_13_gram273_right_eq : splitChild? row18909Orientation.signs box18909_13_gram273_run0 0 0 5 9 (116851091298813) true = box18909_13_gram273_right := by decide +kernel

private def box18909_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram273_left.bind (run row18909Orientation.signs 7 0x6390605250315341639554919051))).map Grid.toRows)
private def box18909_13_gram274_run0 : Option (Grid 12) := box18909_13_gram274_run0Rows.map Grid.ofRows
private theorem box18909_13_gram274_run0_eq : (box18909_13_gram273_left.bind (run row18909Orientation.signs 7 0x6390605250315341639554919051)) = box18909_13_gram274_run0 := by decide +kernel

private theorem box18909_13_gram274_run : box18909_13_gram273_left.bind (run row18909Orientation.signs 7 0x6390605250315341639554919051) = box18909_13_gram274_run0 :=
  box18909_13_gram274_run0_eq

private def box18909_13_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram274_run0 0 0 1 9 (98671445432727) false).map Grid.toRows)
private def box18909_13_gram274_left : Option (Grid 12) := box18909_13_gram274_leftRows.map Grid.ofRows
private theorem box18909_13_gram274_left_eq : splitChild? row18909Orientation.signs box18909_13_gram274_run0 0 0 1 9 (98671445432727) false = box18909_13_gram274_left := by decide +kernel

private def box18909_13_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram274_run0 0 0 1 9 (98671445432727) true).map Grid.toRows)
private def box18909_13_gram274_right : Option (Grid 12) := box18909_13_gram274_rightRows.map Grid.ofRows
private theorem box18909_13_gram274_right_eq : splitChild? row18909Orientation.signs box18909_13_gram274_run0 0 0 1 9 (98671445432727) true = box18909_13_gram274_right := by decide +kernel

private def box18909_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram274_left.bind (run row18909Orientation.signs 32 0x631063956195605265326591639163956195619465326391645160515031321063956194645321536152653263915341639021303210619464532153653254915391439190519031))).map Grid.toRows)
private def box18909_13_gram275_run0 : Option (Grid 12) := box18909_13_gram275_run0Rows.map Grid.ofRows
private theorem box18909_13_gram275_run0_eq : (box18909_13_gram274_left.bind (run row18909Orientation.signs 32 0x631063956195605265326591639163956195619465326391645160515031321063956194645321536152653263915341639021303210619464532153653254915391439190519031)) = box18909_13_gram275_run0 := by decide +kernel

private def box18909_13_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram275_run0.bind (run row18909Orientation.signs 4 0x6310639561956052))).map Grid.toRows)
private def box18909_13_gram275_run32 : Option (Grid 12) := box18909_13_gram275_run32Rows.map Grid.ofRows
private theorem box18909_13_gram275_run32_eq : (box18909_13_gram275_run0.bind (run row18909Orientation.signs 4 0x6310639561956052)) = box18909_13_gram275_run32 := by decide +kernel

private theorem box18909_13_gram275_run : box18909_13_gram274_left.bind (run row18909Orientation.signs 36 0x631063956195605265326591639163956195619465326391645160515031321063956194645321536152653263915341639021303210619464532153653254915391439190519031) = box18909_13_gram275_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x631063956195605265326591639163956195619465326391645160515031321063956194645321536152653263915341639021303210619464532153653254915391439190519031 box18909_13_gram275_run0_eq (box18909_13_gram275_run32_eq)

def box18909_13_gram275 : Tree 12 := .close 36 0x631063956195605265326591639163956195619465326391645160515031321063956194645321536152653263915341639021303210619464532153653254915391439190519031
private theorem box18909_13_gram275_checked : box18909_13_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram274_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram275_run (by decide +kernel)

private def box18909_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram274_right.bind (run row18909Orientation.signs 24 0x605265916031639061956194645361526052653263915031639021303210619464532153653254915391439190519031))).map Grid.toRows)
private def box18909_13_gram276_run0 : Option (Grid 12) := box18909_13_gram276_run0Rows.map Grid.ofRows
private theorem box18909_13_gram276_run0_eq : (box18909_13_gram274_right.bind (run row18909Orientation.signs 24 0x605265916031639061956194645361526052653263915031639021303210619464532153653254915391439190519031)) = box18909_13_gram276_run0 := by decide +kernel

private theorem box18909_13_gram276_run : box18909_13_gram274_right.bind (run row18909Orientation.signs 24 0x605265916031639061956194645361526052653263915031639021303210619464532153653254915391439190519031) = box18909_13_gram276_run0 :=
  box18909_13_gram276_run0_eq

def box18909_13_gram276 : Tree 12 := .close 24 0x605265916031639061956194645361526052653263915031639021303210619464532153653254915391439190519031
private theorem box18909_13_gram276_checked : box18909_13_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram274_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram276_run (by decide +kernel)

def box18909_13_gram274 : Tree 12 := .split 7 0x6390605250315341639554919051 1 9 (98671445432727) box18909_13_gram275 box18909_13_gram276
private theorem box18909_13_gram274_checked : box18909_13_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram273_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram274_run box18909_13_gram274_left_eq box18909_13_gram274_right_eq box18909_13_gram275_checked box18909_13_gram276_checked

private def box18909_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram273_right.bind (run row18909Orientation.signs 8 0x72906395a195a9757593709392539051))).map Grid.toRows)
private def box18909_13_gram277_run0 : Option (Grid 12) := box18909_13_gram277_run0Rows.map Grid.ofRows
private theorem box18909_13_gram277_run0_eq : (box18909_13_gram273_right.bind (run row18909Orientation.signs 8 0x72906395a195a9757593709392539051)) = box18909_13_gram277_run0 := by decide +kernel

private theorem box18909_13_gram277_run : box18909_13_gram273_right.bind (run row18909Orientation.signs 8 0x72906395a195a9757593709392539051) = box18909_13_gram277_run0 :=
  box18909_13_gram277_run0_eq

private def box18909_13_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram277_run0 0 0 1 9 (98671445432727) false).map Grid.toRows)
private def box18909_13_gram277_left : Option (Grid 12) := box18909_13_gram277_leftRows.map Grid.ofRows
private theorem box18909_13_gram277_left_eq : splitChild? row18909Orientation.signs box18909_13_gram277_run0 0 0 1 9 (98671445432727) false = box18909_13_gram277_left := by decide +kernel

private def box18909_13_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram277_run0 0 0 1 9 (98671445432727) true).map Grid.toRows)
private def box18909_13_gram277_right : Option (Grid 12) := box18909_13_gram277_rightRows.map Grid.ofRows
private theorem box18909_13_gram277_right_eq : splitChild? row18909Orientation.signs box18909_13_gram277_run0 0 0 1 9 (98671445432727) true = box18909_13_gram277_right := by decide +kernel

private def box18909_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram277_left.bind (run row18909Orientation.signs 32 0x61526532a691639192616390a1956194645160516194615265326391a971a2716451639021303210a19560526532a971a251503121303210a1956194729364532153615265325341639054914391a97190519031))).map Grid.toRows)
private def box18909_13_gram278_run0 : Option (Grid 12) := box18909_13_gram278_run0Rows.map Grid.ofRows
private theorem box18909_13_gram278_run0_eq : (box18909_13_gram277_left.bind (run row18909Orientation.signs 32 0x61526532a691639192616390a1956194645160516194615265326391a971a2716451639021303210a19560526532a971a251503121303210a1956194729364532153615265325341639054914391a97190519031)) = box18909_13_gram278_run0 := by decide +kernel

private def box18909_13_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram278_run0.bind (run row18909Orientation.signs 10 0x61526532a691639192616390a195619464516051))).map Grid.toRows)
private def box18909_13_gram278_run32 : Option (Grid 12) := box18909_13_gram278_run32Rows.map Grid.ofRows
private theorem box18909_13_gram278_run32_eq : (box18909_13_gram278_run0.bind (run row18909Orientation.signs 10 0x61526532a691639192616390a195619464516051)) = box18909_13_gram278_run32 := by decide +kernel

private theorem box18909_13_gram278_run : box18909_13_gram277_left.bind (run row18909Orientation.signs 42 0x61526532a691639192616390a1956194645160516194615265326391a971a2716451639021303210a19560526532a971a251503121303210a1956194729364532153615265325341639054914391a97190519031) = box18909_13_gram278_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x61526532a691639192616390a1956194645160516194615265326391a971a2716451639021303210a19560526532a971a251503121303210a1956194729364532153615265325341639054914391a97190519031 box18909_13_gram278_run0_eq (box18909_13_gram278_run32_eq)

private def box18909_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram278_run32 0 0 3 9 (-84331571393968) false).map Grid.toRows)
private def box18909_13_gram278_left : Option (Grid 12) := box18909_13_gram278_leftRows.map Grid.ofRows
private theorem box18909_13_gram278_left_eq : splitChild? row18909Orientation.signs box18909_13_gram278_run32 0 0 3 9 (-84331571393968) false = box18909_13_gram278_left := by decide +kernel

private def box18909_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram278_run32 0 0 3 9 (-84331571393968) true).map Grid.toRows)
private def box18909_13_gram278_right : Option (Grid 12) := box18909_13_gram278_rightRows.map Grid.ofRows
private theorem box18909_13_gram278_right_eq : splitChild? row18909Orientation.signs box18909_13_gram278_run32 0 0 3 9 (-84331571393968) true = box18909_13_gram278_right := by decide +kernel

private def box18909_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram278_left.bind (run row18909Orientation.signs 32 0xa071a061706161a07690a61076107093a0526052653260a19051a0315031a621639021305397a195a275759372939253215350626152a0526052653275a1a691a971a27160715341503163903290a397539772a5a195a9757693759372937193709375a176916391439192619031))).map Grid.toRows)
private def box18909_13_gram279_run0 : Option (Grid 12) := box18909_13_gram279_run0Rows.map Grid.ofRows
private theorem box18909_13_gram279_run0_eq : (box18909_13_gram278_left.bind (run row18909Orientation.signs 32 0xa071a061706161a07690a61076107093a0526052653260a19051a0315031a621639021305397a195a275759372939253215350626152a0526052653275a1a691a971a27160715341503163903290a397539772a5a195a9757693759372937193709375a176916391439192619031)) = box18909_13_gram279_run0 := by decide +kernel

private def box18909_13_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram279_run0.bind (run row18909Orientation.signs 23 0xa071a061706161a07690a61076107093a0526052653260a19051a0315031a621639021305397a195a27575937293))).map Grid.toRows)
private def box18909_13_gram279_run32 : Option (Grid 12) := box18909_13_gram279_run32Rows.map Grid.ofRows
private theorem box18909_13_gram279_run32_eq : (box18909_13_gram279_run0.bind (run row18909Orientation.signs 23 0xa071a061706161a07690a61076107093a0526052653260a19051a0315031a621639021305397a195a27575937293)) = box18909_13_gram279_run32 := by decide +kernel

private theorem box18909_13_gram279_run : box18909_13_gram278_left.bind (run row18909Orientation.signs 55 0xa071a061706161a07690a61076107093a0526052653260a19051a0315031a621639021305397a195a275759372939253215350626152a0526052653275a1a691a971a27160715341503163903290a397539772a5a195a9757693759372937193709375a176916391439192619031) = box18909_13_gram279_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0xa071a061706161a07690a61076107093a0526052653260a19051a0315031a621639021305397a195a275759372939253215350626152a0526052653275a1a691a971a27160715341503163903290a397539772a5a195a9757693759372937193709375a176916391439192619031 box18909_13_gram279_run0_eq (box18909_13_gram279_run32_eq)

def box18909_13_gram279 : Tree 12 := .close 55 0xa071a061706161a07690a61076107093a0526052653260a19051a0315031a621639021305397a195a275759372939253215350626152a0526052653275a1a691a971a27160715341503163903290a397539772a5a195a9757693759372937193709375a176916391439192619031
private theorem box18909_13_gram279_checked : box18909_13_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram278_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram279_run (by decide +kernel)

private def box18909_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram278_right.bind (run row18909Orientation.signs 32 0xa0b8b084b062a0526052a26160515031a621b4a05397b2a6b0a6b06250626152a0526052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a195b265729392632153b5626152a052653275a1a691a491a971a471a271403163903290213072a5a495a195a9757593729371937093609321536152653275a163914391a26192619031329021303210))).map Grid.toRows)
private def box18909_13_gram280_run0 : Option (Grid 12) := box18909_13_gram280_run0Rows.map Grid.ofRows
private theorem box18909_13_gram280_run0_eq : (box18909_13_gram278_right.bind (run row18909Orientation.signs 32 0xa0b8b084b062a0526052a26160515031a621b4a05397b2a6b0a6b06250626152a0526052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a195b265729392632153b5626152a052653275a1a691a491a971a471a271403163903290213072a5a495a195a9757593729371937093609321536152653275a163914391a26192619031329021303210)) = box18909_13_gram280_run0 := by decide +kernel

private def box18909_13_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram280_run0.bind (run row18909Orientation.signs 32 0xa0b8b084b062a0526052a26160515031a621b4a05397b2a6b0a6b06250626152a0526052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a195b265729392632153b5626152a052))).map Grid.toRows)
private def box18909_13_gram280_run32 : Option (Grid 12) := box18909_13_gram280_run32Rows.map Grid.ofRows
private theorem box18909_13_gram280_run32_eq : (box18909_13_gram280_run0.bind (run row18909Orientation.signs 32 0xa0b8b084b062a0526052a26160515031a621b4a05397b2a6b0a6b06250626152a0526052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a195b265729392632153b5626152a052)) = box18909_13_gram280_run32 := by decide +kernel

private def box18909_13_gram280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram280_run32.bind (run row18909Orientation.signs 11 0xa0b8b084b062a0526052a26160515031a621b4a05397))).map Grid.toRows)
private def box18909_13_gram280_run64 : Option (Grid 12) := box18909_13_gram280_run64Rows.map Grid.ofRows
private theorem box18909_13_gram280_run64_eq : (box18909_13_gram280_run32.bind (run row18909Orientation.signs 11 0xa0b8b084b062a0526052a26160515031a621b4a05397)) = box18909_13_gram280_run64 := by decide +kernel

private theorem box18909_13_gram280_run : box18909_13_gram278_right.bind (run row18909Orientation.signs 75 0xa0b8b084b062a0526052a26160515031a621b4a05397b2a6b0a6b06250626152a0526052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a195b265729392632153b5626152a052653275a1a691a491a971a471a271403163903290213072a5a495a195a9757593729371937093609321536152653275a163914391a26192619031329021303210) = box18909_13_gram280_run64 :=
  run_from_eq row18909Orientation.signs 32 43 0xa0b8b084b062a0526052a26160515031a621b4a05397b2a6b0a6b06250626152a0526052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a195b265729392632153b5626152a052653275a1a691a491a971a471a271403163903290213072a5a495a195a9757593729371937093609321536152653275a163914391a26192619031329021303210 box18909_13_gram280_run0_eq (run_from_eq row18909Orientation.signs 32 11 0xa0b8b084b062a0526052a26160515031a621b4a05397b2a6b0a6b06250626152a0526052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a195b265729392632153b5626152a052 box18909_13_gram280_run32_eq (box18909_13_gram280_run64_eq))

def box18909_13_gram280 : Tree 12 := .close 75 0xa0b8b084b062a0526052a26160515031a621b4a05397b2a6b0a6b06250626152a0526052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a195b265729392632153b5626152a052653275a1a691a491a971a471a271403163903290213072a5a495a195a9757593729371937093609321536152653275a163914391a26192619031329021303210
private theorem box18909_13_gram280_checked : box18909_13_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram278_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram280_run (by decide +kernel)

def box18909_13_gram278 : Tree 12 := .split 42 0x61526532a691639192616390a1956194645160516194615265326391a971a2716451639021303210a19560526532a971a251503121303210a1956194729364532153615265325341639054914391a97190519031 3 9 (-84331571393968) box18909_13_gram279 box18909_13_gram280
private theorem box18909_13_gram278_checked : box18909_13_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram277_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram278_run box18909_13_gram278_left_eq box18909_13_gram278_right_eq box18909_13_gram279_checked box18909_13_gram280_checked

private def box18909_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram277_right.bind (run row18909Orientation.signs 32 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a26150619051605132906350613021303210a195b26592632153b562506260526532a6916391a971605163906194609464536152605265326391a27150314031639021303210a495a195619472936453215360526532a971a4714351a25153415031639021303210a097a195a97571947593709375a1549153914391905198319031))).map Grid.toRows)
private def box18909_13_gram281_run0 : Option (Grid 12) := box18909_13_gram281_run0Rows.map Grid.ofRows
private theorem box18909_13_gram281_run0_eq : (box18909_13_gram277_right.bind (run row18909Orientation.signs 32 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a26150619051605132906350613021303210a195b26592632153b562506260526532a6916391a971605163906194609464536152605265326391a27150314031639021303210a495a195619472936453215360526532a971a4714351a25153415031639021303210a097a195a97571947593709375a1549153914391905198319031)) = box18909_13_gram281_run0 := by decide +kernel

private def box18909_13_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram281_run0.bind (run row18909Orientation.signs 32 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a26150619051605132906350613021303210a195b26592632153b562506260526532a6916391a971605163906194609464536152605265326391a271503140316390))).map Grid.toRows)
private def box18909_13_gram281_run32 : Option (Grid 12) := box18909_13_gram281_run32Rows.map Grid.ofRows
private theorem box18909_13_gram281_run32_eq : (box18909_13_gram281_run0.bind (run row18909Orientation.signs 32 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a26150619051605132906350613021303210a195b26592632153b562506260526532a6916391a971605163906194609464536152605265326391a271503140316390)) = box18909_13_gram281_run32 := by decide +kernel

private def box18909_13_gram281_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram281_run32.bind (run row18909Orientation.signs 15 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a261))).map Grid.toRows)
private def box18909_13_gram281_run64 : Option (Grid 12) := box18909_13_gram281_run64Rows.map Grid.ofRows
private theorem box18909_13_gram281_run64_eq : (box18909_13_gram281_run32.bind (run row18909Orientation.signs 15 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a261)) = box18909_13_gram281_run64 := by decide +kernel

private theorem box18909_13_gram281_run : box18909_13_gram277_right.bind (run row18909Orientation.signs 79 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a26150619051605132906350613021303210a195b26592632153b562506260526532a6916391a971605163906194609464536152605265326391a27150314031639021303210a495a195619472936453215360526532a971a4714351a25153415031639021303210a097a195a97571947593709375a1549153914391905198319031) = box18909_13_gram281_run64 :=
  run_from_eq row18909Orientation.signs 32 47 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a26150619051605132906350613021303210a195b26592632153b562506260526532a6916391a971605163906194609464536152605265326391a27150314031639021303210a495a195619472936453215360526532a971a4714351a25153415031639021303210a097a195a97571947593709375a1549153914391905198319031 box18909_13_gram281_run0_eq (run_from_eq row18909Orientation.signs 32 15 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a26150619051605132906350613021303210a195b26592632153b562506260526532a6916391a971605163906194609464536152605265326391a271503140316390 box18909_13_gram281_run32_eq (box18909_13_gram281_run64_eq))

def box18909_13_gram281 : Tree 12 := .close 79 0xb096b084b4a0b980a4509840b065b562b0625062a05260526532a071a26150619051605132906350613021303210a195b26592632153b562506260526532a6916391a971605163906194609464536152605265326391a27150314031639021303210a495a195619472936453215360526532a971a4714351a25153415031639021303210a097a195a97571947593709375a1549153914391905198319031
private theorem box18909_13_gram281_checked : box18909_13_gram281.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram277_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram281_run (by decide +kernel)

def box18909_13_gram277 : Tree 12 := .split 8 0x72906395a195a9757593709392539051 1 9 (98671445432727) box18909_13_gram278 box18909_13_gram281
private theorem box18909_13_gram277_checked : box18909_13_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram273_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram277_run box18909_13_gram277_left_eq box18909_13_gram277_right_eq box18909_13_gram278_checked box18909_13_gram281_checked

def box18909_13_gram273 : Tree 12 := .split 8 0x60525021213032102153903121303210 5 9 (116851091298813) box18909_13_gram274 box18909_13_gram277
private theorem box18909_13_gram273_checked : box18909_13_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram269_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram273_run box18909_13_gram273_left_eq box18909_13_gram273_right_eq box18909_13_gram274_checked box18909_13_gram277_checked

def box18909_13_gram269 : Tree 12 := .split 10 0x2153321021534351754153416594549143919051 3 9 (-95661427252296) box18909_13_gram270 box18909_13_gram273
private theorem box18909_13_gram269_checked : box18909_13_gram269.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram268_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram269_run box18909_13_gram269_left_eq box18909_13_gram269_right_eq box18909_13_gram270_checked box18909_13_gram273_checked

private def box18909_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram268_right.bind (run row18909Orientation.signs 32 0x76307610631061946094917470936453615260526532749190519031503140316390321063959174215360526532749153914391935143519051903150316390213032106395719491742153659274915491539193519251905195319031))).map Grid.toRows)
private def box18909_13_gram282_run0 : Option (Grid 12) := box18909_13_gram282_run0Rows.map Grid.ofRows
private theorem box18909_13_gram282_run0_eq : (box18909_13_gram268_right.bind (run row18909Orientation.signs 32 0x76307610631061946094917470936453615260526532749190519031503140316390321063959174215360526532749153914391935143519051903150316390213032106395719491742153659274915491539193519251905195319031)) = box18909_13_gram282_run0 := by decide +kernel

private def box18909_13_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram282_run0.bind (run row18909Orientation.signs 15 0x763076106310619460949174709364536152605265327491905190315031))).map Grid.toRows)
private def box18909_13_gram282_run32 : Option (Grid 12) := box18909_13_gram282_run32Rows.map Grid.ofRows
private theorem box18909_13_gram282_run32_eq : (box18909_13_gram282_run0.bind (run row18909Orientation.signs 15 0x763076106310619460949174709364536152605265327491905190315031)) = box18909_13_gram282_run32 := by decide +kernel

private theorem box18909_13_gram282_run : box18909_13_gram268_right.bind (run row18909Orientation.signs 47 0x76307610631061946094917470936453615260526532749190519031503140316390321063959174215360526532749153914391935143519051903150316390213032106395719491742153659274915491539193519251905195319031) = box18909_13_gram282_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x76307610631061946094917470936453615260526532749190519031503140316390321063959174215360526532749153914391935143519051903150316390213032106395719491742153659274915491539193519251905195319031 box18909_13_gram282_run0_eq (box18909_13_gram282_run32_eq)

def box18909_13_gram282 : Tree 12 := .close 47 0x76307610631061946094917470936453615260526532749190519031503140316390321063959174215360526532749153914391935143519051903150316390213032106395719491742153659274915491539193519251905195319031
private theorem box18909_13_gram282_checked : box18909_13_gram282.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram268_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram282_run (by decide +kernel)

def box18909_13_gram268 : Tree 12 := .split 0 0x0 1 9 (111735222669427) box18909_13_gram269 box18909_13_gram282
private theorem box18909_13_gram268_checked : box18909_13_gram268.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram264_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram268_run box18909_13_gram268_left_eq box18909_13_gram268_right_eq box18909_13_gram269_checked box18909_13_gram282_checked

def box18909_13_gram264 : Tree 12 := .split 0 0x0 5 9 (101132797984009) box18909_13_gram265 box18909_13_gram268
theorem box18909_13_gram264_checked : box18909_13_gram264.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram263_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram264_run box18909_13_gram264_left_eq box18909_13_gram264_right_eq box18909_13_gram265_checked box18909_13_gram268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
