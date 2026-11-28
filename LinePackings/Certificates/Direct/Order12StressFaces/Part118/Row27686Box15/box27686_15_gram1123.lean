module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1107_right.bind (run row27686Orientation.signs 13 0xa653765363525371a9745273637275a154a1a471a32121303210))).map Grid.toRows)
private def box27686_15_gram1123_run0 : Option (Grid 12) := box27686_15_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1123_run0_eq : (box27686_15_gram1107_right.bind (run row27686Orientation.signs 13 0xa653765363525371a9745273637275a154a1a471a32121303210)) = box27686_15_gram1123_run0 := by decide +kernel

private theorem box27686_15_gram1123_run : box27686_15_gram1107_right.bind (run row27686Orientation.signs 13 0xa653765363525371a9745273637275a154a1a471a32121303210) = box27686_15_gram1123_run0 :=
  box27686_15_gram1123_run0_eq

private def box27686_15_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1123_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram1123_left : Option (Grid 12) := box27686_15_gram1123_leftRows.map Grid.ofRows
private theorem box27686_15_gram1123_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1123_run0 0 0 3 7 (51371721832347) false = box27686_15_gram1123_left := by decide +kernel

private def box27686_15_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1123_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram1123_right : Option (Grid 12) := box27686_15_gram1123_rightRows.map Grid.ofRows
private theorem box27686_15_gram1123_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1123_run0 0 0 3 7 (51371721832347) true = box27686_15_gram1123_right := by decide +kernel

private def box27686_15_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1123_left.bind (run row27686Orientation.signs 19 0x645161a5a62161a5a6212130321061a521303210217397402130321043a7a2732173a3717031))).map Grid.toRows)
private def box27686_15_gram1124_run0 : Option (Grid 12) := box27686_15_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1124_run0_eq : (box27686_15_gram1123_left.bind (run row27686Orientation.signs 19 0x645161a5a62161a5a6212130321061a521303210217397402130321043a7a2732173a3717031)) = box27686_15_gram1124_run0 := by decide +kernel

private theorem box27686_15_gram1124_run : box27686_15_gram1123_left.bind (run row27686Orientation.signs 19 0x645161a5a62161a5a6212130321061a521303210217397402130321043a7a2732173a3717031) = box27686_15_gram1124_run0 :=
  box27686_15_gram1124_run0_eq

private def box27686_15_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1124_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1124_left : Option (Grid 12) := box27686_15_gram1124_leftRows.map Grid.ofRows
private theorem box27686_15_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1124_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1124_left := by decide +kernel

private def box27686_15_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1124_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1124_right : Option (Grid 12) := box27686_15_gram1124_rightRows.map Grid.ofRows
private theorem box27686_15_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1124_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1124_right := by decide +kernel

private def box27686_15_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1124_left.bind (run row27686Orientation.signs 32 0x649090a3a94090a396719731a940914090a36052a051503164935273507397539543967154716371537197317621a9406175957475a382735371403187a375a3a0739143a0726471a3715371437170317621))).map Grid.toRows)
private def box27686_15_gram1125_run0 : Option (Grid 12) := box27686_15_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1125_run0_eq : (box27686_15_gram1124_left.bind (run row27686Orientation.signs 32 0x649090a3a94090a396719731a940914090a36052a051503164935273507397539543967154716371537197317621a9406175957475a382735371403187a375a3a0739143a0726471a3715371437170317621)) = box27686_15_gram1125_run0 := by decide +kernel

private def box27686_15_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1125_run0.bind (run row27686Orientation.signs 9 0x649090a3a94090a396719731a940914090a3))).map Grid.toRows)
private def box27686_15_gram1125_run32 : Option (Grid 12) := box27686_15_gram1125_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1125_run32_eq : (box27686_15_gram1125_run0.bind (run row27686Orientation.signs 9 0x649090a3a94090a396719731a940914090a3)) = box27686_15_gram1125_run32 := by decide +kernel

private theorem box27686_15_gram1125_run : box27686_15_gram1124_left.bind (run row27686Orientation.signs 41 0x649090a3a94090a396719731a940914090a36052a051503164935273507397539543967154716371537197317621a9406175957475a382735371403187a375a3a0739143a0726471a3715371437170317621) = box27686_15_gram1125_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x649090a3a94090a396719731a940914090a36052a051503164935273507397539543967154716371537197317621a9406175957475a382735371403187a375a3a0739143a0726471a3715371437170317621 box27686_15_gram1125_run0_eq (box27686_15_gram1125_run32_eq)

private def box27686_15_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1125_run32 0 0 1 10 (148809928818154) false).map Grid.toRows)
private def box27686_15_gram1125_left : Option (Grid 12) := box27686_15_gram1125_leftRows.map Grid.ofRows
private theorem box27686_15_gram1125_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1125_run32 0 0 1 10 (148809928818154) false = box27686_15_gram1125_left := by decide +kernel

private def box27686_15_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1125_run32 0 0 1 10 (148809928818154) true).map Grid.toRows)
private def box27686_15_gram1125_right : Option (Grid 12) := box27686_15_gram1125_rightRows.map Grid.ofRows
private theorem box27686_15_gram1125_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1125_run32 0 0 1 10 (148809928818154) true = box27686_15_gram1125_right := by decide +kernel

private def box27686_15_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1125_left.bind (run row27686Orientation.signs 6 0x5471617587a175a182a1a471))).map Grid.toRows)
private def box27686_15_gram1126_run0 : Option (Grid 12) := box27686_15_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1126_run0_eq : (box27686_15_gram1125_left.bind (run row27686Orientation.signs 6 0x5471617587a175a182a1a471)) = box27686_15_gram1126_run0 := by decide +kernel

private theorem box27686_15_gram1126_run : box27686_15_gram1125_left.bind (run row27686Orientation.signs 6 0x5471617587a175a182a1a471) = box27686_15_gram1126_run0 :=
  box27686_15_gram1126_run0_eq

private def box27686_15_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1126_run0 0 0 3 7 (45395889195361) false).map Grid.toRows)
private def box27686_15_gram1126_left : Option (Grid 12) := box27686_15_gram1126_leftRows.map Grid.ofRows
private theorem box27686_15_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1126_run0 0 0 3 7 (45395889195361) false = box27686_15_gram1126_left := by decide +kernel

private def box27686_15_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1126_run0 0 0 3 7 (45395889195361) true).map Grid.toRows)
private def box27686_15_gram1126_right : Option (Grid 12) := box27686_15_gram1126_rightRows.map Grid.ofRows
private theorem box27686_15_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1126_run0 0 0 3 7 (45395889195361) true = box27686_15_gram1126_right := by decide +kernel

private def box27686_15_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1126_left.bind (run row27686Orientation.signs 31 0x81b6b1766175b193b783b162763263b9b39898b6b296985396718671762192a0213032106175b79487a375a385732173975395439143a371537143719731))).map Grid.toRows)
private def box27686_15_gram1127_run0 : Option (Grid 12) := box27686_15_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1127_run0_eq : (box27686_15_gram1126_left.bind (run row27686Orientation.signs 31 0x81b6b1766175b193b783b162763263b9b39898b6b296985396718671762192a0213032106175b79487a375a385732173975395439143a371537143719731)) = box27686_15_gram1127_run0 := by decide +kernel

private theorem box27686_15_gram1127_run : box27686_15_gram1126_left.bind (run row27686Orientation.signs 31 0x81b6b1766175b193b783b162763263b9b39898b6b296985396718671762192a0213032106175b79487a375a385732173975395439143a371537143719731) = box27686_15_gram1127_run0 :=
  box27686_15_gram1127_run0_eq

def box27686_15_gram1127 : Tree 12 := .close 31 0x81b6b1766175b193b783b162763263b9b39898b6b296985396718671762192a0213032106175b79487a375a385732173975395439143a371537143719731
private theorem box27686_15_gram1127_checked : box27686_15_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1126_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1127_run (by decide +kernel)

private def box27686_15_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1126_right.bind (run row27686Orientation.signs 32 0x7032326163b996b8b39898b661a598a2967182619731a6218621762192a032a0a940914086b998b661a590a3a2738273817321739853a37282a19671a05197314031a6218621762132a0a940914087a390a38573a27382732173a073507395439143a072a371537143717031))).map Grid.toRows)
private def box27686_15_gram1128_run0 : Option (Grid 12) := box27686_15_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1128_run0_eq : (box27686_15_gram1126_right.bind (run row27686Orientation.signs 32 0x7032326163b996b8b39898b661a598a2967182619731a6218621762192a032a0a940914086b998b661a590a3a2738273817321739853a37282a19671a05197314031a6218621762132a0a940914087a390a38573a27382732173a073507395439143a072a371537143717031)) = box27686_15_gram1128_run0 := by decide +kernel

private def box27686_15_gram1128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1128_run0.bind (run row27686Orientation.signs 22 0x7032326163b996b8b39898b661a598a2967182619731a6218621762192a032a0a940914086b998b661a590a3))).map Grid.toRows)
private def box27686_15_gram1128_run32 : Option (Grid 12) := box27686_15_gram1128_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1128_run32_eq : (box27686_15_gram1128_run0.bind (run row27686Orientation.signs 22 0x7032326163b996b8b39898b661a598a2967182619731a6218621762192a032a0a940914086b998b661a590a3)) = box27686_15_gram1128_run32 := by decide +kernel

private theorem box27686_15_gram1128_run : box27686_15_gram1126_right.bind (run row27686Orientation.signs 54 0x7032326163b996b8b39898b661a598a2967182619731a6218621762192a032a0a940914086b998b661a590a3a2738273817321739853a37282a19671a05197314031a6218621762132a0a940914087a390a38573a27382732173a073507395439143a072a371537143717031) = box27686_15_gram1128_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x7032326163b996b8b39898b661a598a2967182619731a6218621762192a032a0a940914086b998b661a590a3a2738273817321739853a37282a19671a05197314031a6218621762132a0a940914087a390a38573a27382732173a073507395439143a072a371537143717031 box27686_15_gram1128_run0_eq (box27686_15_gram1128_run32_eq)

def box27686_15_gram1128 : Tree 12 := .close 54 0x7032326163b996b8b39898b661a598a2967182619731a6218621762192a032a0a940914086b998b661a590a3a2738273817321739853a37282a19671a05197314031a6218621762132a0a940914087a390a38573a27382732173a073507395439143a072a371537143717031
private theorem box27686_15_gram1128_checked : box27686_15_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1126_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1128_run (by decide +kernel)

def box27686_15_gram1126 : Tree 12 := .split 6 0x5471617587a175a182a1a471 3 7 (45395889195361) box27686_15_gram1127 box27686_15_gram1128
private theorem box27686_15_gram1126_checked : box27686_15_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1125_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1126_run box27686_15_gram1126_left_eq box27686_15_gram1126_right_eq box27686_15_gram1127_checked box27686_15_gram1128_checked

private def box27686_15_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1125_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b1939753a653b7929562b162a63276328621964086b963b9b39898b6b29661758273527386217621602192a032a06490a940984096402130321084a721a76475617587a375a390a380a3a27387a154a182a1a371a031))).map Grid.toRows)
private def box27686_15_gram1129_run0 : Option (Grid 12) := box27686_15_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1129_run0_eq : (box27686_15_gram1125_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b1939753a653b7929562b162a63276328621964086b963b9b39898b6b29661758273527386217621602192a032a06490a940984096402130321084a721a76475617587a375a390a380a3a27387a154a182a1a371a031)) = box27686_15_gram1129_run0 := by decide +kernel

private def box27686_15_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1129_run0.bind (run row27686Orientation.signs 15 0x81b6b17661a5b794b1939753a653b7929562b162a63276328621964086b9))).map Grid.toRows)
private def box27686_15_gram1129_run32 : Option (Grid 12) := box27686_15_gram1129_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1129_run32_eq : (box27686_15_gram1129_run0.bind (run row27686Orientation.signs 15 0x81b6b17661a5b794b1939753a653b7929562b162a63276328621964086b9)) = box27686_15_gram1129_run32 := by decide +kernel

private theorem box27686_15_gram1129_run : box27686_15_gram1125_right.bind (run row27686Orientation.signs 47 0x81b6b17661a5b794b1939753a653b7929562b162a63276328621964086b963b9b39898b6b29661758273527386217621602192a032a06490a940984096402130321084a721a76475617587a375a390a380a3a27387a154a182a1a371a031) = box27686_15_gram1129_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x81b6b17661a5b794b1939753a653b7929562b162a63276328621964086b963b9b39898b6b29661758273527386217621602192a032a06490a940984096402130321084a721a76475617587a375a390a380a3a27387a154a182a1a371a031 box27686_15_gram1129_run0_eq (box27686_15_gram1129_run32_eq)

def box27686_15_gram1129 : Tree 12 := .close 47 0x81b6b17661a5b794b1939753a653b7929562b162a63276328621964086b963b9b39898b6b29661758273527386217621602192a032a06490a940984096402130321084a721a76475617587a375a390a380a3a27387a154a182a1a371a031
private theorem box27686_15_gram1129_checked : box27686_15_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1125_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1129_run (by decide +kernel)

def box27686_15_gram1125 : Tree 12 := .split 41 0x649090a3a94090a396719731a940914090a36052a051503164935273507397539543967154716371537197317621a9406175957475a382735371403187a375a3a0739143a0726471a3715371437170317621 1 10 (148809928818154) box27686_15_gram1126 box27686_15_gram1129
private theorem box27686_15_gram1125_checked : box27686_15_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1124_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1125_run box27686_15_gram1125_left_eq box27686_15_gram1125_right_eq box27686_15_gram1126_checked box27686_15_gram1129_checked

private def box27686_15_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1124_right.bind (run row27686Orientation.signs 32 0x81b6b176b193b78186719140b39898b696756175b794957475a39853975395439143b16254a19671867153719731403176212130321043a761759574a17487a375a3217391438571a4715471a371537143717621))).map Grid.toRows)
private def box27686_15_gram1130_run0 : Option (Grid 12) := box27686_15_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1130_run0_eq : (box27686_15_gram1124_right.bind (run row27686Orientation.signs 32 0x81b6b176b193b78186719140b39898b696756175b794957475a39853975395439143b16254a19671867153719731403176212130321043a761759574a17487a375a3217391438571a4715471a371537143717621)) = box27686_15_gram1130_run0 := by decide +kernel

private def box27686_15_gram1130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1130_run0.bind (run row27686Orientation.signs 10 0x81b6b176b193b78186719140b39898b696756175))).map Grid.toRows)
private def box27686_15_gram1130_run32 : Option (Grid 12) := box27686_15_gram1130_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1130_run32_eq : (box27686_15_gram1130_run0.bind (run row27686Orientation.signs 10 0x81b6b176b193b78186719140b39898b696756175)) = box27686_15_gram1130_run32 := by decide +kernel

private theorem box27686_15_gram1130_run : box27686_15_gram1124_right.bind (run row27686Orientation.signs 42 0x81b6b176b193b78186719140b39898b696756175b794957475a39853975395439143b16254a19671867153719731403176212130321043a761759574a17487a375a3217391438571a4715471a371537143717621) = box27686_15_gram1130_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81b6b176b193b78186719140b39898b696756175b794957475a39853975395439143b16254a19671867153719731403176212130321043a761759574a17487a375a3217391438571a4715471a371537143717621 box27686_15_gram1130_run0_eq (box27686_15_gram1130_run32_eq)

def box27686_15_gram1130 : Tree 12 := .close 42 0x81b6b176b193b78186719140b39898b696756175b794957475a39853975395439143b16254a19671867153719731403176212130321043a761759574a17487a375a3217391438571a4715471a371537143717621
private theorem box27686_15_gram1130_checked : box27686_15_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1124_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1130_run (by decide +kernel)

def box27686_15_gram1124 : Tree 12 := .split 19 0x645161a5a62161a5a6212130321061a521303210217397402130321043a7a2732173a3717031 1 7 (-33254500174424) box27686_15_gram1125 box27686_15_gram1130
private theorem box27686_15_gram1124_checked : box27686_15_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1123_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1124_run box27686_15_gram1124_left_eq box27686_15_gram1124_right_eq box27686_15_gram1125_checked box27686_15_gram1130_checked

private def box27686_15_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1123_right.bind (run row27686Orientation.signs 23 0x61a5a62161a5a62161a5a62197402130321061a5a2732130321021303210213032102130321043a72173a3717031))).map Grid.toRows)
private def box27686_15_gram1131_run0 : Option (Grid 12) := box27686_15_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1131_run0_eq : (box27686_15_gram1123_right.bind (run row27686Orientation.signs 23 0x61a5a62161a5a62161a5a62197402130321061a5a2732130321021303210213032102130321043a72173a3717031)) = box27686_15_gram1131_run0 := by decide +kernel

private theorem box27686_15_gram1131_run : box27686_15_gram1123_right.bind (run row27686Orientation.signs 23 0x61a5a62161a5a62161a5a62197402130321061a5a2732130321021303210213032102130321043a72173a3717031) = box27686_15_gram1131_run0 :=
  box27686_15_gram1131_run0_eq

private def box27686_15_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1131_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1131_left : Option (Grid 12) := box27686_15_gram1131_leftRows.map Grid.ofRows
private theorem box27686_15_gram1131_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1131_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1131_left := by decide +kernel

private def box27686_15_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1131_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1131_right : Option (Grid 12) := box27686_15_gram1131_rightRows.map Grid.ofRows
private theorem box27686_15_gram1131_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1131_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1131_right := by decide +kernel

private def box27686_15_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1131_left.bind (run row27686Orientation.signs 21 0x76216175a372762121a7a273217332a0a273a073a37232a0a940a273403132a0a073a072a37143717031))).map Grid.toRows)
private def box27686_15_gram1132_run0 : Option (Grid 12) := box27686_15_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1132_run0_eq : (box27686_15_gram1131_left.bind (run row27686Orientation.signs 21 0x76216175a372762121a7a273217332a0a273a073a37232a0a940a273403132a0a073a072a37143717031)) = box27686_15_gram1132_run0 := by decide +kernel

private theorem box27686_15_gram1132_run : box27686_15_gram1131_left.bind (run row27686Orientation.signs 21 0x76216175a372762121a7a273217332a0a273a073a37232a0a940a273403132a0a073a072a37143717031) = box27686_15_gram1132_run0 :=
  box27686_15_gram1132_run0_eq

private def box27686_15_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1132_run0 0 0 1 10 (148809928818154) false).map Grid.toRows)
private def box27686_15_gram1132_left : Option (Grid 12) := box27686_15_gram1132_leftRows.map Grid.ofRows
private theorem box27686_15_gram1132_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1132_run0 0 0 1 10 (148809928818154) false = box27686_15_gram1132_left := by decide +kernel

private def box27686_15_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1132_run0 0 0 1 10 (148809928818154) true).map Grid.toRows)
private def box27686_15_gram1132_right : Option (Grid 12) := box27686_15_gram1132_rightRows.map Grid.ofRows
private theorem box27686_15_gram1132_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1132_run0 0 0 1 10 (148809928818154) true = box27686_15_gram1132_right := by decide +kernel

private def box27686_15_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1132_left.bind (run row27686Orientation.signs 29 0x705121735073a37232a0a94087a390a3a273a372a051705132a0a940a2735073a372a051705150737051503132a05371a051507387a175a1a471))).map Grid.toRows)
private def box27686_15_gram1133_run0 : Option (Grid 12) := box27686_15_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1133_run0_eq : (box27686_15_gram1132_left.bind (run row27686Orientation.signs 29 0x705121735073a37232a0a94087a390a3a273a372a051705132a0a940a2735073a372a051705150737051503132a05371a051507387a175a1a471)) = box27686_15_gram1133_run0 := by decide +kernel

private theorem box27686_15_gram1133_run : box27686_15_gram1132_left.bind (run row27686Orientation.signs 29 0x705121735073a37232a0a94087a390a3a273a372a051705132a0a940a2735073a372a051705150737051503132a05371a051507387a175a1a471) = box27686_15_gram1133_run0 :=
  box27686_15_gram1133_run0_eq

private def box27686_15_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1133_run0 0 0 3 7 (57347554469333) false).map Grid.toRows)
private def box27686_15_gram1133_left : Option (Grid 12) := box27686_15_gram1133_leftRows.map Grid.ofRows
private theorem box27686_15_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1133_run0 0 0 3 7 (57347554469333) false = box27686_15_gram1133_left := by decide +kernel

private def box27686_15_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1133_run0 0 0 3 7 (57347554469333) true).map Grid.toRows)
private def box27686_15_gram1133_right : Option (Grid 12) := box27686_15_gram1133_rightRows.map Grid.ofRows
private theorem box27686_15_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1133_run0 0 0 3 7 (57347554469333) true = box27686_15_gram1133_right := by decide +kernel

private def box27686_15_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1133_left.bind (run row27686Orientation.signs 32 0xb176b7856175b79487a376a385a375a3b193b5738573a6539143b792a382a372b562a6327632b281637182619731762192a032a0a940914086b963b9b39843a798b6b29661a582a390a3a2738273527381732173a073a372b16296718671705197314031a621762192a032a0a9409840914084a76175b79487a390a380a3b193a2732173a073807350739143a072a3715371437170317621))).map Grid.toRows)
private def box27686_15_gram1134_run0 : Option (Grid 12) := box27686_15_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1134_run0_eq : (box27686_15_gram1133_left.bind (run row27686Orientation.signs 32 0xb176b7856175b79487a376a385a375a3b193b5738573a6539143b792a382a372b562a6327632b281637182619731762192a032a0a940914086b963b9b39843a798b6b29661a582a390a3a2738273527381732173a073a372b16296718671705197314031a621762192a032a0a9409840914084a76175b79487a390a380a3b193a2732173a073807350739143a072a3715371437170317621)) = box27686_15_gram1134_run0 := by decide +kernel

private def box27686_15_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1134_run0.bind (run row27686Orientation.signs 32 0xb176b7856175b79487a376a385a375a3b193b5738573a6539143b792a382a372b562a6327632b281637182619731762192a032a0a940914086b963b9b39843a798b6b29661a582a390a3a2738273527381732173a073a372))).map Grid.toRows)
private def box27686_15_gram1134_run32 : Option (Grid 12) := box27686_15_gram1134_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1134_run32_eq : (box27686_15_gram1134_run0.bind (run row27686Orientation.signs 32 0xb176b7856175b79487a376a385a375a3b193b5738573a6539143b792a382a372b562a6327632b281637182619731762192a032a0a940914086b963b9b39843a798b6b29661a582a390a3a2738273527381732173a073a372)) = box27686_15_gram1134_run32 := by decide +kernel

private def box27686_15_gram1134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1134_run32.bind (run row27686Orientation.signs 12 0xb176b7856175b79487a376a385a375a3b193b5738573a653))).map Grid.toRows)
private def box27686_15_gram1134_run64 : Option (Grid 12) := box27686_15_gram1134_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1134_run64_eq : (box27686_15_gram1134_run32.bind (run row27686Orientation.signs 12 0xb176b7856175b79487a376a385a375a3b193b5738573a653)) = box27686_15_gram1134_run64 := by decide +kernel

private theorem box27686_15_gram1134_run : box27686_15_gram1133_left.bind (run row27686Orientation.signs 76 0xb176b7856175b79487a376a385a375a3b193b5738573a6539143b792a382a372b562a6327632b281637182619731762192a032a0a940914086b963b9b39843a798b6b29661a582a390a3a2738273527381732173a073a372b16296718671705197314031a621762192a032a0a9409840914084a76175b79487a390a380a3b193a2732173a073807350739143a072a3715371437170317621) = box27686_15_gram1134_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb176b7856175b79487a376a385a375a3b193b5738573a6539143b792a382a372b562a6327632b281637182619731762192a032a0a940914086b963b9b39843a798b6b29661a582a390a3a2738273527381732173a073a372b16296718671705197314031a621762192a032a0a9409840914084a76175b79487a390a380a3b193a2732173a073807350739143a072a3715371437170317621 box27686_15_gram1134_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb176b7856175b79487a376a385a375a3b193b5738573a6539143b792a382a372b562a6327632b281637182619731762192a032a0a940914086b963b9b39843a798b6b29661a582a390a3a2738273527381732173a073a372 box27686_15_gram1134_run32_eq (box27686_15_gram1134_run64_eq))

def box27686_15_gram1134 : Tree 12 := .close 76 0xb176b7856175b79487a376a385a375a3b193b5738573a6539143b792a382a372b562a6327632b281637182619731762192a032a0a940914086b963b9b39843a798b6b29661a582a390a3a2738273527381732173a073a372b16296718671705197314031a621762192a032a0a9409840914084a76175b79487a390a380a3b193a2732173a073807350739143a072a3715371437170317621
private theorem box27686_15_gram1134_checked : box27686_15_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1133_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1134_run (by decide +kernel)

private def box27686_15_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1133_right.bind (run row27686Orientation.signs 17 0x96b898b69671973186217621984084a7617587a382a380a3a273827321739143a372))).map Grid.toRows)
private def box27686_15_gram1135_run0 : Option (Grid 12) := box27686_15_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1135_run0_eq : (box27686_15_gram1133_right.bind (run row27686Orientation.signs 17 0x96b898b69671973186217621984084a7617587a382a380a3a273827321739143a372)) = box27686_15_gram1135_run0 := by decide +kernel

private theorem box27686_15_gram1135_run : box27686_15_gram1133_right.bind (run row27686Orientation.signs 17 0x96b898b69671973186217621984084a7617587a382a380a3a273827321739143a372) = box27686_15_gram1135_run0 :=
  box27686_15_gram1135_run0_eq

def box27686_15_gram1135 : Tree 12 := .close 17 0x96b898b69671973186217621984084a7617587a382a380a3a273827321739143a372
private theorem box27686_15_gram1135_checked : box27686_15_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1133_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1135_run (by decide +kernel)

def box27686_15_gram1133 : Tree 12 := .split 29 0x705121735073a37232a0a94087a390a3a273a372a051705132a0a940a2735073a372a051705150737051503132a05371a051507387a175a1a471 3 7 (57347554469333) box27686_15_gram1134 box27686_15_gram1135
private theorem box27686_15_gram1133_checked : box27686_15_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1132_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1133_run box27686_15_gram1133_left_eq box27686_15_gram1133_right_eq box27686_15_gram1134_checked box27686_15_gram1135_checked

private def box27686_15_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1132_right.bind (run row27686Orientation.signs 32 0x96b898b6867587a396a385a375a38573a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031))).map Grid.toRows)
private def box27686_15_gram1136_run0 : Option (Grid 12) := box27686_15_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1136_run0_eq : (box27686_15_gram1132_right.bind (run row27686Orientation.signs 32 0x96b898b6867587a396a385a375a38573a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031)) = box27686_15_gram1136_run0 := by decide +kernel

private def box27686_15_gram1136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1136_run0.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_15_gram1136_run32 : Option (Grid 12) := box27686_15_gram1136_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1136_run32_eq : (box27686_15_gram1136_run0.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_15_gram1136_run32 := by decide +kernel

private theorem box27686_15_gram1136_run : box27686_15_gram1132_right.bind (run row27686Orientation.signs 34 0x96b898b6867587a396a385a375a38573a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031) = box27686_15_gram1136_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x96b898b6867587a396a385a375a38573a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031 box27686_15_gram1136_run0_eq (box27686_15_gram1136_run32_eq)

def box27686_15_gram1136 : Tree 12 := .close 34 0x96b898b6867587a396a385a375a38573a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031
private theorem box27686_15_gram1136_checked : box27686_15_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1132_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1136_run (by decide +kernel)

def box27686_15_gram1132 : Tree 12 := .split 21 0x76216175a372762121a7a273217332a0a273a073a37232a0a940a273403132a0a073a072a37143717031 1 10 (148809928818154) box27686_15_gram1133 box27686_15_gram1136
private theorem box27686_15_gram1132_checked : box27686_15_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1131_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1132_run box27686_15_gram1132_left_eq box27686_15_gram1132_right_eq box27686_15_gram1133_checked box27686_15_gram1136_checked

private def box27686_15_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1131_right.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3a37286715371a6217621a94098402130321084a781a721a796756175957487a375a380a3a27397539543a37287a154a180a1967153715341a04197314031762132a02130321043a721a761759574a17475a3a273a0739143a072a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_15_gram1137_run0 : Option (Grid 12) := box27686_15_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1137_run0_eq : (box27686_15_gram1131_right.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3a37286715371a6217621a94098402130321084a781a721a796756175957487a375a380a3a27397539543a37287a154a180a1967153715341a04197314031762132a02130321043a721a761759574a17475a3a273a0739143a072a4715471a3715371437170317621)) = box27686_15_gram1137_run0 := by decide +kernel

private def box27686_15_gram1137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1137_run0.bind (run row27686Orientation.signs 25 0x63a996b898b6637575a3a37286715371a6217621a94098402130321084a781a721a796756175957487a375a380a3a2739753))).map Grid.toRows)
private def box27686_15_gram1137_run32 : Option (Grid 12) := box27686_15_gram1137_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1137_run32_eq : (box27686_15_gram1137_run0.bind (run row27686Orientation.signs 25 0x63a996b898b6637575a3a37286715371a6217621a94098402130321084a781a721a796756175957487a375a380a3a2739753)) = box27686_15_gram1137_run32 := by decide +kernel

private theorem box27686_15_gram1137_run : box27686_15_gram1131_right.bind (run row27686Orientation.signs 57 0x63a996b898b6637575a3a37286715371a6217621a94098402130321084a781a721a796756175957487a375a380a3a27397539543a37287a154a180a1967153715341a04197314031762132a02130321043a721a761759574a17475a3a273a0739143a072a4715471a3715371437170317621) = box27686_15_gram1137_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63a996b898b6637575a3a37286715371a6217621a94098402130321084a781a721a796756175957487a375a380a3a27397539543a37287a154a180a1967153715341a04197314031762132a02130321043a721a761759574a17475a3a273a0739143a072a4715471a3715371437170317621 box27686_15_gram1137_run0_eq (box27686_15_gram1137_run32_eq)

def box27686_15_gram1137 : Tree 12 := .close 57 0x63a996b898b6637575a3a37286715371a6217621a94098402130321084a781a721a796756175957487a375a380a3a27397539543a37287a154a180a1967153715341a04197314031762132a02130321043a721a761759574a17475a3a273a0739143a072a4715471a3715371437170317621
private theorem box27686_15_gram1137_checked : box27686_15_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1131_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1137_run (by decide +kernel)

def box27686_15_gram1131 : Tree 12 := .split 23 0x61a5a62161a5a62161a5a62197402130321061a5a2732130321021303210213032102130321043a72173a3717031 1 7 (-33254500174424) box27686_15_gram1132 box27686_15_gram1137
private theorem box27686_15_gram1131_checked : box27686_15_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1123_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1131_run box27686_15_gram1131_left_eq box27686_15_gram1131_right_eq box27686_15_gram1132_checked box27686_15_gram1137_checked

def box27686_15_gram1123 : Tree 12 := .split 13 0xa653765363525371a9745273637275a154a1a471a32121303210 3 7 (51371721832347) box27686_15_gram1124 box27686_15_gram1131
theorem box27686_15_gram1123_checked : box27686_15_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1107_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1123_run box27686_15_gram1123_left_eq box27686_15_gram1123_right_eq box27686_15_gram1124_checked box27686_15_gram1131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
