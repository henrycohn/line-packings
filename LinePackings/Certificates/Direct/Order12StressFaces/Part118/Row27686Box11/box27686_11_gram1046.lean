module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1030_right.bind (run row27686Orientation.signs 2 0x61a5a471))).map Grid.toRows)
private def box27686_11_gram1046_run0 : Option (Grid 12) := box27686_11_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1046_run0_eq : (box27686_11_gram1030_right.bind (run row27686Orientation.signs 2 0x61a5a471)) = box27686_11_gram1046_run0 := by decide +kernel

private theorem box27686_11_gram1046_run : box27686_11_gram1030_right.bind (run row27686Orientation.signs 2 0x61a5a471) = box27686_11_gram1046_run0 :=
  box27686_11_gram1046_run0_eq

private def box27686_11_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1046_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram1046_left : Option (Grid 12) := box27686_11_gram1046_leftRows.map Grid.ofRows
private theorem box27686_11_gram1046_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1046_run0 0 0 3 7 (73918615040905) false = box27686_11_gram1046_left := by decide +kernel

private def box27686_11_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1046_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram1046_right : Option (Grid 12) := box27686_11_gram1046_rightRows.map Grid.ofRows
private theorem box27686_11_gram1046_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1046_run0 0 0 3 7 (73918615040905) true = box27686_11_gram1046_right := by decide +kernel

private def box27686_11_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1046_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_11_gram1047_run0 : Option (Grid 12) := box27686_11_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1047_run0_eq : (box27686_11_gram1046_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_11_gram1047_run0 := by decide +kernel

private theorem box27686_11_gram1047_run : box27686_11_gram1046_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_11_gram1047_run0 :=
  box27686_11_gram1047_run0_eq

private def box27686_11_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1047_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram1047_left : Option (Grid 12) := box27686_11_gram1047_leftRows.map Grid.ofRows
private theorem box27686_11_gram1047_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1047_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram1047_left := by decide +kernel

private def box27686_11_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1047_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram1047_right : Option (Grid 12) := box27686_11_gram1047_rightRows.map Grid.ofRows
private theorem box27686_11_gram1047_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1047_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram1047_right := by decide +kernel

private def box27686_11_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1047_left.bind (run row27686Orientation.signs 16 0x637276a2974150319140a27321735371403132705073a07275a1a37143717031))).map Grid.toRows)
private def box27686_11_gram1048_run0 : Option (Grid 12) := box27686_11_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1048_run0_eq : (box27686_11_gram1047_left.bind (run row27686Orientation.signs 16 0x637276a2974150319140a27321735371403132705073a07275a1a37143717031)) = box27686_11_gram1048_run0 := by decide +kernel

private theorem box27686_11_gram1048_run : box27686_11_gram1047_left.bind (run row27686Orientation.signs 16 0x637276a2974150319140a27321735371403132705073a07275a1a37143717031) = box27686_11_gram1048_run0 :=
  box27686_11_gram1048_run0_eq

private def box27686_11_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1048_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram1048_left : Option (Grid 12) := box27686_11_gram1048_leftRows.map Grid.ofRows
private theorem box27686_11_gram1048_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1048_run0 0 0 1 10 (147729214248674) false = box27686_11_gram1048_left := by decide +kernel

private def box27686_11_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1048_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram1048_right : Option (Grid 12) := box27686_11_gram1048_rightRows.map Grid.ofRows
private theorem box27686_11_gram1048_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1048_run0 0 0 1 10 (147729214248674) true = box27686_11_gram1048_right := by decide +kernel

private def box27686_11_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1048_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a58193a62121a0984061a58471a05197415031a62184a09740914061a5849382738073a653765391439043635282a153714031984084a743a787a380a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram1049_run0 : Option (Grid 12) := box27686_11_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1049_run0_eq : (box27686_11_gram1048_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a58193a62121a0984061a58471a05197415031a62184a09740914061a5849382738073a653765391439043635282a153714031984084a743a787a380a3a273527387a175a1a471a371a051)) = box27686_11_gram1049_run0 := by decide +kernel

private def box27686_11_gram1049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1049_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718621762161a58193a62121a0984061a5))).map Grid.toRows)
private def box27686_11_gram1049_run32 : Option (Grid 12) := box27686_11_gram1049_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1049_run32_eq : (box27686_11_gram1049_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718621762161a58193a62121a0984061a5)) = box27686_11_gram1049_run32 := by decide +kernel

private theorem box27686_11_gram1049_run : box27686_11_gram1048_left.bind (run row27686Orientation.signs 44 0x86b996b898b696718621762161a58193a62121a0984061a58471a05197415031a62184a09740914061a5849382738073a653765391439043635282a153714031984084a743a787a380a3a273527387a175a1a471a371a051) = box27686_11_gram1049_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696718621762161a58193a62121a0984061a58471a05197415031a62184a09740914061a5849382738073a653765391439043635282a153714031984084a743a787a380a3a273527387a175a1a471a371a051 box27686_11_gram1049_run0_eq (box27686_11_gram1049_run32_eq)

def box27686_11_gram1049 : Tree 12 := .close 44 0x86b996b898b696718621762161a58193a62121a0984061a58471a05197415031a62184a09740914061a5849382738073a653765391439043635282a153714031984084a743a787a380a3a273527387a175a1a471a371a051
private theorem box27686_11_gram1049_checked : box27686_11_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1048_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1049_run (by decide +kernel)

private def box27686_11_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1048_right.bind (run row27686Orientation.signs 32 0x96b898b69671862198409740914086b984a798b661a587a390a3a372a67196718261a6518621762132a0a9409840974086b99675617590a382732173807370a282a196719571a0515031762132a0a9409840974021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a732a787a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram1050_run0 : Option (Grid 12) := box27686_11_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1050_run0_eq : (box27686_11_gram1048_right.bind (run row27686Orientation.signs 32 0x96b898b69671862198409740914086b984a798b661a587a390a3a372a67196718261a6518621762132a0a9409840974086b99675617590a382732173807370a282a196719571a0515031762132a0a9409840974021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a732a787a3a273527387a175a1a471a371a051)) = box27686_11_gram1050_run0 := by decide +kernel

private def box27686_11_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1050_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862198409740914086b984a798b661a587a390a3a372a67196718261a6518621762132a0a9409840974086b99675617590a382732173807370a282a196719571))).map Grid.toRows)
private def box27686_11_gram1050_run32 : Option (Grid 12) := box27686_11_gram1050_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1050_run32_eq : (box27686_11_gram1050_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862198409740914086b984a798b661a587a390a3a372a67196718261a6518621762132a0a9409840974086b99675617590a382732173807370a282a196719571)) = box27686_11_gram1050_run32 := by decide +kernel

private def box27686_11_gram1050_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1050_run32.bind (run row27686Orientation.signs 3 0x96b898b69671))).map Grid.toRows)
private def box27686_11_gram1050_run64 : Option (Grid 12) := box27686_11_gram1050_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1050_run64_eq : (box27686_11_gram1050_run32.bind (run row27686Orientation.signs 3 0x96b898b69671)) = box27686_11_gram1050_run64 := by decide +kernel

private theorem box27686_11_gram1050_run : box27686_11_gram1048_right.bind (run row27686Orientation.signs 67 0x96b898b69671862198409740914086b984a798b661a587a390a3a372a67196718261a6518621762132a0a9409840974086b99675617590a382732173807370a282a196719571a0515031762132a0a9409840974021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a732a787a3a273527387a175a1a471a371a051) = box27686_11_gram1050_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x96b898b69671862198409740914086b984a798b661a587a390a3a372a67196718261a6518621762132a0a9409840974086b99675617590a382732173807370a282a196719571a0515031762132a0a9409840974021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a732a787a3a273527387a175a1a471a371a051 box27686_11_gram1050_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x96b898b69671862198409740914086b984a798b661a587a390a3a372a67196718261a6518621762132a0a9409840974086b99675617590a382732173807370a282a196719571 box27686_11_gram1050_run32_eq (box27686_11_gram1050_run64_eq))

def box27686_11_gram1050 : Tree 12 := .close 67 0x96b898b69671862198409740914086b984a798b661a587a390a3a372a67196718261a6518621762132a0a9409840974086b99675617590a382732173807370a282a196719571a0515031762132a0a9409840974021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a732a787a3a273527387a175a1a471a371a051
private theorem box27686_11_gram1050_checked : box27686_11_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1048_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1050_run (by decide +kernel)

def box27686_11_gram1048 : Tree 12 := .split 16 0x637276a2974150319140a27321735371403132705073a07275a1a37143717031 1 10 (147729214248674) box27686_11_gram1049 box27686_11_gram1050
private theorem box27686_11_gram1048_checked : box27686_11_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1047_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1048_run box27686_11_gram1048_left_eq box27686_11_gram1048_right_eq box27686_11_gram1049_checked box27686_11_gram1050_checked

private def box27686_11_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1047_right.bind (run row27686Orientation.signs 32 0x6175a273762132a061a5a2732173a07376a2a372a62132a0a94021a761a5a273a653a37263527051503132a06320a27352732173a073507353719731403132709143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1051_run0 : Option (Grid 12) := box27686_11_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1051_run0_eq : (box27686_11_gram1047_right.bind (run row27686Orientation.signs 32 0x6175a273762132a061a5a2732173a07376a2a372a62132a0a94021a761a5a273a653a37263527051503132a06320a27352732173a073507353719731403132709143a072607275a1a471a37143717031)) = box27686_11_gram1051_run0 := by decide +kernel

private def box27686_11_gram1051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1051_run0.bind (run row27686Orientation.signs 8 0x6175a273762132a061a5a2732173a073))).map Grid.toRows)
private def box27686_11_gram1051_run32 : Option (Grid 12) := box27686_11_gram1051_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1051_run32_eq : (box27686_11_gram1051_run0.bind (run row27686Orientation.signs 8 0x6175a273762132a061a5a2732173a073)) = box27686_11_gram1051_run32 := by decide +kernel

private theorem box27686_11_gram1051_run : box27686_11_gram1047_right.bind (run row27686Orientation.signs 40 0x6175a273762132a061a5a2732173a07376a2a372a62132a0a94021a761a5a273a653a37263527051503132a06320a27352732173a073507353719731403132709143a072607275a1a471a37143717031) = box27686_11_gram1051_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x6175a273762132a061a5a2732173a07376a2a372a62132a0a94021a761a5a273a653a37263527051503132a06320a27352732173a073507353719731403132709143a072607275a1a471a37143717031 box27686_11_gram1051_run0_eq (box27686_11_gram1051_run32_eq)

private def box27686_11_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1051_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram1051_left : Option (Grid 12) := box27686_11_gram1051_leftRows.map Grid.ofRows
private theorem box27686_11_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1051_run32 0 0 1 10 (147729214248674) false = box27686_11_gram1051_left := by decide +kernel

private def box27686_11_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1051_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram1051_right : Option (Grid 12) := box27686_11_gram1051_rightRows.map Grid.ofRows
private theorem box27686_11_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1051_run32 0 0 1 10 (147729214248674) true = box27686_11_gram1051_right := by decide +kernel

private def box27686_11_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1051_left.bind (run row27686Orientation.signs 22 0x826186b996b898b661a58273a671967186717621984084a7617587a380a32173807387a175a1a471a3717621))).map Grid.toRows)
private def box27686_11_gram1052_run0 : Option (Grid 12) := box27686_11_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1052_run0_eq : (box27686_11_gram1051_left.bind (run row27686Orientation.signs 22 0x826186b996b898b661a58273a671967186717621984084a7617587a380a32173807387a175a1a471a3717621)) = box27686_11_gram1052_run0 := by decide +kernel

private theorem box27686_11_gram1052_run : box27686_11_gram1051_left.bind (run row27686Orientation.signs 22 0x826186b996b898b661a58273a671967186717621984084a7617587a380a32173807387a175a1a471a3717621) = box27686_11_gram1052_run0 :=
  box27686_11_gram1052_run0_eq

def box27686_11_gram1052 : Tree 12 := .close 22 0x826186b996b898b661a58273a671967186717621984084a7617587a380a32173807387a175a1a471a3717621
private theorem box27686_11_gram1052_checked : box27686_11_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1051_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1052_run (by decide +kernel)

private def box27686_11_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1051_right.bind (run row27686Orientation.signs 27 0x96b898b69671867176219840974091402130321084a732a721a7617587a390a380a3a273a0738073a37287a175a1a471a371762132a0))).map Grid.toRows)
private def box27686_11_gram1053_run0 : Option (Grid 12) := box27686_11_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1053_run0_eq : (box27686_11_gram1051_right.bind (run row27686Orientation.signs 27 0x96b898b69671867176219840974091402130321084a732a721a7617587a390a380a3a273a0738073a37287a175a1a471a371762132a0)) = box27686_11_gram1053_run0 := by decide +kernel

private theorem box27686_11_gram1053_run : box27686_11_gram1051_right.bind (run row27686Orientation.signs 27 0x96b898b69671867176219840974091402130321084a732a721a7617587a390a380a3a273a0738073a37287a175a1a471a371762132a0) = box27686_11_gram1053_run0 :=
  box27686_11_gram1053_run0_eq

def box27686_11_gram1053 : Tree 12 := .close 27 0x96b898b69671867176219840974091402130321084a732a721a7617587a390a380a3a273a0738073a37287a175a1a471a371762132a0
private theorem box27686_11_gram1053_checked : box27686_11_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1051_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1053_run (by decide +kernel)

def box27686_11_gram1051 : Tree 12 := .split 40 0x6175a273762132a061a5a2732173a07376a2a372a62132a0a94021a761a5a273a653a37263527051503132a06320a27352732173a073507353719731403132709143a072607275a1a471a37143717031 1 10 (147729214248674) box27686_11_gram1052 box27686_11_gram1053
private theorem box27686_11_gram1051_checked : box27686_11_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1047_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1051_run box27686_11_gram1051_left_eq box27686_11_gram1051_right_eq box27686_11_gram1052_checked box27686_11_gram1053_checked

def box27686_11_gram1047 : Tree 12 := .split 2 0x43a7a371 1 7 (-54488759318378) box27686_11_gram1048 box27686_11_gram1051
private theorem box27686_11_gram1047_checked : box27686_11_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1046_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1047_run box27686_11_gram1047_left_eq box27686_11_gram1047_right_eq box27686_11_gram1048_checked box27686_11_gram1051_checked

private def box27686_11_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1046_right.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031))).map Grid.toRows)
private def box27686_11_gram1054_run0 : Option (Grid 12) := box27686_11_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1054_run0_eq : (box27686_11_gram1046_right.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031)) = box27686_11_gram1054_run0 := by decide +kernel

private theorem box27686_11_gram1054_run : box27686_11_gram1046_right.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031) = box27686_11_gram1054_run0 :=
  box27686_11_gram1054_run0_eq

private def box27686_11_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1054_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram1054_left : Option (Grid 12) := box27686_11_gram1054_leftRows.map Grid.ofRows
private theorem box27686_11_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1054_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram1054_left := by decide +kernel

private def box27686_11_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1054_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram1054_right : Option (Grid 12) := box27686_11_gram1054_rightRows.map Grid.ofRows
private theorem box27686_11_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1054_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram1054_right := by decide +kernel

private def box27686_11_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1054_left.bind (run row27686Orientation.signs 9 0x97314031327032a7a073a072a37143717031))).map Grid.toRows)
private def box27686_11_gram1055_run0 : Option (Grid 12) := box27686_11_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1055_run0_eq : (box27686_11_gram1054_left.bind (run row27686Orientation.signs 9 0x97314031327032a7a073a072a37143717031)) = box27686_11_gram1055_run0 := by decide +kernel

private theorem box27686_11_gram1055_run : box27686_11_gram1054_left.bind (run row27686Orientation.signs 9 0x97314031327032a7a073a072a37143717031) = box27686_11_gram1055_run0 :=
  box27686_11_gram1055_run0_eq

private def box27686_11_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1055_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram1055_left : Option (Grid 12) := box27686_11_gram1055_leftRows.map Grid.ofRows
private theorem box27686_11_gram1055_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1055_run0 0 0 1 10 (147729214248674) false = box27686_11_gram1055_left := by decide +kernel

private def box27686_11_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1055_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram1055_right : Option (Grid 12) := box27686_11_gram1055_rightRows.map Grid.ofRows
private theorem box27686_11_gram1055_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1055_run0 0 0 1 10 (147729214248674) true = box27686_11_gram1055_right := by decide +kernel

private def box27686_11_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1055_left.bind (run row27686Orientation.signs 32 0x87a182a78193874184a09840807387a184a08193807387a19840819398a084a08493a9838073914390434031a940984084a743a7a67587a380a387a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram1056_run0 : Option (Grid 12) := box27686_11_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1056_run0_eq : (box27686_11_gram1055_left.bind (run row27686Orientation.signs 32 0x87a182a78193874184a09840807387a184a08193807387a19840819398a084a08493a9838073914390434031a940984084a743a7a67587a380a387a175a1a471a371)) = box27686_11_gram1056_run0 := by decide +kernel

private def box27686_11_gram1056_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1056_run0.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_11_gram1056_run32 : Option (Grid 12) := box27686_11_gram1056_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1056_run32_eq : (box27686_11_gram1056_run0.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_11_gram1056_run32 := by decide +kernel

private theorem box27686_11_gram1056_run : box27686_11_gram1055_left.bind (run row27686Orientation.signs 33 0x87a182a78193874184a09840807387a184a08193807387a19840819398a084a08493a9838073914390434031a940984084a743a7a67587a380a387a175a1a471a371) = box27686_11_gram1056_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x87a182a78193874184a09840807387a184a08193807387a19840819398a084a08493a9838073914390434031a940984084a743a7a67587a380a387a175a1a471a371 box27686_11_gram1056_run0_eq (box27686_11_gram1056_run32_eq)

private def box27686_11_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1056_run32 0 0 3 7 (79922518838141) false).map Grid.toRows)
private def box27686_11_gram1056_left : Option (Grid 12) := box27686_11_gram1056_leftRows.map Grid.ofRows
private theorem box27686_11_gram1056_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1056_run32 0 0 3 7 (79922518838141) false = box27686_11_gram1056_left := by decide +kernel

private def box27686_11_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1056_run32 0 0 3 7 (79922518838141) true).map Grid.toRows)
private def box27686_11_gram1056_right : Option (Grid 12) := box27686_11_gram1056_rightRows.map Grid.ofRows
private theorem box27686_11_gram1056_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1056_run32 0 0 3 7 (79922518838141) true = box27686_11_gram1056_right := by decide +kernel

private def box27686_11_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1056_left.bind (run row27686Orientation.signs 32 0x98b69675978387a196719571862176219840974021a761a584938193a27382732173a65398439143904376926352403184a092a032709783a273527380736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_11_gram1057_run0 : Option (Grid 12) := box27686_11_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1057_run0_eq : (box27686_11_gram1056_left.bind (run row27686Orientation.signs 32 0x98b69675978387a196719571862176219840974021a761a584938193a27382732173a65398439143904376926352403184a092a032709783a273527380736372a072a3715371437170313270)) = box27686_11_gram1057_run0 := by decide +kernel

private def box27686_11_gram1057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1057_run0.bind (run row27686Orientation.signs 6 0x98b69675978387a196719571))).map Grid.toRows)
private def box27686_11_gram1057_run32 : Option (Grid 12) := box27686_11_gram1057_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1057_run32_eq : (box27686_11_gram1057_run0.bind (run row27686Orientation.signs 6 0x98b69675978387a196719571)) = box27686_11_gram1057_run32 := by decide +kernel

private theorem box27686_11_gram1057_run : box27686_11_gram1056_left.bind (run row27686Orientation.signs 38 0x98b69675978387a196719571862176219840974021a761a584938193a27382732173a65398439143904376926352403184a092a032709783a273527380736372a072a3715371437170313270) = box27686_11_gram1057_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b69675978387a196719571862176219840974021a761a584938193a27382732173a65398439143904376926352403184a092a032709783a273527380736372a072a3715371437170313270 box27686_11_gram1057_run0_eq (box27686_11_gram1057_run32_eq)

def box27686_11_gram1057 : Tree 12 := .close 38 0x98b69675978387a196719571862176219840974021a761a584938193a27382732173a65398439143904376926352403184a092a032709783a273527380736372a072a3715371437170313270
private theorem box27686_11_gram1057_checked : box27686_11_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1056_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1057_run (by decide +kernel)

private def box27686_11_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1056_right.bind (run row27686Orientation.signs 32 0x218686a561a5827387a185a182618541a621213086b996b821a761a596a38193a273a6539843914396726352862184a092a082a03270a9409740213043a732a7a983a2735273a07380736372a072a3716371537170313270))).map Grid.toRows)
private def box27686_11_gram1058_run0 : Option (Grid 12) := box27686_11_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1058_run0_eq : (box27686_11_gram1056_right.bind (run row27686Orientation.signs 32 0x218686a561a5827387a185a182618541a621213086b996b821a761a596a38193a273a6539843914396726352862184a092a082a03270a9409740213043a732a7a983a2735273a07380736372a072a3716371537170313270)) = box27686_11_gram1058_run0 := by decide +kernel

private def box27686_11_gram1058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1058_run0.bind (run row27686Orientation.signs 12 0x218686a561a5827387a185a182618541a621213086b996b8))).map Grid.toRows)
private def box27686_11_gram1058_run32 : Option (Grid 12) := box27686_11_gram1058_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1058_run32_eq : (box27686_11_gram1058_run0.bind (run row27686Orientation.signs 12 0x218686a561a5827387a185a182618541a621213086b996b8)) = box27686_11_gram1058_run32 := by decide +kernel

private theorem box27686_11_gram1058_run : box27686_11_gram1056_right.bind (run row27686Orientation.signs 44 0x218686a561a5827387a185a182618541a621213086b996b821a761a596a38193a273a6539843914396726352862184a092a082a03270a9409740213043a732a7a983a2735273a07380736372a072a3716371537170313270) = box27686_11_gram1058_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x218686a561a5827387a185a182618541a621213086b996b821a761a596a38193a273a6539843914396726352862184a092a082a03270a9409740213043a732a7a983a2735273a07380736372a072a3716371537170313270 box27686_11_gram1058_run0_eq (box27686_11_gram1058_run32_eq)

def box27686_11_gram1058 : Tree 12 := .close 44 0x218686a561a5827387a185a182618541a621213086b996b821a761a596a38193a273a6539843914396726352862184a092a082a03270a9409740213043a732a7a983a2735273a07380736372a072a3716371537170313270
private theorem box27686_11_gram1058_checked : box27686_11_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1056_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1058_run (by decide +kernel)

def box27686_11_gram1056 : Tree 12 := .split 33 0x87a182a78193874184a09840807387a184a08193807387a19840819398a084a08493a9838073914390434031a940984084a743a7a67587a380a387a175a1a471a371 3 7 (79922518838141) box27686_11_gram1057 box27686_11_gram1058
private theorem box27686_11_gram1056_checked : box27686_11_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1055_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1056_run box27686_11_gram1056_left_eq box27686_11_gram1056_right_eq box27686_11_gram1057_checked box27686_11_gram1058_checked

private def box27686_11_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1055_right.bind (run row27686Orientation.signs 32 0xa283a273a382a372827182612130321086b921a798b661a5967587a3a2739543a372a671957186217621984097402130321061a52174a27382739143547153714271a62142a032a0213084a743a782a742a732a721a761a5a675a273807387a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram1059_run0 : Option (Grid 12) := box27686_11_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1059_run0_eq : (box27686_11_gram1055_right.bind (run row27686Orientation.signs 32 0xa283a273a382a372827182612130321086b921a798b661a5967587a3a2739543a372a671957186217621984097402130321061a52174a27382739143547153714271a62142a032a0213084a743a782a742a732a721a761a5a675a273807387a175a1a471a371)) = box27686_11_gram1059_run0 := by decide +kernel

private def box27686_11_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1059_run0.bind (run row27686Orientation.signs 19 0xa283a273a382a372827182612130321086b921a798b661a5967587a3a2739543a372a6719571))).map Grid.toRows)
private def box27686_11_gram1059_run32 : Option (Grid 12) := box27686_11_gram1059_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1059_run32_eq : (box27686_11_gram1059_run0.bind (run row27686Orientation.signs 19 0xa283a273a382a372827182612130321086b921a798b661a5967587a3a2739543a372a6719571)) = box27686_11_gram1059_run32 := by decide +kernel

private theorem box27686_11_gram1059_run : box27686_11_gram1055_right.bind (run row27686Orientation.signs 51 0xa283a273a382a372827182612130321086b921a798b661a5967587a3a2739543a372a671957186217621984097402130321061a52174a27382739143547153714271a62142a032a0213084a743a782a742a732a721a761a5a675a273807387a175a1a471a371) = box27686_11_gram1059_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa283a273a382a372827182612130321086b921a798b661a5967587a3a2739543a372a671957186217621984097402130321061a52174a27382739143547153714271a62142a032a0213084a743a782a742a732a721a761a5a675a273807387a175a1a471a371 box27686_11_gram1059_run0_eq (box27686_11_gram1059_run32_eq)

def box27686_11_gram1059 : Tree 12 := .close 51 0xa283a273a382a372827182612130321086b921a798b661a5967587a3a2739543a372a671957186217621984097402130321061a52174a27382739143547153714271a62142a032a0213084a743a782a742a732a721a761a5a675a273807387a175a1a471a371
private theorem box27686_11_gram1059_checked : box27686_11_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1055_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1059_run (by decide +kernel)

def box27686_11_gram1055 : Tree 12 := .split 9 0x97314031327032a7a073a072a37143717031 1 10 (147729214248674) box27686_11_gram1056 box27686_11_gram1059
private theorem box27686_11_gram1055_checked : box27686_11_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1054_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1055_run box27686_11_gram1055_left_eq box27686_11_gram1055_right_eq box27686_11_gram1056_checked box27686_11_gram1059_checked

private def box27686_11_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1054_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a3a37296718621762198a02130321021a761a582a3a27382738073a372a62132a0a9402130321021a761a587a3a273a372a0515031a62132a09740213021a7a273a0735073a37253719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1060_run0 : Option (Grid 12) := box27686_11_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1060_run0_eq : (box27686_11_gram1054_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a3a37296718621762198a02130321021a761a582a3a27382738073a372a62132a0a9402130321021a761a587a3a273a372a0515031a62132a09740213021a7a273a0735073a37253719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031)) = box27686_11_gram1060_run0 := by decide +kernel

private def box27686_11_gram1060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1060_run0.bind (run row27686Orientation.signs 25 0x826186b996b898b6617582a3a37296718621762198a02130321021a761a582a3a27382738073a372a62132a0a94021303210))).map Grid.toRows)
private def box27686_11_gram1060_run32 : Option (Grid 12) := box27686_11_gram1060_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1060_run32_eq : (box27686_11_gram1060_run0.bind (run row27686Orientation.signs 25 0x826186b996b898b6617582a3a37296718621762198a02130321021a761a582a3a27382738073a372a62132a0a94021303210)) = box27686_11_gram1060_run32 := by decide +kernel

private theorem box27686_11_gram1060_run : box27686_11_gram1054_right.bind (run row27686Orientation.signs 57 0x826186b996b898b6617582a3a37296718621762198a02130321021a761a582a3a27382738073a372a62132a0a9402130321021a761a587a3a273a372a0515031a62132a09740213021a7a273a0735073a37253719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031) = box27686_11_gram1060_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x826186b996b898b6617582a3a37296718621762198a02130321021a761a582a3a27382738073a372a62132a0a9402130321021a761a587a3a273a372a0515031a62132a09740213021a7a273a0735073a37253719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031 box27686_11_gram1060_run0_eq (box27686_11_gram1060_run32_eq)

def box27686_11_gram1060 : Tree 12 := .close 57 0x826186b996b898b6617582a3a37296718621762198a02130321021a761a582a3a27382738073a372a62132a0a9402130321021a761a587a3a273a372a0515031a62132a09740213021a7a273a0735073a37253719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031
private theorem box27686_11_gram1060_checked : box27686_11_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1054_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1060_run (by decide +kernel)

def box27686_11_gram1054 : Tree 12 := .split 5 0x3270923043a7a3717031 1 7 (-54488759318378) box27686_11_gram1055 box27686_11_gram1060
private theorem box27686_11_gram1054_checked : box27686_11_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1046_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1054_run box27686_11_gram1054_left_eq box27686_11_gram1054_right_eq box27686_11_gram1055_checked box27686_11_gram1060_checked

def box27686_11_gram1046 : Tree 12 := .split 2 0x61a5a471 3 7 (73918615040905) box27686_11_gram1047 box27686_11_gram1054
theorem box27686_11_gram1046_checked : box27686_11_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1030_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1046_run box27686_11_gram1046_left_eq box27686_11_gram1046_right_eq box27686_11_gram1047_checked box27686_11_gram1054_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
