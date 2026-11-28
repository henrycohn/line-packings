module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1104_right.bind (run row27686Orientation.signs 2 0xa2735471))).map Grid.toRows)
private def box27686_20_gram1118_run0 : Option (Grid 12) := box27686_20_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1118_run0_eq : (box27686_20_gram1104_right.bind (run row27686Orientation.signs 2 0xa2735471)) = box27686_20_gram1118_run0 := by decide +kernel

private theorem box27686_20_gram1118_run : box27686_20_gram1104_right.bind (run row27686Orientation.signs 2 0xa2735471) = box27686_20_gram1118_run0 :=
  box27686_20_gram1118_run0_eq

private def box27686_20_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1118_run0 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram1118_left : Option (Grid 12) := box27686_20_gram1118_leftRows.map Grid.ofRows
private theorem box27686_20_gram1118_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1118_run0 0 0 1 10 (104582511931712) false = box27686_20_gram1118_left := by decide +kernel

private def box27686_20_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1118_run0 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram1118_right : Option (Grid 12) := box27686_20_gram1118_rightRows.map Grid.ofRows
private theorem box27686_20_gram1118_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1118_run0 0 0 1 10 (104582511931712) true = box27686_20_gram1118_right := by decide +kernel

private def box27686_20_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1118_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_20_gram1119_run0 : Option (Grid 12) := box27686_20_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1119_run0_eq : (box27686_20_gram1118_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_20_gram1119_run0 := by decide +kernel

private theorem box27686_20_gram1119_run : box27686_20_gram1118_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_20_gram1119_run0 :=
  box27686_20_gram1119_run0_eq

private def box27686_20_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1119_run0 0 0 3 7 (106687073177002) false).map Grid.toRows)
private def box27686_20_gram1119_left : Option (Grid 12) := box27686_20_gram1119_leftRows.map Grid.ofRows
private theorem box27686_20_gram1119_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1119_run0 0 0 3 7 (106687073177002) false = box27686_20_gram1119_left := by decide +kernel

private def box27686_20_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1119_run0 0 0 3 7 (106687073177002) true).map Grid.toRows)
private def box27686_20_gram1119_right : Option (Grid 12) := box27686_20_gram1119_rightRows.map Grid.ofRows
private theorem box27686_20_gram1119_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1119_run0 0 0 3 7 (106687073177002) true = box27686_20_gram1119_right := by decide +kernel

private def box27686_20_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1119_left.bind (run row27686Orientation.signs 15 0x849084a040518490632050a1327043a7a07380735073a0726072a3717031))).map Grid.toRows)
private def box27686_20_gram1120_run0 : Option (Grid 12) := box27686_20_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1120_run0_eq : (box27686_20_gram1119_left.bind (run row27686Orientation.signs 15 0x849084a040518490632050a1327043a7a07380735073a0726072a3717031)) = box27686_20_gram1120_run0 := by decide +kernel

private theorem box27686_20_gram1120_run : box27686_20_gram1119_left.bind (run row27686Orientation.signs 15 0x849084a040518490632050a1327043a7a07380735073a0726072a3717031) = box27686_20_gram1120_run0 :=
  box27686_20_gram1120_run0_eq

private def box27686_20_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1120_run0 0 0 1 7 (-30132632654784) false).map Grid.toRows)
private def box27686_20_gram1120_left : Option (Grid 12) := box27686_20_gram1120_leftRows.map Grid.ofRows
private theorem box27686_20_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1120_run0 0 0 1 7 (-30132632654784) false = box27686_20_gram1120_left := by decide +kernel

private def box27686_20_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1120_run0 0 0 1 7 (-30132632654784) true).map Grid.toRows)
private def box27686_20_gram1120_right : Option (Grid 12) := box27686_20_gram1120_rightRows.map Grid.ofRows
private theorem box27686_20_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1120_run0 0 0 1 7 (-30132632654784) true = box27686_20_gram1120_right := by decide +kernel

private def box27686_20_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1120_left.bind (run row27686Orientation.signs 32 0x409898b696758675975398439043954185414031762184a096b821a761a5849397838573817321738073a6537653984391436352547153714371a2714051503198a084a021a03270a940864043a732a787a3a27352732173a073807364536472a072607287a175a184a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_20_gram1121_run0 : Option (Grid 12) := box27686_20_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1121_run0_eq : (box27686_20_gram1120_left.bind (run row27686Orientation.signs 32 0x409898b696758675975398439043954185414031762184a096b821a761a5849397838573817321738073a6537653984391436352547153714371a2714051503198a084a021a03270a940864043a732a787a3a27352732173a073807364536472a072607287a175a184a1a4715471a3716371537143717031)) = box27686_20_gram1121_run0 := by decide +kernel

private def box27686_20_gram1121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1121_run0.bind (run row27686Orientation.signs 28 0x409898b696758675975398439043954185414031762184a096b821a761a5849397838573817321738073a653765398439143635254715371))).map Grid.toRows)
private def box27686_20_gram1121_run32 : Option (Grid 12) := box27686_20_gram1121_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1121_run32_eq : (box27686_20_gram1121_run0.bind (run row27686Orientation.signs 28 0x409898b696758675975398439043954185414031762184a096b821a761a5849397838573817321738073a653765398439143635254715371)) = box27686_20_gram1121_run32 := by decide +kernel

private theorem box27686_20_gram1121_run : box27686_20_gram1120_left.bind (run row27686Orientation.signs 60 0x409898b696758675975398439043954185414031762184a096b821a761a5849397838573817321738073a6537653984391436352547153714371a2714051503198a084a021a03270a940864043a732a787a3a27352732173a073807364536472a072607287a175a184a1a4715471a3716371537143717031) = box27686_20_gram1121_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x409898b696758675975398439043954185414031762184a096b821a761a5849397838573817321738073a6537653984391436352547153714371a2714051503198a084a021a03270a940864043a732a787a3a27352732173a073807364536472a072607287a175a184a1a4715471a3716371537143717031 box27686_20_gram1121_run0_eq (box27686_20_gram1121_run32_eq)

def box27686_20_gram1121 : Tree 12 := .close 60 0x409898b696758675975398439043954185414031762184a096b821a761a5849397838573817321738073a6537653984391436352547153714371a2714051503198a084a021a03270a940864043a732a787a3a27352732173a073807364536472a072607287a175a184a1a4715471a3716371537143717031
private theorem box27686_20_gram1121_checked : box27686_20_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1120_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1121_run (by decide +kernel)

private def box27686_20_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1120_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967586759783867195417621983021a761a5a27321738073a653765391436352327087a38573527387a175a15471a371537143717031))).map Grid.toRows)
private def box27686_20_gram1122_run0 : Option (Grid 12) := box27686_20_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1122_run0_eq : (box27686_20_gram1120_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967586759783867195417621983021a761a5a27321738073a653765391436352327087a38573527387a175a15471a371537143717031)) = box27686_20_gram1122_run0 := by decide +kernel

private theorem box27686_20_gram1122_run : box27686_20_gram1120_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967586759783867195417621983021a761a5a27321738073a653765391436352327087a38573527387a175a15471a371537143717031) = box27686_20_gram1122_run0 :=
  box27686_20_gram1122_run0_eq

def box27686_20_gram1122 : Tree 12 := .close 30 0x86b996b898b6967586759783867195417621983021a761a5a27321738073a653765391436352327087a38573527387a175a15471a371537143717031
private theorem box27686_20_gram1122_checked : box27686_20_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1120_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1122_run (by decide +kernel)

def box27686_20_gram1120 : Tree 12 := .split 15 0x849084a040518490632050a1327043a7a07380735073a0726072a3717031 1 7 (-30132632654784) box27686_20_gram1121 box27686_20_gram1122
private theorem box27686_20_gram1120_checked : box27686_20_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1119_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1120_run box27686_20_gram1120_left_eq box27686_20_gram1120_right_eq box27686_20_gram1121_checked box27686_20_gram1122_checked

private def box27686_20_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1119_right.bind (run row27686Orientation.signs 18 0x84a0765340512130632050a184903270983032a7a07380735073a0726072a37153717031))).map Grid.toRows)
private def box27686_20_gram1123_run0 : Option (Grid 12) := box27686_20_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1123_run0_eq : (box27686_20_gram1119_right.bind (run row27686Orientation.signs 18 0x84a0765340512130632050a184903270983032a7a07380735073a0726072a37153717031)) = box27686_20_gram1123_run0 := by decide +kernel

private theorem box27686_20_gram1123_run : box27686_20_gram1119_right.bind (run row27686Orientation.signs 18 0x84a0765340512130632050a184903270983032a7a07380735073a0726072a37153717031) = box27686_20_gram1123_run0 :=
  box27686_20_gram1123_run0_eq

private def box27686_20_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1123_run0 0 0 1 7 (-30132632654784) false).map Grid.toRows)
private def box27686_20_gram1123_left : Option (Grid 12) := box27686_20_gram1123_leftRows.map Grid.ofRows
private theorem box27686_20_gram1123_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1123_run0 0 0 1 7 (-30132632654784) false = box27686_20_gram1123_left := by decide +kernel

private def box27686_20_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1123_run0 0 0 1 7 (-30132632654784) true).map Grid.toRows)
private def box27686_20_gram1123_right : Option (Grid 12) := box27686_20_gram1123_rightRows.map Grid.ofRows
private theorem box27686_20_gram1123_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1123_run0 0 0 1 7 (-30132632654784) true = box27686_20_gram1123_right := by decide +kernel

private def box27686_20_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1123_left.bind (run row27686Orientation.signs 32 0x98b6967586759753984395418541762184a0213086b996b821a761a584939783857381738073a653984391439672635252a1547153714371a271405184a092a03270a9408640213043a732a721a787a3a9835273a0738073507364536472a072607287a175a184a1a4715471a371637153714371a27197317031))).map Grid.toRows)
private def box27686_20_gram1124_run0 : Option (Grid 12) := box27686_20_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1124_run0_eq : (box27686_20_gram1123_left.bind (run row27686Orientation.signs 32 0x98b6967586759753984395418541762184a0213086b996b821a761a584939783857381738073a653984391439672635252a1547153714371a271405184a092a03270a9408640213043a732a721a787a3a9835273a0738073507364536472a072607287a175a184a1a4715471a371637153714371a27197317031)) = box27686_20_gram1124_run0 := by decide +kernel

private def box27686_20_gram1124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1124_run0.bind (run row27686Orientation.signs 29 0x98b6967586759753984395418541762184a0213086b996b821a761a584939783857381738073a653984391439672635252a1547153714371a271))).map Grid.toRows)
private def box27686_20_gram1124_run32 : Option (Grid 12) := box27686_20_gram1124_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1124_run32_eq : (box27686_20_gram1124_run0.bind (run row27686Orientation.signs 29 0x98b6967586759753984395418541762184a0213086b996b821a761a584939783857381738073a653984391439672635252a1547153714371a271)) = box27686_20_gram1124_run32 := by decide +kernel

private theorem box27686_20_gram1124_run : box27686_20_gram1123_left.bind (run row27686Orientation.signs 61 0x98b6967586759753984395418541762184a0213086b996b821a761a584939783857381738073a653984391439672635252a1547153714371a271405184a092a03270a9408640213043a732a721a787a3a9835273a0738073507364536472a072607287a175a184a1a4715471a371637153714371a27197317031) = box27686_20_gram1124_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b6967586759753984395418541762184a0213086b996b821a761a584939783857381738073a653984391439672635252a1547153714371a271405184a092a03270a9408640213043a732a721a787a3a9835273a0738073507364536472a072607287a175a184a1a4715471a371637153714371a27197317031 box27686_20_gram1124_run0_eq (box27686_20_gram1124_run32_eq)

def box27686_20_gram1124 : Tree 12 := .close 61 0x98b6967586759753984395418541762184a0213086b996b821a761a584939783857381738073a653984391439672635252a1547153714371a271405184a092a03270a9408640213043a732a721a787a3a9835273a0738073507364536472a072607287a175a184a1a4715471a371637153714371a27197317031
private theorem box27686_20_gram1124_checked : box27686_20_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1123_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1124_run (by decide +kernel)

private def box27686_20_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1123_right.bind (run row27686Orientation.signs 32 0x826182a086b996b89675867561759783867385739541762198a0a9402130612032a721a787a3a983a07376539143a072607275a15471a371637153714371a2717031))).map Grid.toRows)
private def box27686_20_gram1125_run0 : Option (Grid 12) := box27686_20_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1125_run0_eq : (box27686_20_gram1123_right.bind (run row27686Orientation.signs 32 0x826182a086b996b89675867561759783867385739541762198a0a9402130612032a721a787a3a983a07376539143a072607275a15471a371637153714371a2717031)) = box27686_20_gram1125_run0 := by decide +kernel

private def box27686_20_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1125_run0.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_20_gram1125_run32 : Option (Grid 12) := box27686_20_gram1125_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1125_run32_eq : (box27686_20_gram1125_run0.bind (run row27686Orientation.signs 1 0x8261)) = box27686_20_gram1125_run32 := by decide +kernel

private theorem box27686_20_gram1125_run : box27686_20_gram1123_right.bind (run row27686Orientation.signs 33 0x826182a086b996b89675867561759783867385739541762198a0a9402130612032a721a787a3a983a07376539143a072607275a15471a371637153714371a2717031) = box27686_20_gram1125_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x826182a086b996b89675867561759783867385739541762198a0a9402130612032a721a787a3a983a07376539143a072607275a15471a371637153714371a2717031 box27686_20_gram1125_run0_eq (box27686_20_gram1125_run32_eq)

def box27686_20_gram1125 : Tree 12 := .close 33 0x826182a086b996b89675867561759783867385739541762198a0a9402130612032a721a787a3a983a07376539143a072607275a15471a371637153714371a2717031
private theorem box27686_20_gram1125_checked : box27686_20_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1123_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1125_run (by decide +kernel)

def box27686_20_gram1123 : Tree 12 := .split 18 0x84a0765340512130632050a184903270983032a7a07380735073a0726072a37153717031 1 7 (-30132632654784) box27686_20_gram1124 box27686_20_gram1125
private theorem box27686_20_gram1123_checked : box27686_20_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1119_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1123_run box27686_20_gram1123_left_eq box27686_20_gram1123_right_eq box27686_20_gram1124_checked box27686_20_gram1125_checked

def box27686_20_gram1119 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (106687073177002) box27686_20_gram1120 box27686_20_gram1123
private theorem box27686_20_gram1119_checked : box27686_20_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1118_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1119_run box27686_20_gram1119_left_eq box27686_20_gram1119_right_eq box27686_20_gram1120_checked box27686_20_gram1123_checked

private def box27686_20_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1118_right.bind (run row27686Orientation.signs 32 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2714051503121a75371a27184909830213032a78073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1126_run0 : Option (Grid 12) := box27686_20_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1126_run0_eq : (box27686_20_gram1118_right.bind (run row27686Orientation.signs 32 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2714051503121a75371a27184909830213032a78073507387a175a154a1a471a371)) = box27686_20_gram1126_run0 := by decide +kernel

private def box27686_20_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1126_run0.bind (run row27686Orientation.signs 18 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271))).map Grid.toRows)
private def box27686_20_gram1126_run32 : Option (Grid 12) := box27686_20_gram1126_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1126_run32_eq : (box27686_20_gram1126_run0.bind (run row27686Orientation.signs 18 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271)) = box27686_20_gram1126_run32 := by decide +kernel

private theorem box27686_20_gram1126_run : box27686_20_gram1118_right.bind (run row27686Orientation.signs 50 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2714051503121a75371a27184909830213032a78073507387a175a154a1a471a371) = box27686_20_gram1126_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2714051503121a75371a27184909830213032a78073507387a175a154a1a471a371 box27686_20_gram1126_run0_eq (box27686_20_gram1126_run32_eq)

private def box27686_20_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1126_run32 0 0 3 7 (106687073177002) false).map Grid.toRows)
private def box27686_20_gram1126_left : Option (Grid 12) := box27686_20_gram1126_leftRows.map Grid.ofRows
private theorem box27686_20_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1126_run32 0 0 3 7 (106687073177002) false = box27686_20_gram1126_left := by decide +kernel

private def box27686_20_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1126_run32 0 0 3 7 (106687073177002) true).map Grid.toRows)
private def box27686_20_gram1126_right : Option (Grid 12) := box27686_20_gram1126_rightRows.map Grid.ofRows
private theorem box27686_20_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1126_run32 0 0 3 7 (106687073177002) true = box27686_20_gram1126_right := by decide +kernel

private def box27686_20_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1126_left.bind (run row27686Orientation.signs 32 0x81628132826182a02130321086b996b821a79675867561759753a271954185418621762184a082a0984097402130321021a761a585738073a65376539143635252a1a2714051503184a032a021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210))).map Grid.toRows)
private def box27686_20_gram1127_run0 : Option (Grid 12) := box27686_20_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1127_run0_eq : (box27686_20_gram1126_left.bind (run row27686Orientation.signs 32 0x81628132826182a02130321086b996b821a79675867561759753a271954185418621762184a082a0984097402130321021a761a585738073a65376539143635252a1a2714051503184a032a021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210)) = box27686_20_gram1127_run0 := by decide +kernel

private def box27686_20_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1127_run0.bind (run row27686Orientation.signs 24 0x81628132826182a02130321086b996b821a79675867561759753a271954185418621762184a082a09840974021303210))).map Grid.toRows)
private def box27686_20_gram1127_run32 : Option (Grid 12) := box27686_20_gram1127_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1127_run32_eq : (box27686_20_gram1127_run0.bind (run row27686Orientation.signs 24 0x81628132826182a02130321086b996b821a79675867561759753a271954185418621762184a082a09840974021303210)) = box27686_20_gram1127_run32 := by decide +kernel

private theorem box27686_20_gram1127_run : box27686_20_gram1126_left.bind (run row27686Orientation.signs 56 0x81628132826182a02130321086b996b821a79675867561759753a271954185418621762184a082a0984097402130321021a761a585738073a65376539143635252a1a2714051503184a032a021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210) = box27686_20_gram1127_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x81628132826182a02130321086b996b821a79675867561759753a271954185418621762184a082a0984097402130321021a761a585738073a65376539143635252a1a2714051503184a032a021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210 box27686_20_gram1127_run0_eq (box27686_20_gram1127_run32_eq)

def box27686_20_gram1127 : Tree 12 := .close 56 0x81628132826182a02130321086b996b821a79675867561759753a271954185418621762184a082a0984097402130321021a761a585738073a65376539143635252a1a2714051503184a032a021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210
private theorem box27686_20_gram1127_checked : box27686_20_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1126_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1127_run (by decide +kernel)

private def box27686_20_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1126_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637598a387a3a983867385739753a372a27195417621a3216321a94097402130321021a787a3615252a1a2715271983021306320321032a7a07380739143a371537143717031))).map Grid.toRows)
private def box27686_20_gram1128_run0 : Option (Grid 12) := box27686_20_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1128_run0_eq : (box27686_20_gram1126_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637598a387a3a983867385739753a372a27195417621a3216321a94097402130321021a787a3615252a1a2715271983021306320321032a7a07380739143a371537143717031)) = box27686_20_gram1128_run0 := by decide +kernel

private def box27686_20_gram1128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1128_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696758675637598a387a3))).map Grid.toRows)
private def box27686_20_gram1128_run32 : Option (Grid 12) := box27686_20_gram1128_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1128_run32_eq : (box27686_20_gram1128_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696758675637598a387a3)) = box27686_20_gram1128_run32 := by decide +kernel

private theorem box27686_20_gram1128_run : box27686_20_gram1126_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b696758675637598a387a3a983867385739753a372a27195417621a3216321a94097402130321021a787a3615252a1a2715271983021306320321032a7a07380739143a371537143717031) = box27686_20_gram1128_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b696758675637598a387a3a983867385739753a372a27195417621a3216321a94097402130321021a787a3615252a1a2715271983021306320321032a7a07380739143a371537143717031 box27686_20_gram1128_run0_eq (box27686_20_gram1128_run32_eq)

def box27686_20_gram1128 : Tree 12 := .close 41 0x63b996b8b39898b696758675637598a387a3a983867385739753a372a27195417621a3216321a94097402130321021a787a3615252a1a2715271983021306320321032a7a07380739143a371537143717031
private theorem box27686_20_gram1128_checked : box27686_20_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1126_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1128_run (by decide +kernel)

def box27686_20_gram1126 : Tree 12 := .split 50 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2714051503121a75371a27184909830213032a78073507387a175a154a1a471a371 3 7 (106687073177002) box27686_20_gram1127 box27686_20_gram1128
private theorem box27686_20_gram1126_checked : box27686_20_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1118_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1126_run box27686_20_gram1126_left_eq box27686_20_gram1126_right_eq box27686_20_gram1127_checked box27686_20_gram1128_checked

def box27686_20_gram1118 : Tree 12 := .split 2 0xa2735471 1 10 (104582511931712) box27686_20_gram1119 box27686_20_gram1126
theorem box27686_20_gram1118_checked : box27686_20_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1104_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1118_run box27686_20_gram1118_left_eq box27686_20_gram1118_right_eq box27686_20_gram1119_checked box27686_20_gram1126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
