module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram1347_run : box27686_23_gram1331_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1331_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1331_right

private def box27686_23_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1331_right 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1347_left : Option (Grid 12) := box27686_23_gram1347_leftRows.map Grid.ofRows
private theorem box27686_23_gram1347_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1331_right 0 0 1 10 (105745263104631) false = box27686_23_gram1347_left := by decide +kernel

private def box27686_23_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1331_right 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1347_right : Option (Grid 12) := box27686_23_gram1347_rightRows.map Grid.ofRows
private theorem box27686_23_gram1347_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1331_right 0 0 1 10 (105745263104631) true = box27686_23_gram1347_right := by decide +kernel

private def box27686_23_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1347_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_23_gram1348_run0 : Option (Grid 12) := box27686_23_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1348_run0_eq : (box27686_23_gram1347_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_23_gram1348_run0 := by decide +kernel

private theorem box27686_23_gram1348_run : box27686_23_gram1347_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_23_gram1348_run0 :=
  box27686_23_gram1348_run0_eq

private def box27686_23_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1348_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1348_left : Option (Grid 12) := box27686_23_gram1348_leftRows.map Grid.ofRows
private theorem box27686_23_gram1348_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1348_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1348_left := by decide +kernel

private def box27686_23_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1348_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1348_right : Option (Grid 12) := box27686_23_gram1348_rightRows.map Grid.ofRows
private theorem box27686_23_gram1348_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1348_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1348_right := by decide +kernel

private def box27686_23_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1348_left.bind (run row27686Orientation.signs 8 0x63205273405132705073607253717031))).map Grid.toRows)
private def box27686_23_gram1349_run0 : Option (Grid 12) := box27686_23_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1349_run0_eq : (box27686_23_gram1348_left.bind (run row27686Orientation.signs 8 0x63205273405132705073607253717031)) = box27686_23_gram1349_run0 := by decide +kernel

private theorem box27686_23_gram1349_run : box27686_23_gram1348_left.bind (run row27686Orientation.signs 8 0x63205273405132705073607253717031) = box27686_23_gram1349_run0 :=
  box27686_23_gram1349_run0_eq

private def box27686_23_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1349_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1349_left : Option (Grid 12) := box27686_23_gram1349_leftRows.map Grid.ofRows
private theorem box27686_23_gram1349_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1349_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1349_left := by decide +kernel

private def box27686_23_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1349_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1349_right : Option (Grid 12) := box27686_23_gram1349_rightRows.map Grid.ofRows
private theorem box27686_23_gram1349_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1349_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1349_right := by decide +kernel

private def box27686_23_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1349_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759783867385738273984395435471537143719541762184a0983043a761a587a381732173a0738073a6537653a072635287a175a184a1a471a371637153717031))).map Grid.toRows)
private def box27686_23_gram1350_run0 : Option (Grid 12) := box27686_23_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1350_run0_eq : (box27686_23_gram1349_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759783867385738273984395435471537143719541762184a0983043a761a587a381732173a0738073a6537653a072635287a175a184a1a471a371637153717031)) = box27686_23_gram1350_run0 := by decide +kernel

private def box27686_23_gram1350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1350_run0.bind (run row27686Orientation.signs 6 0x826186b996b8967586756175))).map Grid.toRows)
private def box27686_23_gram1350_run32 : Option (Grid 12) := box27686_23_gram1350_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1350_run32_eq : (box27686_23_gram1350_run0.bind (run row27686Orientation.signs 6 0x826186b996b8967586756175)) = box27686_23_gram1350_run32 := by decide +kernel

private theorem box27686_23_gram1350_run : box27686_23_gram1349_left.bind (run row27686Orientation.signs 38 0x826186b996b89675867561759783867385738273984395435471537143719541762184a0983043a761a587a381732173a0738073a6537653a072635287a175a184a1a471a371637153717031) = box27686_23_gram1350_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826186b996b89675867561759783867385738273984395435471537143719541762184a0983043a761a587a381732173a0738073a6537653a072635287a175a184a1a471a371637153717031 box27686_23_gram1350_run0_eq (box27686_23_gram1350_run32_eq)

def box27686_23_gram1350 : Tree 12 := .close 38 0x826186b996b89675867561759783867385738273984395435471537143719541762184a0983043a761a587a381732173a0738073a6537653a072635287a175a184a1a471a371637153717031
private theorem box27686_23_gram1350_checked : box27686_23_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1349_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1350_run (by decide +kernel)

private def box27686_23_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1349_right.bind (run row27686Orientation.signs 32 0x96b898b696759753867195417621983096b88675617597838673857381732173807354715371762198a03270a94061a587a3a9832173a0738073a65376539143a072635287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1351_run0 : Option (Grid 12) := box27686_23_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1351_run0_eq : (box27686_23_gram1349_right.bind (run row27686Orientation.signs 32 0x96b898b696759753867195417621983096b88675617597838673857381732173807354715371762198a03270a94061a587a3a9832173a0738073a65376539143a072635287a175a1a471a3716371537143717031)) = box27686_23_gram1351_run0 := by decide +kernel

private def box27686_23_gram1351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1351_run0.bind (run row27686Orientation.signs 10 0x96b898b696759753867195417621983096b88675))).map Grid.toRows)
private def box27686_23_gram1351_run32 : Option (Grid 12) := box27686_23_gram1351_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1351_run32_eq : (box27686_23_gram1351_run0.bind (run row27686Orientation.signs 10 0x96b898b696759753867195417621983096b88675)) = box27686_23_gram1351_run32 := by decide +kernel

private theorem box27686_23_gram1351_run : box27686_23_gram1349_right.bind (run row27686Orientation.signs 42 0x96b898b696759753867195417621983096b88675617597838673857381732173807354715371762198a03270a94061a587a3a9832173a0738073a65376539143a072635287a175a1a471a3716371537143717031) = box27686_23_gram1351_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b696759753867195417621983096b88675617597838673857381732173807354715371762198a03270a94061a587a3a9832173a0738073a65376539143a072635287a175a1a471a3716371537143717031 box27686_23_gram1351_run0_eq (box27686_23_gram1351_run32_eq)

def box27686_23_gram1351 : Tree 12 := .close 42 0x96b898b696759753867195417621983096b88675617597838673857381732173807354715371762198a03270a94061a587a3a9832173a0738073a65376539143a072635287a175a1a471a3716371537143717031
private theorem box27686_23_gram1351_checked : box27686_23_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1349_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1351_run (by decide +kernel)

def box27686_23_gram1349 : Tree 12 := .split 8 0x63205273405132705073607253717031 1 7 (-31734926331189) box27686_23_gram1350 box27686_23_gram1351
private theorem box27686_23_gram1349_checked : box27686_23_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1348_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1349_run box27686_23_gram1349_left_eq box27686_23_gram1349_right_eq box27686_23_gram1350_checked box27686_23_gram1351_checked

private def box27686_23_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1348_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_23_gram1352_run0 : Option (Grid 12) := box27686_23_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1352_run0_eq : (box27686_23_gram1348_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_23_gram1352_run0 := by decide +kernel

private theorem box27686_23_gram1352_run : box27686_23_gram1348_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_23_gram1352_run0 :=
  box27686_23_gram1352_run0_eq

private def box27686_23_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1352_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1352_left : Option (Grid 12) := box27686_23_gram1352_leftRows.map Grid.ofRows
private theorem box27686_23_gram1352_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1352_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1352_left := by decide +kernel

private def box27686_23_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1352_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1352_right : Option (Grid 12) := box27686_23_gram1352_rightRows.map Grid.ofRows
private theorem box27686_23_gram1352_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1352_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1352_right := by decide +kernel

private def box27686_23_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1352_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031))).map Grid.toRows)
private def box27686_23_gram1353_run0 : Option (Grid 12) := box27686_23_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1353_run0_eq : (box27686_23_gram1352_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031)) = box27686_23_gram1353_run0 := by decide +kernel

private def box27686_23_gram1353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1353_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_23_gram1353_run32 : Option (Grid 12) := box27686_23_gram1353_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1353_run32_eq : (box27686_23_gram1353_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_23_gram1353_run32 := by decide +kernel

private theorem box27686_23_gram1353_run : box27686_23_gram1352_left.bind (run row27686Orientation.signs 36 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031) = box27686_23_gram1353_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031 box27686_23_gram1353_run0_eq (box27686_23_gram1353_run32_eq)

def box27686_23_gram1353 : Tree 12 := .close 36 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031
private theorem box27686_23_gram1353_checked : box27686_23_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1352_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1353_run (by decide +kernel)

private def box27686_23_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1352_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175867195417621983021a761a5a2738273817321738073a6537653914363525471537132709740632043a787a35273607275a1a3715371437197317031))).map Grid.toRows)
private def box27686_23_gram1354_run0 : Option (Grid 12) := box27686_23_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1354_run0_eq : (box27686_23_gram1352_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175867195417621983021a761a5a2738273817321738073a6537653914363525471537132709740632043a787a35273607275a1a3715371437197317031)) = box27686_23_gram1354_run0 := by decide +kernel

private def box27686_23_gram1354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1354_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6))).map Grid.toRows)
private def box27686_23_gram1354_run32 : Option (Grid 12) := box27686_23_gram1354_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1354_run32_eq : (box27686_23_gram1354_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6)) = box27686_23_gram1354_run32 := by decide +kernel

private theorem box27686_23_gram1354_run : box27686_23_gram1352_right.bind (run row27686Orientation.signs 36 0x826186b996b898b696756175867195417621983021a761a5a2738273817321738073a6537653914363525471537132709740632043a787a35273607275a1a3715371437197317031) = box27686_23_gram1354_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b898b696756175867195417621983021a761a5a2738273817321738073a6537653914363525471537132709740632043a787a35273607275a1a3715371437197317031 box27686_23_gram1354_run0_eq (box27686_23_gram1354_run32_eq)

def box27686_23_gram1354 : Tree 12 := .close 36 0x826186b996b898b696756175867195417621983021a761a5a2738273817321738073a6537653914363525471537132709740632043a787a35273607275a1a3715371437197317031
private theorem box27686_23_gram1354_checked : box27686_23_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1352_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1354_run (by decide +kernel)

def box27686_23_gram1352 : Tree 12 := .split 2 0x32707031 1 7 (-31734926331189) box27686_23_gram1353 box27686_23_gram1354
private theorem box27686_23_gram1352_checked : box27686_23_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1348_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1352_run box27686_23_gram1352_left_eq box27686_23_gram1352_right_eq box27686_23_gram1353_checked box27686_23_gram1354_checked

def box27686_23_gram1348 : Tree 12 := .split 3 0x75a154a1a471 3 7 (95777438773705) box27686_23_gram1349 box27686_23_gram1352
private theorem box27686_23_gram1348_checked : box27686_23_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1347_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1348_run box27686_23_gram1348_left_eq box27686_23_gram1348_right_eq box27686_23_gram1349_checked box27686_23_gram1352_checked

private def box27686_23_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1347_right.bind (run row27686Orientation.signs 6 0x84a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1355_run0 : Option (Grid 12) := box27686_23_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1355_run0_eq : (box27686_23_gram1347_right.bind (run row27686Orientation.signs 6 0x84a787a375a154a1a471a371)) = box27686_23_gram1355_run0 := by decide +kernel

private theorem box27686_23_gram1355_run : box27686_23_gram1347_right.bind (run row27686Orientation.signs 6 0x84a787a375a154a1a471a371) = box27686_23_gram1355_run0 :=
  box27686_23_gram1355_run0_eq

private def box27686_23_gram1355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1355_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1355_left : Option (Grid 12) := box27686_23_gram1355_leftRows.map Grid.ofRows
private theorem box27686_23_gram1355_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1355_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1355_left := by decide +kernel

private def box27686_23_gram1355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1355_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1355_right : Option (Grid 12) := box27686_23_gram1355_rightRows.map Grid.ofRows
private theorem box27686_23_gram1355_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1355_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1355_right := by decide +kernel

private def box27686_23_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1355_left.bind (run row27686Orientation.signs 10 0x6320527340515031327043a75073607253717031))).map Grid.toRows)
private def box27686_23_gram1356_run0 : Option (Grid 12) := box27686_23_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1356_run0_eq : (box27686_23_gram1355_left.bind (run row27686Orientation.signs 10 0x6320527340515031327043a75073607253717031)) = box27686_23_gram1356_run0 := by decide +kernel

private theorem box27686_23_gram1356_run : box27686_23_gram1355_left.bind (run row27686Orientation.signs 10 0x6320527340515031327043a75073607253717031) = box27686_23_gram1356_run0 :=
  box27686_23_gram1356_run0_eq

private def box27686_23_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1356_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1356_left : Option (Grid 12) := box27686_23_gram1356_leftRows.map Grid.ofRows
private theorem box27686_23_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1356_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1356_left := by decide +kernel

private def box27686_23_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1356_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1356_right : Option (Grid 12) := box27686_23_gram1356_rightRows.map Grid.ofRows
private theorem box27686_23_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1356_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1356_right := by decide +kernel

private def box27686_23_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1356_left.bind (run row27686Orientation.signs 32 0x6490648086b996b898b696758675867385738073607397539843647153719541854197314031762198a084a021a0a94021a764a561a5a67587a3a273a0738073a65376539143a072635275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1357_run0 : Option (Grid 12) := box27686_23_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1357_run0_eq : (box27686_23_gram1356_left.bind (run row27686Orientation.signs 32 0x6490648086b996b898b696758675867385738073607397539843647153719541854197314031762198a084a021a0a94021a764a561a5a67587a3a273a0738073a65376539143a072635275a1a4715471a3716371537143717031)) = box27686_23_gram1357_run0 := by decide +kernel

private def box27686_23_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1357_run0.bind (run row27686Orientation.signs 13 0x6490648086b996b898b696758675867385738073607397539843))).map Grid.toRows)
private def box27686_23_gram1357_run32 : Option (Grid 12) := box27686_23_gram1357_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1357_run32_eq : (box27686_23_gram1357_run0.bind (run row27686Orientation.signs 13 0x6490648086b996b898b696758675867385738073607397539843)) = box27686_23_gram1357_run32 := by decide +kernel

private theorem box27686_23_gram1357_run : box27686_23_gram1356_left.bind (run row27686Orientation.signs 45 0x6490648086b996b898b696758675867385738073607397539843647153719541854197314031762198a084a021a0a94021a764a561a5a67587a3a273a0738073a65376539143a072635275a1a4715471a3716371537143717031) = box27686_23_gram1357_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6490648086b996b898b696758675867385738073607397539843647153719541854197314031762198a084a021a0a94021a764a561a5a67587a3a273a0738073a65376539143a072635275a1a4715471a3716371537143717031 box27686_23_gram1357_run0_eq (box27686_23_gram1357_run32_eq)

def box27686_23_gram1357 : Tree 12 := .close 45 0x6490648086b996b898b696758675867385738073607397539843647153719541854197314031762198a084a021a0a94021a764a561a5a67587a3a273a0738073a65376539143a072635275a1a4715471a3716371537143717031
private theorem box27686_23_gram1357_checked : box27686_23_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1356_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1357_run (by decide +kernel)

private def box27686_23_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1356_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b882a721a798b696758675617598a38573a2738173807397538671857153719541762198a03270a940213032a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1358_run0 : Option (Grid 12) := box27686_23_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1358_run0_eq : (box27686_23_gram1356_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b882a721a798b696758675617598a38573a2738173807397538671857153719541762198a03270a940213032a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a371537143717031)) = box27686_23_gram1358_run0 := by decide +kernel

private def box27686_23_gram1358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1358_run0.bind (run row27686Orientation.signs 14 0x862182a0213086b996b882a721a798b696758675617598a38573a273))).map Grid.toRows)
private def box27686_23_gram1358_run32 : Option (Grid 12) := box27686_23_gram1358_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1358_run32_eq : (box27686_23_gram1358_run0.bind (run row27686Orientation.signs 14 0x862182a0213086b996b882a721a798b696758675617598a38573a273)) = box27686_23_gram1358_run32 := by decide +kernel

private theorem box27686_23_gram1358_run : box27686_23_gram1356_right.bind (run row27686Orientation.signs 46 0x862182a0213086b996b882a721a798b696758675617598a38573a2738173807397538671857153719541762198a03270a940213032a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a371537143717031) = box27686_23_gram1358_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a0213086b996b882a721a798b696758675617598a38573a2738173807397538671857153719541762198a03270a940213032a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a371537143717031 box27686_23_gram1358_run0_eq (box27686_23_gram1358_run32_eq)

def box27686_23_gram1358 : Tree 12 := .close 46 0x862182a0213086b996b882a721a798b696758675617598a38573a2738173807397538671857153719541762198a03270a940213032a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a371537143717031
private theorem box27686_23_gram1358_checked : box27686_23_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1356_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1358_run (by decide +kernel)

def box27686_23_gram1356 : Tree 12 := .split 10 0x6320527340515031327043a75073607253717031 1 7 (-31734926331189) box27686_23_gram1357 box27686_23_gram1358
private theorem box27686_23_gram1356_checked : box27686_23_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1355_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1356_run box27686_23_gram1356_left_eq box27686_23_gram1356_right_eq box27686_23_gram1357_checked box27686_23_gram1358_checked

private def box27686_23_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1355_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762161757621984061a5a62184a0974061a581739753a6537653635287a1405195412130632021a7a27352738073914350a15031327043a732a787a3a0735073a0726072a37153717031))).map Grid.toRows)
private def box27686_23_gram1359_run0 : Option (Grid 12) := box27686_23_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1359_run0_eq : (box27686_23_gram1355_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762161757621984061a5a62184a0974061a581739753a6537653635287a1405195412130632021a7a27352738073914350a15031327043a732a787a3a0735073a0726072a37153717031)) = box27686_23_gram1359_run0 := by decide +kernel

private def box27686_23_gram1359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1359_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696758671762161757621984061a5))).map Grid.toRows)
private def box27686_23_gram1359_run32 : Option (Grid 12) := box27686_23_gram1359_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1359_run32_eq : (box27686_23_gram1359_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696758671762161757621984061a5)) = box27686_23_gram1359_run32 := by decide +kernel

private theorem box27686_23_gram1359_run : box27686_23_gram1355_right.bind (run row27686Orientation.signs 42 0x86b996b898b696758671762161757621984061a5a62184a0974061a581739753a6537653635287a1405195412130632021a7a27352738073914350a15031327043a732a787a3a0735073a0726072a37153717031) = box27686_23_gram1359_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696758671762161757621984061a5a62184a0974061a581739753a6537653635287a1405195412130632021a7a27352738073914350a15031327043a732a787a3a0735073a0726072a37153717031 box27686_23_gram1359_run0_eq (box27686_23_gram1359_run32_eq)

def box27686_23_gram1359 : Tree 12 := .close 42 0x86b996b898b696758671762161757621984061a5a62184a0974061a581739753a6537653635287a1405195412130632021a7a27352738073914350a15031327043a732a787a3a0735073a0726072a37153717031
private theorem box27686_23_gram1359_checked : box27686_23_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1355_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1359_run (by decide +kernel)

def box27686_23_gram1355 : Tree 12 := .split 6 0x84a787a375a154a1a471a371 3 7 (95777438773705) box27686_23_gram1356 box27686_23_gram1359
private theorem box27686_23_gram1355_checked : box27686_23_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1347_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1355_run box27686_23_gram1355_left_eq box27686_23_gram1355_right_eq box27686_23_gram1356_checked box27686_23_gram1359_checked

def box27686_23_gram1347 : Tree 12 := .split 0 0x0 1 10 (105745263104631) box27686_23_gram1348 box27686_23_gram1355
theorem box27686_23_gram1347_checked : box27686_23_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1331_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1347_run box27686_23_gram1347_left_eq box27686_23_gram1347_right_eq box27686_23_gram1348_checked box27686_23_gram1355_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
