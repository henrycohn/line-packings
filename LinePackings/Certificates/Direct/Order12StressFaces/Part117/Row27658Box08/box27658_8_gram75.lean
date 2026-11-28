module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram55_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_8_gram75_run0 : Option (Grid 12) := box27658_8_gram75_run0Rows.map Grid.ofRows
private theorem box27658_8_gram75_run0_eq : (box27658_8_gram55_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_8_gram75_run0 := by decide +kernel

private theorem box27658_8_gram75_run : box27658_8_gram55_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_8_gram75_run0 :=
  box27658_8_gram75_run0_eq

private def box27658_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram75_run0 0 0 1 7 (-103116809605574) false).map Grid.toRows)
private def box27658_8_gram75_left : Option (Grid 12) := box27658_8_gram75_leftRows.map Grid.ofRows
private theorem box27658_8_gram75_left_eq : splitChild? row27658Orientation.signs box27658_8_gram75_run0 0 0 1 7 (-103116809605574) false = box27658_8_gram75_left := by decide +kernel

private def box27658_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram75_run0 0 0 1 7 (-103116809605574) true).map Grid.toRows)
private def box27658_8_gram75_right : Option (Grid 12) := box27658_8_gram75_rightRows.map Grid.ofRows
private theorem box27658_8_gram75_right_eq : splitChild? row27658Orientation.signs box27658_8_gram75_run0 0 0 1 7 (-103116809605574) true = box27658_8_gram75_right := by decide +kernel

private def box27658_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram75_left.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_8_gram76_run0 : Option (Grid 12) := box27658_8_gram76_run0Rows.map Grid.ofRows
private theorem box27658_8_gram76_run0_eq : (box27658_8_gram75_left.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_8_gram76_run0 := by decide +kernel

private theorem box27658_8_gram76_run : box27658_8_gram75_left.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_8_gram76_run0 :=
  box27658_8_gram76_run0_eq

private def box27658_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram76_run0 0 0 0 7 (101921112011968) false).map Grid.toRows)
private def box27658_8_gram76_left : Option (Grid 12) := box27658_8_gram76_leftRows.map Grid.ofRows
private theorem box27658_8_gram76_left_eq : splitChild? row27658Orientation.signs box27658_8_gram76_run0 0 0 0 7 (101921112011968) false = box27658_8_gram76_left := by decide +kernel

private def box27658_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram76_run0 0 0 0 7 (101921112011968) true).map Grid.toRows)
private def box27658_8_gram76_right : Option (Grid 12) := box27658_8_gram76_rightRows.map Grid.ofRows
private theorem box27658_8_gram76_right_eq : splitChild? row27658Orientation.signs box27658_8_gram76_run0 0 0 0 7 (101921112011968) true = box27658_8_gram76_right := by decide +kernel

private def box27658_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram76_left.bind (run row27658Orientation.signs 10 0x954090539540507353414031b384437132707310))).map Grid.toRows)
private def box27658_8_gram77_run0 : Option (Grid 12) := box27658_8_gram77_run0Rows.map Grid.ofRows
private theorem box27658_8_gram77_run0_eq : (box27658_8_gram76_left.bind (run row27658Orientation.signs 10 0x954090539540507353414031b384437132707310)) = box27658_8_gram77_run0 := by decide +kernel

private theorem box27658_8_gram77_run : box27658_8_gram76_left.bind (run row27658Orientation.signs 10 0x954090539540507353414031b384437132707310) = box27658_8_gram77_run0 :=
  box27658_8_gram77_run0_eq

private def box27658_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram77_run0 0 0 1 7 (-108894364977537) false).map Grid.toRows)
private def box27658_8_gram77_left : Option (Grid 12) := box27658_8_gram77_leftRows.map Grid.ofRows
private theorem box27658_8_gram77_left_eq : splitChild? row27658Orientation.signs box27658_8_gram77_run0 0 0 1 7 (-108894364977537) false = box27658_8_gram77_left := by decide +kernel

private def box27658_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram77_run0 0 0 1 7 (-108894364977537) true).map Grid.toRows)
private def box27658_8_gram77_right : Option (Grid 12) := box27658_8_gram77_rightRows.map Grid.ofRows
private theorem box27658_8_gram77_right_eq : splitChild? row27658Orientation.signs box27658_8_gram77_run0 0 0 1 7 (-108894364977537) true = box27658_8_gram77_right := by decide +kernel

private def box27658_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram77_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175b793b593b19352739173a763a263a753a352a261a351534197409540a3b9a9b6b6a5a165b384b593657382735273617321739053763254714371507140715341437032707310))).map Grid.toRows)
private def box27658_8_gram78_run0 : Option (Grid 12) := box27658_8_gram78_run0Rows.map Grid.ofRows
private theorem box27658_8_gram78_run0_eq : (box27658_8_gram77_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175b793b593b19352739173a763a263a753a352a261a351534197409540a3b9a9b6b6a5a165b384b593657382735273617321739053763254714371507140715341437032707310)) = box27658_8_gram78_run0 := by decide +kernel

private def box27658_8_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram78_run0.bind (run row27658Orientation.signs 11 0x21b8b1a7b287a796b7a5b2a5a975a175b793b593b193))).map Grid.toRows)
private def box27658_8_gram78_run32 : Option (Grid 12) := box27658_8_gram78_run32Rows.map Grid.ofRows
private theorem box27658_8_gram78_run32_eq : (box27658_8_gram78_run0.bind (run row27658Orientation.signs 11 0x21b8b1a7b287a796b7a5b2a5a975a175b793b593b193)) = box27658_8_gram78_run32 := by decide +kernel

private theorem box27658_8_gram78_run : box27658_8_gram77_left.bind (run row27658Orientation.signs 43 0x21b8b1a7b287a796b7a5b2a5a975a175b793b593b19352739173a763a263a753a352a261a351534197409540a3b9a9b6b6a5a165b384b593657382735273617321739053763254714371507140715341437032707310) = box27658_8_gram78_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x21b8b1a7b287a796b7a5b2a5a975a175b793b593b19352739173a763a263a753a352a261a351534197409540a3b9a9b6b6a5a165b384b593657382735273617321739053763254714371507140715341437032707310 box27658_8_gram78_run0_eq (box27658_8_gram78_run32_eq)

def box27658_8_gram78 : Tree 12 := .close 43 0x21b8b1a7b287a796b7a5b2a5a975a175b793b593b19352739173a763a263a753a352a261a351534197409540a3b9a9b6b6a5a165b384b593657382735273617321739053763254714371507140715341437032707310
private theorem box27658_8_gram78_checked : box27658_8_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram77_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram78_run (by decide +kernel)

private def box27658_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram77_right.bind (run row27658Orientation.signs 32 0x926565a3a352a3b9a296b352a950b2a5b593a052b290927097409540a296a9b6b6a5b593925390536532954065bab084b593b083527390535341504140319540b38490538471547143715071))).map Grid.toRows)
private def box27658_8_gram79_run0 : Option (Grid 12) := box27658_8_gram79_run0Rows.map Grid.ofRows
private theorem box27658_8_gram79_run0_eq : (box27658_8_gram77_right.bind (run row27658Orientation.signs 32 0x926565a3a352a3b9a296b352a950b2a5b593a052b290927097409540a296a9b6b6a5b593925390536532954065bab084b593b083527390535341504140319540b38490538471547143715071)) = box27658_8_gram79_run0 := by decide +kernel

private def box27658_8_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram79_run0.bind (run row27658Orientation.signs 6 0x926565a3a352a3b9a296b352))).map Grid.toRows)
private def box27658_8_gram79_run32 : Option (Grid 12) := box27658_8_gram79_run32Rows.map Grid.ofRows
private theorem box27658_8_gram79_run32_eq : (box27658_8_gram79_run0.bind (run row27658Orientation.signs 6 0x926565a3a352a3b9a296b352)) = box27658_8_gram79_run32 := by decide +kernel

private theorem box27658_8_gram79_run : box27658_8_gram77_right.bind (run row27658Orientation.signs 38 0x926565a3a352a3b9a296b352a950b2a5b593a052b290927097409540a296a9b6b6a5b593925390536532954065bab084b593b083527390535341504140319540b38490538471547143715071) = box27658_8_gram79_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x926565a3a352a3b9a296b352a950b2a5b593a052b290927097409540a296a9b6b6a5b593925390536532954065bab084b593b083527390535341504140319540b38490538471547143715071 box27658_8_gram79_run0_eq (box27658_8_gram79_run32_eq)

def box27658_8_gram79 : Tree 12 := .close 38 0x926565a3a352a3b9a296b352a950b2a5b593a052b290927097409540a296a9b6b6a5b593925390536532954065bab084b593b083527390535341504140319540b38490538471547143715071
private theorem box27658_8_gram79_checked : box27658_8_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram77_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram79_run (by decide +kernel)

def box27658_8_gram77 : Tree 12 := .split 10 0x954090539540507353414031b384437132707310 1 7 (-108894364977537) box27658_8_gram78 box27658_8_gram79
private theorem box27658_8_gram77_checked : box27658_8_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram77_run box27658_8_gram77_left_eq box27658_8_gram77_right_eq box27658_8_gram78_checked box27658_8_gram79_checked

private def box27658_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram76_right.bind (run row27658Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27658_8_gram80_run0 : Option (Grid 12) := box27658_8_gram80_run0Rows.map Grid.ofRows
private theorem box27658_8_gram80_run0_eq : (box27658_8_gram76_right.bind (run row27658Orientation.signs 1 0x7310)) = box27658_8_gram80_run0 := by decide +kernel

private theorem box27658_8_gram80_run : box27658_8_gram76_right.bind (run row27658Orientation.signs 1 0x7310) = box27658_8_gram80_run0 :=
  box27658_8_gram80_run0_eq

def box27658_8_gram80 : Tree 12 := .close 1 0x7310
private theorem box27658_8_gram80_checked : box27658_8_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram80_run (by decide +kernel)

def box27658_8_gram76 : Tree 12 := .split 3 0x435054715071 0 7 (101921112011968) box27658_8_gram77 box27658_8_gram80
private theorem box27658_8_gram76_checked : box27658_8_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram76_run box27658_8_gram76_left_eq box27658_8_gram76_right_eq box27658_8_gram77_checked box27658_8_gram80_checked

private def box27658_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram75_right.bind (run row27658Orientation.signs 6 0xb083b3848541435054715071))).map Grid.toRows)
private def box27658_8_gram81_run0 : Option (Grid 12) := box27658_8_gram81_run0Rows.map Grid.ofRows
private theorem box27658_8_gram81_run0_eq : (box27658_8_gram75_right.bind (run row27658Orientation.signs 6 0xb083b3848541435054715071)) = box27658_8_gram81_run0 := by decide +kernel

private theorem box27658_8_gram81_run : box27658_8_gram75_right.bind (run row27658Orientation.signs 6 0xb083b3848541435054715071) = box27658_8_gram81_run0 :=
  box27658_8_gram81_run0_eq

private def box27658_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram81_run0 0 0 0 7 (101921112011968) false).map Grid.toRows)
private def box27658_8_gram81_left : Option (Grid 12) := box27658_8_gram81_leftRows.map Grid.ofRows
private theorem box27658_8_gram81_left_eq : splitChild? row27658Orientation.signs box27658_8_gram81_run0 0 0 0 7 (101921112011968) false = box27658_8_gram81_left := by decide +kernel

private def box27658_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram81_run0 0 0 0 7 (101921112011968) true).map Grid.toRows)
private def box27658_8_gram81_right : Option (Grid 12) := box27658_8_gram81_rightRows.map Grid.ofRows
private theorem box27658_8_gram81_right_eq : splitChild? row27658Orientation.signs box27658_8_gram81_run0 0 0 0 7 (101921112011968) true = box27658_8_gram81_right := by decide +kernel

private theorem box27658_8_gram82_run : box27658_8_gram81_left.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram81_left :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram81_left

private def box27658_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram81_left 0 0 1 7 (-97339254233611) false).map Grid.toRows)
private def box27658_8_gram82_left : Option (Grid 12) := box27658_8_gram82_leftRows.map Grid.ofRows
private theorem box27658_8_gram82_left_eq : splitChild? row27658Orientation.signs box27658_8_gram81_left 0 0 1 7 (-97339254233611) false = box27658_8_gram82_left := by decide +kernel

private def box27658_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram81_left 0 0 1 7 (-97339254233611) true).map Grid.toRows)
private def box27658_8_gram82_right : Option (Grid 12) := box27658_8_gram82_rightRows.map Grid.ofRows
private theorem box27658_8_gram82_right_eq : splitChild? row27658Orientation.signs box27658_8_gram81_left 0 0 1 7 (-97339254233611) true = box27658_8_gram82_right := by decide +kernel

private def box27658_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram82_left.bind (run row27658Orientation.signs 20 0xb184b1934251917595409140865390535341403195402130b3848571847154714371507132707310))).map Grid.toRows)
private def box27658_8_gram83_run0 : Option (Grid 12) := box27658_8_gram83_run0Rows.map Grid.ofRows
private theorem box27658_8_gram83_run0_eq : (box27658_8_gram82_left.bind (run row27658Orientation.signs 20 0xb184b1934251917595409140865390535341403195402130b3848571847154714371507132707310)) = box27658_8_gram83_run0 := by decide +kernel

private theorem box27658_8_gram83_run : box27658_8_gram82_left.bind (run row27658Orientation.signs 20 0xb184b1934251917595409140865390535341403195402130b3848571847154714371507132707310) = box27658_8_gram83_run0 :=
  box27658_8_gram83_run0_eq

private def box27658_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram83_run0 0 0 0 7 (96228963610977) false).map Grid.toRows)
private def box27658_8_gram83_left : Option (Grid 12) := box27658_8_gram83_leftRows.map Grid.ofRows
private theorem box27658_8_gram83_left_eq : splitChild? row27658Orientation.signs box27658_8_gram83_run0 0 0 0 7 (96228963610977) false = box27658_8_gram83_left := by decide +kernel

private def box27658_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram83_run0 0 0 0 7 (96228963610977) true).map Grid.toRows)
private def box27658_8_gram83_right : Option (Grid 12) := box27658_8_gram83_rightRows.map Grid.ofRows
private theorem box27658_8_gram83_right_eq : splitChild? row27658Orientation.signs box27658_8_gram83_run0 0 0 0 7 (96228963610977) true = box27658_8_gram83_right := by decide +kernel

private def box27658_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram83_left.bind (run row27658Orientation.signs 32 0xb162b1526152b13265bab5a6b6a5b2a5a265b593b352b62165bab296b6a5b5939253b621954065bab296b6a5b284b5939253905365326132b28182715271427150715341b290217095402130b384b0848073507392534371407132707310))).map Grid.toRows)
private def box27658_8_gram84_run0 : Option (Grid 12) := box27658_8_gram84_run0Rows.map Grid.ofRows
private theorem box27658_8_gram84_run0_eq : (box27658_8_gram83_left.bind (run row27658Orientation.signs 32 0xb162b1526152b13265bab5a6b6a5b2a5a265b593b352b62165bab296b6a5b5939253b621954065bab296b6a5b284b5939253905365326132b28182715271427150715341b290217095402130b384b0848073507392534371407132707310)) = box27658_8_gram84_run0 := by decide +kernel

private def box27658_8_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram84_run0.bind (run row27658Orientation.signs 15 0xb162b1526152b13265bab5a6b6a5b2a5a265b593b352b62165bab296b6a5))).map Grid.toRows)
private def box27658_8_gram84_run32 : Option (Grid 12) := box27658_8_gram84_run32Rows.map Grid.ofRows
private theorem box27658_8_gram84_run32_eq : (box27658_8_gram84_run0.bind (run row27658Orientation.signs 15 0xb162b1526152b13265bab5a6b6a5b2a5a265b593b352b62165bab296b6a5)) = box27658_8_gram84_run32 := by decide +kernel

private theorem box27658_8_gram84_run : box27658_8_gram83_left.bind (run row27658Orientation.signs 47 0xb162b1526152b13265bab5a6b6a5b2a5a265b593b352b62165bab296b6a5b5939253b621954065bab296b6a5b284b5939253905365326132b28182715271427150715341b290217095402130b384b0848073507392534371407132707310) = box27658_8_gram84_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xb162b1526152b13265bab5a6b6a5b2a5a265b593b352b62165bab296b6a5b5939253b621954065bab296b6a5b284b5939253905365326132b28182715271427150715341b290217095402130b384b0848073507392534371407132707310 box27658_8_gram84_run0_eq (box27658_8_gram84_run32_eq)

def box27658_8_gram84 : Tree 12 := .close 47 0xb162b1526152b13265bab5a6b6a5b2a5a265b593b352b62165bab296b6a5b5939253b621954065bab296b6a5b284b5939253905365326132b28182715271427150715341b290217095402130b384b0848073507392534371407132707310
private theorem box27658_8_gram84_checked : box27658_8_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram83_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram84_run (by decide +kernel)

private def box27658_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram83_right.bind (run row27658Orientation.signs 32 0xb186b176b6a58675617576a365a3a753a352a3b9a9b6a296b6a5927065ba86b9a9b6b6a5b695b59365329840b7409740954065bab593b083527350739053867153414031862182709540b384617350739053763243718071507132707310))).map Grid.toRows)
private def box27658_8_gram85_run0 : Option (Grid 12) := box27658_8_gram85_run0Rows.map Grid.ofRows
private theorem box27658_8_gram85_run0_eq : (box27658_8_gram83_right.bind (run row27658Orientation.signs 32 0xb186b176b6a58675617576a365a3a753a352a3b9a9b6a296b6a5927065ba86b9a9b6b6a5b695b59365329840b7409740954065bab593b083527350739053867153414031862182709540b384617350739053763243718071507132707310)) = box27658_8_gram85_run0 := by decide +kernel

private def box27658_8_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram85_run0.bind (run row27658Orientation.signs 15 0xb186b176b6a58675617576a365a3a753a352a3b9a9b6a296b6a5927065ba))).map Grid.toRows)
private def box27658_8_gram85_run32 : Option (Grid 12) := box27658_8_gram85_run32Rows.map Grid.ofRows
private theorem box27658_8_gram85_run32_eq : (box27658_8_gram85_run0.bind (run row27658Orientation.signs 15 0xb186b176b6a58675617576a365a3a753a352a3b9a9b6a296b6a5927065ba)) = box27658_8_gram85_run32 := by decide +kernel

private theorem box27658_8_gram85_run : box27658_8_gram83_right.bind (run row27658Orientation.signs 47 0xb186b176b6a58675617576a365a3a753a352a3b9a9b6a296b6a5927065ba86b9a9b6b6a5b695b59365329840b7409740954065bab593b083527350739053867153414031862182709540b384617350739053763243718071507132707310) = box27658_8_gram85_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xb186b176b6a58675617576a365a3a753a352a3b9a9b6a296b6a5927065ba86b9a9b6b6a5b695b59365329840b7409740954065bab593b083527350739053867153414031862182709540b384617350739053763243718071507132707310 box27658_8_gram85_run0_eq (box27658_8_gram85_run32_eq)

def box27658_8_gram85 : Tree 12 := .close 47 0xb186b176b6a58675617576a365a3a753a352a3b9a9b6a296b6a5927065ba86b9a9b6b6a5b695b59365329840b7409740954065bab593b083527350739053867153414031862182709540b384617350739053763243718071507132707310
private theorem box27658_8_gram85_checked : box27658_8_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram83_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram85_run (by decide +kernel)

def box27658_8_gram83 : Tree 12 := .split 20 0xb184b1934251917595409140865390535341403195402130b3848571847154714371507132707310 0 7 (96228963610977) box27658_8_gram84 box27658_8_gram85
private theorem box27658_8_gram83_checked : box27658_8_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram82_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram83_run box27658_8_gram83_left_eq box27658_8_gram83_right_eq box27658_8_gram84_checked box27658_8_gram85_checked

private def box27658_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram82_right.bind (run row27658Orientation.signs 23 0xb19395409053954090539540217490535341427095409140b384b084507442538471547143715071407132707310))).map Grid.toRows)
private def box27658_8_gram86_run0 : Option (Grid 12) := box27658_8_gram86_run0Rows.map Grid.ofRows
private theorem box27658_8_gram86_run0_eq : (box27658_8_gram82_right.bind (run row27658Orientation.signs 23 0xb19395409053954090539540217490535341427095409140b384b084507442538471547143715071407132707310)) = box27658_8_gram86_run0 := by decide +kernel

private theorem box27658_8_gram86_run : box27658_8_gram82_right.bind (run row27658Orientation.signs 23 0xb19395409053954090539540217490535341427095409140b384b084507442538471547143715071407132707310) = box27658_8_gram86_run0 :=
  box27658_8_gram86_run0_eq

private def box27658_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram86_run0 0 0 0 7 (96228963610977) false).map Grid.toRows)
private def box27658_8_gram86_left : Option (Grid 12) := box27658_8_gram86_leftRows.map Grid.ofRows
private theorem box27658_8_gram86_left_eq : splitChild? row27658Orientation.signs box27658_8_gram86_run0 0 0 0 7 (96228963610977) false = box27658_8_gram86_left := by decide +kernel

private def box27658_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram86_run0 0 0 0 7 (96228963610977) true).map Grid.toRows)
private def box27658_8_gram86_right : Option (Grid 12) := box27658_8_gram86_rightRows.map Grid.ofRows
private theorem box27658_8_gram86_right_eq : splitChild? row27658Orientation.signs box27658_8_gram86_run0 0 0 0 7 (96228963610977) true = box27658_8_gram86_right := by decide +kernel

private def box27658_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram86_left.bind (run row27658Orientation.signs 32 0x965395626352954065ba92535341b621b540b296b284b184b084b19382738073925391526132b281437182715271427150714071b290927032709170217097407310))).map Grid.toRows)
private def box27658_8_gram87_run0 : Option (Grid 12) := box27658_8_gram87_run0Rows.map Grid.ofRows
private theorem box27658_8_gram87_run0_eq : (box27658_8_gram86_left.bind (run row27658Orientation.signs 32 0x965395626352954065ba92535341b621b540b296b284b184b084b19382738073925391526132b281437182715271427150714071b290927032709170217097407310)) = box27658_8_gram87_run0 := by decide +kernel

private def box27658_8_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram87_run0.bind (run row27658Orientation.signs 1 0x9653))).map Grid.toRows)
private def box27658_8_gram87_run32 : Option (Grid 12) := box27658_8_gram87_run32Rows.map Grid.ofRows
private theorem box27658_8_gram87_run32_eq : (box27658_8_gram87_run0.bind (run row27658Orientation.signs 1 0x9653)) = box27658_8_gram87_run32 := by decide +kernel

private theorem box27658_8_gram87_run : box27658_8_gram86_left.bind (run row27658Orientation.signs 33 0x965395626352954065ba92535341b621b540b296b284b184b084b19382738073925391526132b281437182715271427150714071b290927032709170217097407310) = box27658_8_gram87_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x965395626352954065ba92535341b621b540b296b284b184b084b19382738073925391526132b281437182715271427150714071b290927032709170217097407310 box27658_8_gram87_run0_eq (box27658_8_gram87_run32_eq)

def box27658_8_gram87 : Tree 12 := .close 33 0x965395626352954065ba92535341b621b540b296b284b184b084b19382738073925391526132b281437182715271427150714071b290927032709170217097407310
private theorem box27658_8_gram87_checked : box27658_8_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram86_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram87_run (by decide +kernel)

private def box27658_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram86_right.bind (run row27658Orientation.signs 32 0xb2a5a265b59365939562b352635292709740954065bab296b6a5b59392539053b621954065bab296b6a5b695b284b593925390536532534142709540b384b184b193917390536132b281437182715271507140715341b290437092703270217097407310))).map Grid.toRows)
private def box27658_8_gram88_run0 : Option (Grid 12) := box27658_8_gram88_run0Rows.map Grid.ofRows
private theorem box27658_8_gram88_run0_eq : (box27658_8_gram86_right.bind (run row27658Orientation.signs 32 0xb2a5a265b59365939562b352635292709740954065bab296b6a5b59392539053b621954065bab296b6a5b695b284b593925390536532534142709540b384b184b193917390536132b281437182715271507140715341b290437092703270217097407310)) = box27658_8_gram88_run0 := by decide +kernel

private def box27658_8_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram88_run0.bind (run row27658Orientation.signs 18 0xb2a5a265b59365939562b352635292709740954065bab296b6a5b59392539053b6219540))).map Grid.toRows)
private def box27658_8_gram88_run32 : Option (Grid 12) := box27658_8_gram88_run32Rows.map Grid.ofRows
private theorem box27658_8_gram88_run32_eq : (box27658_8_gram88_run0.bind (run row27658Orientation.signs 18 0xb2a5a265b59365939562b352635292709740954065bab296b6a5b59392539053b6219540)) = box27658_8_gram88_run32 := by decide +kernel

private theorem box27658_8_gram88_run : box27658_8_gram86_right.bind (run row27658Orientation.signs 50 0xb2a5a265b59365939562b352635292709740954065bab296b6a5b59392539053b621954065bab296b6a5b695b284b593925390536532534142709540b384b184b193917390536132b281437182715271507140715341b290437092703270217097407310) = box27658_8_gram88_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0xb2a5a265b59365939562b352635292709740954065bab296b6a5b59392539053b621954065bab296b6a5b695b284b593925390536532534142709540b384b184b193917390536132b281437182715271507140715341b290437092703270217097407310 box27658_8_gram88_run0_eq (box27658_8_gram88_run32_eq)

def box27658_8_gram88 : Tree 12 := .close 50 0xb2a5a265b59365939562b352635292709740954065bab296b6a5b59392539053b621954065bab296b6a5b695b284b593925390536532534142709540b384b184b193917390536132b281437182715271507140715341b290437092703270217097407310
private theorem box27658_8_gram88_checked : box27658_8_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram86_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram88_run (by decide +kernel)

def box27658_8_gram86 : Tree 12 := .split 23 0xb19395409053954090539540217490535341427095409140b384b084507442538471547143715071407132707310 0 7 (96228963610977) box27658_8_gram87 box27658_8_gram88
private theorem box27658_8_gram86_checked : box27658_8_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram86_run box27658_8_gram86_left_eq box27658_8_gram86_right_eq box27658_8_gram87_checked box27658_8_gram88_checked

def box27658_8_gram82 : Tree 12 := .split 0 0x0 1 7 (-97339254233611) box27658_8_gram83 box27658_8_gram86
private theorem box27658_8_gram82_checked : box27658_8_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram81_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram82_run box27658_8_gram82_left_eq box27658_8_gram82_right_eq box27658_8_gram83_checked box27658_8_gram86_checked

private def box27658_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram81_right.bind (run row27658Orientation.signs 8 0x53414031954043718071507121707310))).map Grid.toRows)
private def box27658_8_gram89_run0 : Option (Grid 12) := box27658_8_gram89_run0Rows.map Grid.ofRows
private theorem box27658_8_gram89_run0_eq : (box27658_8_gram81_right.bind (run row27658Orientation.signs 8 0x53414031954043718071507121707310)) = box27658_8_gram89_run0 := by decide +kernel

private theorem box27658_8_gram89_run : box27658_8_gram81_right.bind (run row27658Orientation.signs 8 0x53414031954043718071507121707310) = box27658_8_gram89_run0 :=
  box27658_8_gram89_run0_eq

private def box27658_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram89_run0 0 0 1 7 (-97339254233611) false).map Grid.toRows)
private def box27658_8_gram89_left : Option (Grid 12) := box27658_8_gram89_leftRows.map Grid.ofRows
private theorem box27658_8_gram89_left_eq : splitChild? row27658Orientation.signs box27658_8_gram89_run0 0 0 1 7 (-97339254233611) false = box27658_8_gram89_left := by decide +kernel

private def box27658_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram89_run0 0 0 1 7 (-97339254233611) true).map Grid.toRows)
private def box27658_8_gram89_right : Option (Grid 12) := box27658_8_gram89_rightRows.map Grid.ofRows
private theorem box27658_8_gram89_right_eq : splitChild? row27658Orientation.signs box27658_8_gram89_run0 0 0 1 7 (-97339254233611) true = box27658_8_gram89_right := by decide +kernel

private def box27658_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram89_left.bind (run row27658Orientation.signs 21 0x52a6a253a3b9a9b6b6a5b695b5936573527353419540b384507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_8_gram90_run0 : Option (Grid 12) := box27658_8_gram90_run0Rows.map Grid.ofRows
private theorem box27658_8_gram90_run0_eq : (box27658_8_gram89_left.bind (run row27658Orientation.signs 21 0x52a6a253a3b9a9b6b6a5b695b5936573527353419540b384507390537632547143715071407132707310)) = box27658_8_gram90_run0 := by decide +kernel

private theorem box27658_8_gram90_run : box27658_8_gram89_left.bind (run row27658Orientation.signs 21 0x52a6a253a3b9a9b6b6a5b695b5936573527353419540b384507390537632547143715071407132707310) = box27658_8_gram90_run0 :=
  box27658_8_gram90_run0_eq

def box27658_8_gram90 : Tree 12 := .close 21 0x52a6a253a3b9a9b6b6a5b695b5936573527353419540b384507390537632547143715071407132707310
private theorem box27658_8_gram90_checked : box27658_8_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram89_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram90_run (by decide +kernel)

private def box27658_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram89_right.bind (run row27658Orientation.signs 16 0x65bab59395409053954090535341504140319540b38485718471547143715071))).map Grid.toRows)
private def box27658_8_gram91_run0 : Option (Grid 12) := box27658_8_gram91_run0Rows.map Grid.ofRows
private theorem box27658_8_gram91_run0_eq : (box27658_8_gram89_right.bind (run row27658Orientation.signs 16 0x65bab59395409053954090535341504140319540b38485718471547143715071)) = box27658_8_gram91_run0 := by decide +kernel

private theorem box27658_8_gram91_run : box27658_8_gram89_right.bind (run row27658Orientation.signs 16 0x65bab59395409053954090535341504140319540b38485718471547143715071) = box27658_8_gram91_run0 :=
  box27658_8_gram91_run0_eq

private def box27658_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram91_run0 0 0 0 7 (107613260412959) false).map Grid.toRows)
private def box27658_8_gram91_left : Option (Grid 12) := box27658_8_gram91_leftRows.map Grid.ofRows
private theorem box27658_8_gram91_left_eq : splitChild? row27658Orientation.signs box27658_8_gram91_run0 0 0 0 7 (107613260412959) false = box27658_8_gram91_left := by decide +kernel

private def box27658_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram91_run0 0 0 0 7 (107613260412959) true).map Grid.toRows)
private def box27658_8_gram91_right : Option (Grid 12) := box27658_8_gram91_rightRows.map Grid.ofRows
private theorem box27658_8_gram91_right_eq : splitChild? row27658Orientation.signs box27658_8_gram91_run0 0 0 0 7 (107613260412959) true = box27658_8_gram91_right := by decide +kernel

private def box27658_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram91_left.bind (run row27658Orientation.signs 32 0x21baa1b8b1a7b287b187a796a296b7a5b2a5a975a875a175b193a763a753a352a3b9a9b6a296b6a5a351b790927065baa9b6b6a5b695a1659174b59365329740954065bab695b084b5935273905365326132534150414031b3845273617376324371827032707310))).map Grid.toRows)
private def box27658_8_gram92_run0 : Option (Grid 12) := box27658_8_gram92_run0Rows.map Grid.ofRows
private theorem box27658_8_gram92_run0_eq : (box27658_8_gram91_left.bind (run row27658Orientation.signs 32 0x21baa1b8b1a7b287b187a796a296b7a5b2a5a975a875a175b193a763a753a352a3b9a9b6a296b6a5a351b790927065baa9b6b6a5b695a1659174b59365329740954065bab695b084b5935273905365326132534150414031b3845273617376324371827032707310)) = box27658_8_gram92_run0 := by decide +kernel

private def box27658_8_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram92_run0.bind (run row27658Orientation.signs 20 0x21baa1b8b1a7b287b187a796a296b7a5b2a5a975a875a175b193a763a753a352a3b9a9b6a296b6a5))).map Grid.toRows)
private def box27658_8_gram92_run32 : Option (Grid 12) := box27658_8_gram92_run32Rows.map Grid.ofRows
private theorem box27658_8_gram92_run32_eq : (box27658_8_gram92_run0.bind (run row27658Orientation.signs 20 0x21baa1b8b1a7b287b187a796a296b7a5b2a5a975a875a175b193a763a753a352a3b9a9b6a296b6a5)) = box27658_8_gram92_run32 := by decide +kernel

private theorem box27658_8_gram92_run : box27658_8_gram91_left.bind (run row27658Orientation.signs 52 0x21baa1b8b1a7b287b187a796a296b7a5b2a5a975a875a175b193a763a753a352a3b9a9b6a296b6a5a351b790927065baa9b6b6a5b695a1659174b59365329740954065bab695b084b5935273905365326132534150414031b3845273617376324371827032707310) = box27658_8_gram92_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0x21baa1b8b1a7b287b187a796a296b7a5b2a5a975a875a175b193a763a753a352a3b9a9b6a296b6a5a351b790927065baa9b6b6a5b695a1659174b59365329740954065bab695b084b5935273905365326132534150414031b3845273617376324371827032707310 box27658_8_gram92_run0_eq (box27658_8_gram92_run32_eq)

def box27658_8_gram92 : Tree 12 := .close 52 0x21baa1b8b1a7b287b187a796a296b7a5b2a5a975a875a175b193a763a753a352a3b9a9b6a296b6a5a351b790927065baa9b6b6a5b695a1659174b59365329740954065bab695b084b5935273905365326132534150414031b3845273617376324371827032707310
private theorem box27658_8_gram92_checked : box27658_8_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram92_run (by decide +kernel)

private def box27658_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram91_right.bind (run row27658Orientation.signs 14 0x52a6a2536532a3b9a9b6b6a5b695b384657352737632437132707310))).map Grid.toRows)
private def box27658_8_gram93_run0 : Option (Grid 12) := box27658_8_gram93_run0Rows.map Grid.ofRows
private theorem box27658_8_gram93_run0_eq : (box27658_8_gram91_right.bind (run row27658Orientation.signs 14 0x52a6a2536532a3b9a9b6b6a5b695b384657352737632437132707310)) = box27658_8_gram93_run0 := by decide +kernel

private theorem box27658_8_gram93_run : box27658_8_gram91_right.bind (run row27658Orientation.signs 14 0x52a6a2536532a3b9a9b6b6a5b695b384657352737632437132707310) = box27658_8_gram93_run0 :=
  box27658_8_gram93_run0_eq

def box27658_8_gram93 : Tree 12 := .close 14 0x52a6a2536532a3b9a9b6b6a5b695b384657352737632437132707310
private theorem box27658_8_gram93_checked : box27658_8_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram93_run (by decide +kernel)

def box27658_8_gram91 : Tree 12 := .split 16 0x65bab59395409053954090535341504140319540b38485718471547143715071 0 7 (107613260412959) box27658_8_gram92 box27658_8_gram93
private theorem box27658_8_gram91_checked : box27658_8_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram89_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram91_run box27658_8_gram91_left_eq box27658_8_gram91_right_eq box27658_8_gram92_checked box27658_8_gram93_checked

def box27658_8_gram89 : Tree 12 := .split 8 0x53414031954043718071507121707310 1 7 (-97339254233611) box27658_8_gram90 box27658_8_gram91
private theorem box27658_8_gram89_checked : box27658_8_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram81_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram89_run box27658_8_gram89_left_eq box27658_8_gram89_right_eq box27658_8_gram90_checked box27658_8_gram91_checked

def box27658_8_gram81 : Tree 12 := .split 6 0xb083b3848541435054715071 0 7 (101921112011968) box27658_8_gram82 box27658_8_gram89
private theorem box27658_8_gram81_checked : box27658_8_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram81_run box27658_8_gram81_left_eq box27658_8_gram81_right_eq box27658_8_gram82_checked box27658_8_gram89_checked

def box27658_8_gram75 : Tree 12 := .split 1 0x8071 1 7 (-103116809605574) box27658_8_gram76 box27658_8_gram81
theorem box27658_8_gram75_checked : box27658_8_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram75_run box27658_8_gram75_left_eq box27658_8_gram75_right_eq box27658_8_gram76_checked box27658_8_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
