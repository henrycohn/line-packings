module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram57_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_9_gram81_run0 : Option (Grid 12) := box27658_9_gram81_run0Rows.map Grid.ofRows
private theorem box27658_9_gram81_run0_eq : (box27658_9_gram57_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_9_gram81_run0 := by decide +kernel

private theorem box27658_9_gram81_run : box27658_9_gram57_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_9_gram81_run0 :=
  box27658_9_gram81_run0_eq

private def box27658_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram81_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27658_9_gram81_left : Option (Grid 12) := box27658_9_gram81_leftRows.map Grid.ofRows
private theorem box27658_9_gram81_left_eq : splitChild? row27658Orientation.signs box27658_9_gram81_run0 0 0 1 7 (-103427988558199) false = box27658_9_gram81_left := by decide +kernel

private def box27658_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram81_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27658_9_gram81_right : Option (Grid 12) := box27658_9_gram81_rightRows.map Grid.ofRows
private theorem box27658_9_gram81_right_eq : splitChild? row27658Orientation.signs box27658_9_gram81_run0 0 0 1 7 (-103427988558199) true = box27658_9_gram81_right := by decide +kernel

private def box27658_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram81_left.bind (run row27658Orientation.signs 4 0x4350547182715071))).map Grid.toRows)
private def box27658_9_gram82_run0 : Option (Grid 12) := box27658_9_gram82_run0Rows.map Grid.ofRows
private theorem box27658_9_gram82_run0_eq : (box27658_9_gram81_left.bind (run row27658Orientation.signs 4 0x4350547182715071)) = box27658_9_gram82_run0 := by decide +kernel

private theorem box27658_9_gram82_run : box27658_9_gram81_left.bind (run row27658Orientation.signs 4 0x4350547182715071) = box27658_9_gram82_run0 :=
  box27658_9_gram82_run0_eq

private def box27658_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram82_run0 0 0 0 7 (102154704173667) false).map Grid.toRows)
private def box27658_9_gram82_left : Option (Grid 12) := box27658_9_gram82_leftRows.map Grid.ofRows
private theorem box27658_9_gram82_left_eq : splitChild? row27658Orientation.signs box27658_9_gram82_run0 0 0 0 7 (102154704173667) false = box27658_9_gram82_left := by decide +kernel

private def box27658_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram82_run0 0 0 0 7 (102154704173667) true).map Grid.toRows)
private def box27658_9_gram82_right : Option (Grid 12) := box27658_9_gram82_rightRows.map Grid.ofRows
private theorem box27658_9_gram82_right_eq : splitChild? row27658Orientation.signs box27658_9_gram82_run0 0 0 0 7 (102154704173667) true = box27658_9_gram82_right := by decide +kernel

private def box27658_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram82_left.bind (run row27658Orientation.signs 18 0x65bab593974095409053954050739053534140319540b384827361737632437132707310))).map Grid.toRows)
private def box27658_9_gram83_run0 : Option (Grid 12) := box27658_9_gram83_run0Rows.map Grid.ofRows
private theorem box27658_9_gram83_run0_eq : (box27658_9_gram82_left.bind (run row27658Orientation.signs 18 0x65bab593974095409053954050739053534140319540b384827361737632437132707310)) = box27658_9_gram83_run0 := by decide +kernel

private theorem box27658_9_gram83_run : box27658_9_gram82_left.bind (run row27658Orientation.signs 18 0x65bab593974095409053954050739053534140319540b384827361737632437132707310) = box27658_9_gram83_run0 :=
  box27658_9_gram83_run0_eq

private def box27658_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram83_run0 0 0 1 7 (-109150172965077) false).map Grid.toRows)
private def box27658_9_gram83_left : Option (Grid 12) := box27658_9_gram83_leftRows.map Grid.ofRows
private theorem box27658_9_gram83_left_eq : splitChild? row27658Orientation.signs box27658_9_gram83_run0 0 0 1 7 (-109150172965077) false = box27658_9_gram83_left := by decide +kernel

private def box27658_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram83_run0 0 0 1 7 (-109150172965077) true).map Grid.toRows)
private def box27658_9_gram83_right : Option (Grid 12) := box27658_9_gram83_rightRows.map Grid.ofRows
private theorem box27658_9_gram83_right_eq : splitChild? row27658Orientation.signs box27658_9_gram83_run0 0 0 1 7 (-109150172965077) true = box27658_9_gram83_right := by decide +kernel

private def box27658_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram83_left.bind (run row27658Orientation.signs 31 0xa26565a365735273a253a3527632a261534132707310a3b96397a9b6b6a5a165b384b5936573527361732173954376325471437153417031437032707310))).map Grid.toRows)
private def box27658_9_gram84_run0 : Option (Grid 12) := box27658_9_gram84_run0Rows.map Grid.ofRows
private theorem box27658_9_gram84_run0_eq : (box27658_9_gram83_left.bind (run row27658Orientation.signs 31 0xa26565a365735273a253a3527632a261534132707310a3b96397a9b6b6a5a165b384b5936573527361732173954376325471437153417031437032707310)) = box27658_9_gram84_run0 := by decide +kernel

private theorem box27658_9_gram84_run : box27658_9_gram83_left.bind (run row27658Orientation.signs 31 0xa26565a365735273a253a3527632a261534132707310a3b96397a9b6b6a5a165b384b5936573527361732173954376325471437153417031437032707310) = box27658_9_gram84_run0 :=
  box27658_9_gram84_run0_eq

def box27658_9_gram84 : Tree 12 := .close 31 0xa26565a365735273a253a3527632a261534132707310a3b96397a9b6b6a5a165b384b5936573527361732173954376325471437153417031437032707310
private theorem box27658_9_gram84_checked : box27658_9_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram83_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram84_run (by decide +kernel)

private def box27658_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram83_right.bind (run row27658Orientation.signs 32 0xb253b5a2b287a296b7a5b2a5a975b593a763a263a753a3529540a3b9a9b6a296b6a5a351b79065baa9b6b6a5a165b593925390539740954065bab6a5b593b0836573527390535341504140319540b384547143715071))).map Grid.toRows)
private def box27658_9_gram85_run0 : Option (Grid 12) := box27658_9_gram85_run0Rows.map Grid.ofRows
private theorem box27658_9_gram85_run0_eq : (box27658_9_gram83_right.bind (run row27658Orientation.signs 32 0xb253b5a2b287a296b7a5b2a5a975b593a763a263a753a3529540a3b9a9b6a296b6a5a351b79065baa9b6b6a5a165b593925390539740954065bab6a5b593b0836573527390535341504140319540b384547143715071)) = box27658_9_gram85_run0 := by decide +kernel

private def box27658_9_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram85_run0.bind (run row27658Orientation.signs 11 0xb253b5a2b287a296b7a5b2a5a975b593a763a263a753))).map Grid.toRows)
private def box27658_9_gram85_run32 : Option (Grid 12) := box27658_9_gram85_run32Rows.map Grid.ofRows
private theorem box27658_9_gram85_run32_eq : (box27658_9_gram85_run0.bind (run row27658Orientation.signs 11 0xb253b5a2b287a296b7a5b2a5a975b593a763a263a753)) = box27658_9_gram85_run32 := by decide +kernel

private theorem box27658_9_gram85_run : box27658_9_gram83_right.bind (run row27658Orientation.signs 43 0xb253b5a2b287a296b7a5b2a5a975b593a763a263a753a3529540a3b9a9b6a296b6a5a351b79065baa9b6b6a5a165b593925390539740954065bab6a5b593b0836573527390535341504140319540b384547143715071) = box27658_9_gram85_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0xb253b5a2b287a296b7a5b2a5a975b593a763a263a753a3529540a3b9a9b6a296b6a5a351b79065baa9b6b6a5a165b593925390539740954065bab6a5b593b0836573527390535341504140319540b384547143715071 box27658_9_gram85_run0_eq (box27658_9_gram85_run32_eq)

def box27658_9_gram85 : Tree 12 := .close 43 0xb253b5a2b287a296b7a5b2a5a975b593a763a263a753a3529540a3b9a9b6a296b6a5a351b79065baa9b6b6a5a165b593925390539740954065bab6a5b593b0836573527390535341504140319540b384547143715071
private theorem box27658_9_gram85_checked : box27658_9_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram83_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram85_run (by decide +kernel)

def box27658_9_gram83 : Tree 12 := .split 18 0x65bab593974095409053954050739053534140319540b384827361737632437132707310 1 7 (-109150172965077) box27658_9_gram84 box27658_9_gram85
private theorem box27658_9_gram83_checked : box27658_9_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram83_run box27658_9_gram83_left_eq box27658_9_gram83_right_eq box27658_9_gram84_checked box27658_9_gram85_checked

private def box27658_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram82_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_9_gram86_run0 : Option (Grid 12) := box27658_9_gram86_run0Rows.map Grid.ofRows
private theorem box27658_9_gram86_run0_eq : (box27658_9_gram82_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_9_gram86_run0 := by decide +kernel

private theorem box27658_9_gram86_run : box27658_9_gram82_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_9_gram86_run0 :=
  box27658_9_gram86_run0_eq

def box27658_9_gram86 : Tree 12 := .close 1 0x7210
private theorem box27658_9_gram86_checked : box27658_9_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram86_run (by decide +kernel)

def box27658_9_gram82 : Tree 12 := .split 4 0x4350547182715071 0 7 (102154704173667) box27658_9_gram83 box27658_9_gram86
private theorem box27658_9_gram82_checked : box27658_9_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram82_run box27658_9_gram82_left_eq box27658_9_gram82_right_eq box27658_9_gram83_checked box27658_9_gram86_checked

private def box27658_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram81_right.bind (run row27658Orientation.signs 6 0xb083b3848541435054715071))).map Grid.toRows)
private def box27658_9_gram87_run0 : Option (Grid 12) := box27658_9_gram87_run0Rows.map Grid.ofRows
private theorem box27658_9_gram87_run0_eq : (box27658_9_gram81_right.bind (run row27658Orientation.signs 6 0xb083b3848541435054715071)) = box27658_9_gram87_run0 := by decide +kernel

private theorem box27658_9_gram87_run : box27658_9_gram81_right.bind (run row27658Orientation.signs 6 0xb083b3848541435054715071) = box27658_9_gram87_run0 :=
  box27658_9_gram87_run0_eq

private def box27658_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram87_run0 0 0 0 7 (102154704173667) false).map Grid.toRows)
private def box27658_9_gram87_left : Option (Grid 12) := box27658_9_gram87_leftRows.map Grid.ofRows
private theorem box27658_9_gram87_left_eq : splitChild? row27658Orientation.signs box27658_9_gram87_run0 0 0 0 7 (102154704173667) false = box27658_9_gram87_left := by decide +kernel

private def box27658_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram87_run0 0 0 0 7 (102154704173667) true).map Grid.toRows)
private def box27658_9_gram87_right : Option (Grid 12) := box27658_9_gram87_rightRows.map Grid.ofRows
private theorem box27658_9_gram87_right_eq : splitChild? row27658Orientation.signs box27658_9_gram87_run0 0 0 0 7 (102154704173667) true = box27658_9_gram87_right := by decide +kernel

private theorem box27658_9_gram88_run : box27658_9_gram87_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram87_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram87_left

private def box27658_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram87_left 0 0 1 7 (-97705804151322) false).map Grid.toRows)
private def box27658_9_gram88_left : Option (Grid 12) := box27658_9_gram88_leftRows.map Grid.ofRows
private theorem box27658_9_gram88_left_eq : splitChild? row27658Orientation.signs box27658_9_gram87_left 0 0 1 7 (-97705804151322) false = box27658_9_gram88_left := by decide +kernel

private def box27658_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram87_left 0 0 1 7 (-97705804151322) true).map Grid.toRows)
private def box27658_9_gram88_right : Option (Grid 12) := box27658_9_gram88_rightRows.map Grid.ofRows
private theorem box27658_9_gram88_right_eq : splitChild? row27658Orientation.signs box27658_9_gram87_left 0 0 1 7 (-97705804151322) true = box27658_9_gram88_right := by decide +kernel

private def box27658_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram88_left.bind (run row27658Orientation.signs 24 0x65bab5939053954090539540b184b1939173905397409540914090535341504140319540b38484715471437150717310))).map Grid.toRows)
private def box27658_9_gram89_run0 : Option (Grid 12) := box27658_9_gram89_run0Rows.map Grid.ofRows
private theorem box27658_9_gram89_run0_eq : (box27658_9_gram88_left.bind (run row27658Orientation.signs 24 0x65bab5939053954090539540b184b1939173905397409540914090535341504140319540b38484715471437150717310)) = box27658_9_gram89_run0 := by decide +kernel

private theorem box27658_9_gram89_run : box27658_9_gram88_left.bind (run row27658Orientation.signs 24 0x65bab5939053954090539540b184b1939173905397409540914090535341504140319540b38484715471437150717310) = box27658_9_gram89_run0 :=
  box27658_9_gram89_run0_eq

private def box27658_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram89_run0 0 0 0 7 (96523468651399) false).map Grid.toRows)
private def box27658_9_gram89_left : Option (Grid 12) := box27658_9_gram89_leftRows.map Grid.ofRows
private theorem box27658_9_gram89_left_eq : splitChild? row27658Orientation.signs box27658_9_gram89_run0 0 0 0 7 (96523468651399) false = box27658_9_gram89_left := by decide +kernel

private def box27658_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram89_run0 0 0 0 7 (96523468651399) true).map Grid.toRows)
private def box27658_9_gram89_right : Option (Grid 12) := box27658_9_gram89_rightRows.map Grid.ofRows
private theorem box27658_9_gram89_right_eq : splitChild? row27658Orientation.signs box27658_9_gram89_run0 0 0 0 7 (96523468651399) true = box27658_9_gram89_right := by decide +kernel

private def box27658_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram89_left.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b6a5b593b352b62165bab2a5a265b5936152b621954065bab296b6a5b5939053b6219270954065bab296b6a5b59392539053b62192709740954065bab296b6a5b5939253905365326132b2818271527150715341b29092702170974095402130b384b08450734371407132707310))).map Grid.toRows)
private def box27658_9_gram90_run0 : Option (Grid 12) := box27658_9_gram90_run0Rows.map Grid.ofRows
private theorem box27658_9_gram90_run0_eq : (box27658_9_gram89_left.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b6a5b593b352b62165bab2a5a265b5936152b621954065bab296b6a5b5939053b6219270954065bab296b6a5b59392539053b62192709740954065bab296b6a5b5939253905365326132b2818271527150715341b29092702170974095402130b384b08450734371407132707310)) = box27658_9_gram90_run0 := by decide +kernel

private def box27658_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram90_run0.bind (run row27658Orientation.signs 27 0x9563635265bab5a6b6a5b593b352b62165bab2a5a265b5936152b621954065bab296b6a5b5939053b6219270954065bab296b6a5b593))).map Grid.toRows)
private def box27658_9_gram90_run32 : Option (Grid 12) := box27658_9_gram90_run32Rows.map Grid.ofRows
private theorem box27658_9_gram90_run32_eq : (box27658_9_gram90_run0.bind (run row27658Orientation.signs 27 0x9563635265bab5a6b6a5b593b352b62165bab2a5a265b5936152b621954065bab296b6a5b5939053b6219270954065bab296b6a5b593)) = box27658_9_gram90_run32 := by decide +kernel

private theorem box27658_9_gram90_run : box27658_9_gram89_left.bind (run row27658Orientation.signs 59 0x9563635265bab5a6b6a5b593b352b62165bab2a5a265b5936152b621954065bab296b6a5b5939053b6219270954065bab296b6a5b59392539053b62192709740954065bab296b6a5b5939253905365326132b2818271527150715341b29092702170974095402130b384b08450734371407132707310) = box27658_9_gram90_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0x9563635265bab5a6b6a5b593b352b62165bab2a5a265b5936152b621954065bab296b6a5b5939053b6219270954065bab296b6a5b59392539053b62192709740954065bab296b6a5b5939253905365326132b2818271527150715341b29092702170974095402130b384b08450734371407132707310 box27658_9_gram90_run0_eq (box27658_9_gram90_run32_eq)

def box27658_9_gram90 : Tree 12 := .close 59 0x9563635265bab5a6b6a5b593b352b62165bab2a5a265b5936152b621954065bab296b6a5b5939053b6219270954065bab296b6a5b59392539053b62192709740954065bab296b6a5b5939253905365326132b2818271527150715341b29092702170974095402130b384b08450734371407132707310
private theorem box27658_9_gram90_checked : box27658_9_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram89_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram90_run (by decide +kernel)

private def box27658_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram89_right.bind (run row27658Orientation.signs 32 0xa07676a5a075a765a065a0b465a3b083a763a753a453b352a3526352a0526052a45165baa3b9a3976097a9b6b6a5b2a5b695a265a165b5936532954065bab6a5b695b593527350739053653253414031b290927097409540b384b0845273617350739053763243718071507132707310))).map Grid.toRows)
private def box27658_9_gram91_run0 : Option (Grid 12) := box27658_9_gram91_run0Rows.map Grid.ofRows
private theorem box27658_9_gram91_run0_eq : (box27658_9_gram89_right.bind (run row27658Orientation.signs 32 0xa07676a5a075a765a065a0b465a3b083a763a753a453b352a3526352a0526052a45165baa3b9a3976097a9b6b6a5b2a5b695a265a165b5936532954065bab6a5b695b593527350739053653253414031b290927097409540b384b0845273617350739053763243718071507132707310)) = box27658_9_gram91_run0 := by decide +kernel

private def box27658_9_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram91_run0.bind (run row27658Orientation.signs 24 0xa07676a5a075a765a065a0b465a3b083a763a753a453b352a3526352a0526052a45165baa3b9a3976097a9b6b6a5b2a5))).map Grid.toRows)
private def box27658_9_gram91_run32 : Option (Grid 12) := box27658_9_gram91_run32Rows.map Grid.ofRows
private theorem box27658_9_gram91_run32_eq : (box27658_9_gram91_run0.bind (run row27658Orientation.signs 24 0xa07676a5a075a765a065a0b465a3b083a763a753a453b352a3526352a0526052a45165baa3b9a3976097a9b6b6a5b2a5)) = box27658_9_gram91_run32 := by decide +kernel

private theorem box27658_9_gram91_run : box27658_9_gram89_right.bind (run row27658Orientation.signs 56 0xa07676a5a075a765a065a0b465a3b083a763a753a453b352a3526352a0526052a45165baa3b9a3976097a9b6b6a5b2a5b695a265a165b5936532954065bab6a5b695b593527350739053653253414031b290927097409540b384b0845273617350739053763243718071507132707310) = box27658_9_gram91_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0xa07676a5a075a765a065a0b465a3b083a763a753a453b352a3526352a0526052a45165baa3b9a3976097a9b6b6a5b2a5b695a265a165b5936532954065bab6a5b695b593527350739053653253414031b290927097409540b384b0845273617350739053763243718071507132707310 box27658_9_gram91_run0_eq (box27658_9_gram91_run32_eq)

def box27658_9_gram91 : Tree 12 := .close 56 0xa07676a5a075a765a065a0b465a3b083a763a753a453b352a3526352a0526052a45165baa3b9a3976097a9b6b6a5b2a5b695a265a165b5936532954065bab6a5b695b593527350739053653253414031b290927097409540b384b0845273617350739053763243718071507132707310
private theorem box27658_9_gram91_checked : box27658_9_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram89_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram91_run (by decide +kernel)

def box27658_9_gram89 : Tree 12 := .split 24 0x65bab5939053954090539540b184b1939173905397409540914090535341504140319540b38484715471437150717310 0 7 (96523468651399) box27658_9_gram90 box27658_9_gram91
private theorem box27658_9_gram89_checked : box27658_9_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram88_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram89_run box27658_9_gram89_left_eq box27658_9_gram89_right_eq box27658_9_gram90_checked box27658_9_gram91_checked

private def box27658_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram88_right.bind (run row27658Orientation.signs 18 0x2174b19390535341427095409140b384b084507442538471547143715071407132707310))).map Grid.toRows)
private def box27658_9_gram92_run0 : Option (Grid 12) := box27658_9_gram92_run0Rows.map Grid.ofRows
private theorem box27658_9_gram92_run0_eq : (box27658_9_gram88_right.bind (run row27658Orientation.signs 18 0x2174b19390535341427095409140b384b084507442538471547143715071407132707310)) = box27658_9_gram92_run0 := by decide +kernel

private theorem box27658_9_gram92_run : box27658_9_gram88_right.bind (run row27658Orientation.signs 18 0x2174b19390535341427095409140b384b084507442538471547143715071407132707310) = box27658_9_gram92_run0 :=
  box27658_9_gram92_run0_eq

private def box27658_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram92_run0 0 0 0 7 (96523468651399) false).map Grid.toRows)
private def box27658_9_gram92_left : Option (Grid 12) := box27658_9_gram92_leftRows.map Grid.ofRows
private theorem box27658_9_gram92_left_eq : splitChild? row27658Orientation.signs box27658_9_gram92_run0 0 0 0 7 (96523468651399) false = box27658_9_gram92_left := by decide +kernel

private def box27658_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram92_run0 0 0 0 7 (96523468651399) true).map Grid.toRows)
private def box27658_9_gram92_right : Option (Grid 12) := box27658_9_gram92_rightRows.map Grid.ofRows
private theorem box27658_9_gram92_right_eq : splitChild? row27658Orientation.signs box27658_9_gram92_run0 0 0 0 7 (96523468651399) true = box27658_9_gram92_right := by decide +kernel

private def box27658_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram92_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5b184b593819386739562b352635261529870b7409740954065ba86b9b296b0849174b5939253905365325341b621862198708470984097409540b296b384b284b184b1938273917380739253867276326132b281437182715271427150714071b290927032709170217097407310))).map Grid.toRows)
private def box27658_9_gram93_run0 : Option (Grid 12) := box27658_9_gram93_run0Rows.map Grid.ofRows
private theorem box27658_9_gram93_run0_eq : (box27658_9_gram92_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5b184b593819386739562b352635261529870b7409740954065ba86b9b296b0849174b5939253905365325341b621862198708470984097409540b296b384b284b184b1938273917380739253867276326132b281437182715271427150714071b290927032709170217097407310)) = box27658_9_gram93_run0 := by decide +kernel

private def box27658_9_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram93_run0.bind (run row27658Orientation.signs 26 0xb186b176b6a5b184b593819386739562b352635261529870b7409740954065ba86b9b296b0849174b5939253905365325341b621))).map Grid.toRows)
private def box27658_9_gram93_run32 : Option (Grid 12) := box27658_9_gram93_run32Rows.map Grid.ofRows
private theorem box27658_9_gram93_run32_eq : (box27658_9_gram93_run0.bind (run row27658Orientation.signs 26 0xb186b176b6a5b184b593819386739562b352635261529870b7409740954065ba86b9b296b0849174b5939253905365325341b621)) = box27658_9_gram93_run32 := by decide +kernel

private theorem box27658_9_gram93_run : box27658_9_gram92_left.bind (run row27658Orientation.signs 58 0xb186b176b6a5b184b593819386739562b352635261529870b7409740954065ba86b9b296b0849174b5939253905365325341b621862198708470984097409540b296b384b284b184b1938273917380739253867276326132b281437182715271427150714071b290927032709170217097407310) = box27658_9_gram93_run32 :=
  run_from_eq row27658Orientation.signs 32 26 0xb186b176b6a5b184b593819386739562b352635261529870b7409740954065ba86b9b296b0849174b5939253905365325341b621862198708470984097409540b296b384b284b184b1938273917380739253867276326132b281437182715271427150714071b290927032709170217097407310 box27658_9_gram93_run0_eq (box27658_9_gram93_run32_eq)

def box27658_9_gram93 : Tree 12 := .close 58 0xb186b176b6a5b184b593819386739562b352635261529870b7409740954065ba86b9b296b0849174b5939253905365325341b621862198708470984097409540b296b384b284b184b1938273917380739253867276326132b281437182715271427150714071b290927032709170217097407310
private theorem box27658_9_gram93_checked : box27658_9_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram92_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram93_run (by decide +kernel)

private def box27658_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram92_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b593b1a2b352a152b62165bab2a5a2656152b62165bab296b6a5b621954065bab296b6a5b695b593925390539540b284905365326132b2818271527150715341b2909270427021709540b384b18421745074b19391734371507140714270327097407310))).map Grid.toRows)
private def box27658_9_gram94_run0 : Option (Grid 12) := box27658_9_gram94_run0Rows.map Grid.ofRows
private theorem box27658_9_gram94_run0_eq : (box27658_9_gram92_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b593b1a2b352a152b62165bab2a5a2656152b62165bab296b6a5b621954065bab296b6a5b695b593925390539540b284905365326132b2818271527150715341b2909270427021709540b384b18421745074b19391734371507140714270327097407310)) = box27658_9_gram94_run0 := by decide +kernel

private def box27658_9_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram94_run0.bind (run row27658Orientation.signs 22 0x21b8b296b6a59265b593b1a2b352a152b62165bab2a5a2656152b62165bab296b6a5b621954065bab296b6a5))).map Grid.toRows)
private def box27658_9_gram94_run32 : Option (Grid 12) := box27658_9_gram94_run32Rows.map Grid.ofRows
private theorem box27658_9_gram94_run32_eq : (box27658_9_gram94_run0.bind (run row27658Orientation.signs 22 0x21b8b296b6a59265b593b1a2b352a152b62165bab2a5a2656152b62165bab296b6a5b621954065bab296b6a5)) = box27658_9_gram94_run32 := by decide +kernel

private theorem box27658_9_gram94_run : box27658_9_gram92_right.bind (run row27658Orientation.signs 54 0x21b8b296b6a59265b593b1a2b352a152b62165bab2a5a2656152b62165bab296b6a5b621954065bab296b6a5b695b593925390539540b284905365326132b2818271527150715341b2909270427021709540b384b18421745074b19391734371507140714270327097407310) = box27658_9_gram94_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x21b8b296b6a59265b593b1a2b352a152b62165bab2a5a2656152b62165bab296b6a5b621954065bab296b6a5b695b593925390539540b284905365326132b2818271527150715341b2909270427021709540b384b18421745074b19391734371507140714270327097407310 box27658_9_gram94_run0_eq (box27658_9_gram94_run32_eq)

def box27658_9_gram94 : Tree 12 := .close 54 0x21b8b296b6a59265b593b1a2b352a152b62165bab2a5a2656152b62165bab296b6a5b621954065bab296b6a5b695b593925390539540b284905365326132b2818271527150715341b2909270427021709540b384b18421745074b19391734371507140714270327097407310
private theorem box27658_9_gram94_checked : box27658_9_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram94_run (by decide +kernel)

def box27658_9_gram92 : Tree 12 := .split 18 0x2174b19390535341427095409140b384b084507442538471547143715071407132707310 0 7 (96523468651399) box27658_9_gram93 box27658_9_gram94
private theorem box27658_9_gram92_checked : box27658_9_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram88_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram92_run box27658_9_gram92_left_eq box27658_9_gram92_right_eq box27658_9_gram93_checked box27658_9_gram94_checked

def box27658_9_gram88 : Tree 12 := .split 0 0x0 1 7 (-97705804151322) box27658_9_gram89 box27658_9_gram92
private theorem box27658_9_gram88_checked : box27658_9_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram87_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram88_run box27658_9_gram88_left_eq box27658_9_gram88_right_eq box27658_9_gram89_checked box27658_9_gram92_checked

private def box27658_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram87_right.bind (run row27658Orientation.signs 11 0x95405341403186727632437180715071827032707310))).map Grid.toRows)
private def box27658_9_gram95_run0 : Option (Grid 12) := box27658_9_gram95_run0Rows.map Grid.ofRows
private theorem box27658_9_gram95_run0_eq : (box27658_9_gram87_right.bind (run row27658Orientation.signs 11 0x95405341403186727632437180715071827032707310)) = box27658_9_gram95_run0 := by decide +kernel

private theorem box27658_9_gram95_run : box27658_9_gram87_right.bind (run row27658Orientation.signs 11 0x95405341403186727632437180715071827032707310) = box27658_9_gram95_run0 :=
  box27658_9_gram95_run0_eq

private def box27658_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram95_run0 0 0 1 7 (-97705804151322) false).map Grid.toRows)
private def box27658_9_gram95_left : Option (Grid 12) := box27658_9_gram95_leftRows.map Grid.ofRows
private theorem box27658_9_gram95_left_eq : splitChild? row27658Orientation.signs box27658_9_gram95_run0 0 0 1 7 (-97705804151322) false = box27658_9_gram95_left := by decide +kernel

private def box27658_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram95_run0 0 0 1 7 (-97705804151322) true).map Grid.toRows)
private def box27658_9_gram95_right : Option (Grid 12) := box27658_9_gram95_rightRows.map Grid.ofRows
private theorem box27658_9_gram95_right_eq : splitChild? row27658Orientation.signs box27658_9_gram95_run0 0 0 1 7 (-97705804151322) true = box27658_9_gram95_right := by decide +kernel

private def box27658_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram95_left.bind (run row27658Orientation.signs 24 0x95636352954065bab6a5b695b5936573527390535341504140319540b384507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_9_gram96_run0 : Option (Grid 12) := box27658_9_gram96_run0Rows.map Grid.ofRows
private theorem box27658_9_gram96_run0_eq : (box27658_9_gram95_left.bind (run row27658Orientation.signs 24 0x95636352954065bab6a5b695b5936573527390535341504140319540b384507390537632547143715071407132707310)) = box27658_9_gram96_run0 := by decide +kernel

private theorem box27658_9_gram96_run : box27658_9_gram95_left.bind (run row27658Orientation.signs 24 0x95636352954065bab6a5b695b5936573527390535341504140319540b384507390537632547143715071407132707310) = box27658_9_gram96_run0 :=
  box27658_9_gram96_run0_eq

def box27658_9_gram96 : Tree 12 := .close 24 0x95636352954065bab6a5b695b5936573527390535341504140319540b384507390537632547143715071407132707310
private theorem box27658_9_gram96_checked : box27658_9_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram96_run (by decide +kernel)

private def box27658_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram95_right.bind (run row27658Orientation.signs 24 0x954065bab695b5939053954065bab5939053653250319540527390535341504140319540b38490538571547143715071))).map Grid.toRows)
private def box27658_9_gram97_run0 : Option (Grid 12) := box27658_9_gram97_run0Rows.map Grid.ofRows
private theorem box27658_9_gram97_run0_eq : (box27658_9_gram95_right.bind (run row27658Orientation.signs 24 0x954065bab695b5939053954065bab5939053653250319540527390535341504140319540b38490538571547143715071)) = box27658_9_gram97_run0 := by decide +kernel

private theorem box27658_9_gram97_run : box27658_9_gram95_right.bind (run row27658Orientation.signs 24 0x954065bab695b5939053954065bab5939053653250319540527390535341504140319540b38490538571547143715071) = box27658_9_gram97_run0 :=
  box27658_9_gram97_run0_eq

private def box27658_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram97_run0 0 0 0 7 (107785939695935) false).map Grid.toRows)
private def box27658_9_gram97_left : Option (Grid 12) := box27658_9_gram97_leftRows.map Grid.ofRows
private theorem box27658_9_gram97_left_eq : splitChild? row27658Orientation.signs box27658_9_gram97_run0 0 0 0 7 (107785939695935) false = box27658_9_gram97_left := by decide +kernel

private def box27658_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram97_run0 0 0 0 7 (107785939695935) true).map Grid.toRows)
private def box27658_9_gram97_right : Option (Grid 12) := box27658_9_gram97_rightRows.map Grid.ofRows
private theorem box27658_9_gram97_right_eq : splitChild? row27658Orientation.signs box27658_9_gram97_run0 0 0 0 7 (107785939695935) true = box27658_9_gram97_right := by decide +kernel

private def box27658_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram97_left.bind (run row27658Orientation.signs 32 0xb186b176b6a58675617565a3b593b352a35261328671b7909740954086b9a3b961b9a9b6a296b6a5b2a5b695a2652174b59390536532503198709270427098409740954065baa9b6b6a5b695b593b193b0835273905365326132534150414231403165bab695b3849174657352736173217376324371b2909270327097407310))).map Grid.toRows)
private def box27658_9_gram98_run0 : Option (Grid 12) := box27658_9_gram98_run0Rows.map Grid.ofRows
private theorem box27658_9_gram98_run0_eq : (box27658_9_gram97_left.bind (run row27658Orientation.signs 32 0xb186b176b6a58675617565a3b593b352a35261328671b7909740954086b9a3b961b9a9b6a296b6a5b2a5b695a2652174b59390536532503198709270427098409740954065baa9b6b6a5b695b593b193b0835273905365326132534150414231403165bab695b3849174657352736173217376324371b2909270327097407310)) = box27658_9_gram98_run0 := by decide +kernel

private def box27658_9_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram98_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a58675617565a3b593b352a35261328671b7909740954086b9a3b961b9a9b6a296b6a5b2a5b695a2652174b5939053653250319870927042709840))).map Grid.toRows)
private def box27658_9_gram98_run32 : Option (Grid 12) := box27658_9_gram98_run32Rows.map Grid.ofRows
private theorem box27658_9_gram98_run32_eq : (box27658_9_gram98_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a58675617565a3b593b352a35261328671b7909740954086b9a3b961b9a9b6a296b6a5b2a5b695a2652174b5939053653250319870927042709840)) = box27658_9_gram98_run32 := by decide +kernel

private theorem box27658_9_gram98_run : box27658_9_gram97_left.bind (run row27658Orientation.signs 64 0xb186b176b6a58675617565a3b593b352a35261328671b7909740954086b9a3b961b9a9b6a296b6a5b2a5b695a2652174b59390536532503198709270427098409740954065baa9b6b6a5b695b593b193b0835273905365326132534150414231403165bab695b3849174657352736173217376324371b2909270327097407310) = box27658_9_gram98_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xb186b176b6a58675617565a3b593b352a35261328671b7909740954086b9a3b961b9a9b6a296b6a5b2a5b695a2652174b59390536532503198709270427098409740954065baa9b6b6a5b695b593b193b0835273905365326132534150414231403165bab695b3849174657352736173217376324371b2909270327097407310 box27658_9_gram98_run0_eq (box27658_9_gram98_run32_eq)

def box27658_9_gram98 : Tree 12 := .close 64 0xb186b176b6a58675617565a3b593b352a35261328671b7909740954086b9a3b961b9a9b6a296b6a5b2a5b695a2652174b59390536532503198709270427098409740954065baa9b6b6a5b695b593b193b0835273905365326132534150414231403165bab695b3849174657352736173217376324371b2909270327097407310
private theorem box27658_9_gram98_checked : box27658_9_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram97_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram98_run (by decide +kernel)

private def box27658_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram97_right.bind (run row27658Orientation.signs 13 0x95636352954065bab5a6b6a5b695657352737632507132707310))).map Grid.toRows)
private def box27658_9_gram99_run0 : Option (Grid 12) := box27658_9_gram99_run0Rows.map Grid.ofRows
private theorem box27658_9_gram99_run0_eq : (box27658_9_gram97_right.bind (run row27658Orientation.signs 13 0x95636352954065bab5a6b6a5b695657352737632507132707310)) = box27658_9_gram99_run0 := by decide +kernel

private theorem box27658_9_gram99_run : box27658_9_gram97_right.bind (run row27658Orientation.signs 13 0x95636352954065bab5a6b6a5b695657352737632507132707310) = box27658_9_gram99_run0 :=
  box27658_9_gram99_run0_eq

def box27658_9_gram99 : Tree 12 := .close 13 0x95636352954065bab5a6b6a5b695657352737632507132707310
private theorem box27658_9_gram99_checked : box27658_9_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram97_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram99_run (by decide +kernel)

def box27658_9_gram97 : Tree 12 := .split 24 0x954065bab695b5939053954065bab5939053653250319540527390535341504140319540b38490538571547143715071 0 7 (107785939695935) box27658_9_gram98 box27658_9_gram99
private theorem box27658_9_gram97_checked : box27658_9_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram95_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram97_run box27658_9_gram97_left_eq box27658_9_gram97_right_eq box27658_9_gram98_checked box27658_9_gram99_checked

def box27658_9_gram95 : Tree 12 := .split 11 0x95405341403186727632437180715071827032707310 1 7 (-97705804151322) box27658_9_gram96 box27658_9_gram97
private theorem box27658_9_gram95_checked : box27658_9_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram87_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram95_run box27658_9_gram95_left_eq box27658_9_gram95_right_eq box27658_9_gram96_checked box27658_9_gram97_checked

def box27658_9_gram87 : Tree 12 := .split 6 0xb083b3848541435054715071 0 7 (102154704173667) box27658_9_gram88 box27658_9_gram95
private theorem box27658_9_gram87_checked : box27658_9_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram87_run box27658_9_gram87_left_eq box27658_9_gram87_right_eq box27658_9_gram88_checked box27658_9_gram95_checked

def box27658_9_gram81 : Tree 12 := .split 1 0x8071 1 7 (-103427988558199) box27658_9_gram82 box27658_9_gram87
theorem box27658_9_gram81_checked : box27658_9_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram81_run box27658_9_gram81_left_eq box27658_9_gram81_right_eq box27658_9_gram82_checked box27658_9_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
