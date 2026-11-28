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
private def box27658_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram14_right.bind (run row27658Orientation.signs 2 0x80717310))).map Grid.toRows)
private def box27658_8_gram28_run0 : Option (Grid 12) := box27658_8_gram28_run0Rows.map Grid.ofRows
private theorem box27658_8_gram28_run0_eq : (box27658_8_gram14_right.bind (run row27658Orientation.signs 2 0x80717310)) = box27658_8_gram28_run0 := by decide +kernel

private theorem box27658_8_gram28_run : box27658_8_gram14_right.bind (run row27658Orientation.signs 2 0x80717310) = box27658_8_gram28_run0 :=
  box27658_8_gram28_run0_eq

private def box27658_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram28_run0 0 0 1 7 (-123314242102241) false).map Grid.toRows)
private def box27658_8_gram28_left : Option (Grid 12) := box27658_8_gram28_leftRows.map Grid.ofRows
private theorem box27658_8_gram28_left_eq : splitChild? row27658Orientation.signs box27658_8_gram28_run0 0 0 1 7 (-123314242102241) false = box27658_8_gram28_left := by decide +kernel

private def box27658_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram28_run0 0 0 1 7 (-123314242102241) true).map Grid.toRows)
private def box27658_8_gram28_right : Option (Grid 12) := box27658_8_gram28_rightRows.map Grid.ofRows
private theorem box27658_8_gram28_right_eq : splitChild? row27658Orientation.signs box27658_8_gram28_run0 0 0 1 7 (-123314242102241) true = box27658_8_gram28_right := by decide +kernel

private def box27658_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram28_left.bind (run row27658Orientation.signs 32 0x639776326397a95065bab287b593957390737632b790974095406397b384907353419740431090735041403197404310b084b083a0514051504140312130a1758673763254714371827132718071507132707310))).map Grid.toRows)
private def box27658_8_gram29_run0 : Option (Grid 12) := box27658_8_gram29_run0Rows.map Grid.ofRows
private theorem box27658_8_gram29_run0_eq : (box27658_8_gram28_left.bind (run row27658Orientation.signs 32 0x639776326397a95065bab287b593957390737632b790974095406397b384907353419740431090735041403197404310b084b083a0514051504140312130a1758673763254714371827132718071507132707310)) = box27658_8_gram29_run0 := by decide +kernel

private def box27658_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram29_run0.bind (run row27658Orientation.signs 10 0x639776326397a95065bab287b593957390737632))).map Grid.toRows)
private def box27658_8_gram29_run32 : Option (Grid 12) := box27658_8_gram29_run32Rows.map Grid.ofRows
private theorem box27658_8_gram29_run32_eq : (box27658_8_gram29_run0.bind (run row27658Orientation.signs 10 0x639776326397a95065bab287b593957390737632)) = box27658_8_gram29_run32 := by decide +kernel

private theorem box27658_8_gram29_run : box27658_8_gram28_left.bind (run row27658Orientation.signs 42 0x639776326397a95065bab287b593957390737632b790974095406397b384907353419740431090735041403197404310b084b083a0514051504140312130a1758673763254714371827132718071507132707310) = box27658_8_gram29_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x639776326397a95065bab287b593957390737632b790974095406397b384907353419740431090735041403197404310b084b083a0514051504140312130a1758673763254714371827132718071507132707310 box27658_8_gram29_run0_eq (box27658_8_gram29_run32_eq)

private def box27658_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram29_run32 0 0 0 7 (73923144172995) false).map Grid.toRows)
private def box27658_8_gram29_left : Option (Grid 12) := box27658_8_gram29_leftRows.map Grid.ofRows
private theorem box27658_8_gram29_left_eq : splitChild? row27658Orientation.signs box27658_8_gram29_run32 0 0 0 7 (73923144172995) false = box27658_8_gram29_left := by decide +kernel

private def box27658_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram29_run32 0 0 0 7 (73923144172995) true).map Grid.toRows)
private def box27658_8_gram29_right : Option (Grid 12) := box27658_8_gram29_rightRows.map Grid.ofRows
private theorem box27658_8_gram29_right_eq : splitChild? row27658Orientation.signs box27658_8_gram29_run32 0 0 0 7 (73923144172995) true = box27658_8_gram29_right := by decide +kernel

private def box27658_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram29_left.bind (run row27658Orientation.signs 32 0x65a36573a3527632a26153414370a3b96397a9b6b6a5a175b593b68395736573a763b352a35276326132b281b261534140318621a321437097409540213065baa3b96397b296a296b6a5a165b384b593b1939573657382735273917361739073507376326132a3515341403143709270327097407310))).map Grid.toRows)
private def box27658_8_gram30_run0 : Option (Grid 12) := box27658_8_gram30_run0Rows.map Grid.ofRows
private theorem box27658_8_gram30_run0_eq : (box27658_8_gram29_left.bind (run row27658Orientation.signs 32 0x65a36573a3527632a26153414370a3b96397a9b6b6a5a175b593b68395736573a763b352a35276326132b281b261534140318621a321437097409540213065baa3b96397b296a296b6a5a165b384b593b1939573657382735273917361739073507376326132a3515341403143709270327097407310)) = box27658_8_gram30_run0 := by decide +kernel

private def box27658_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram30_run0.bind (run row27658Orientation.signs 27 0x65a36573a3527632a26153414370a3b96397a9b6b6a5a175b593b68395736573a763b352a35276326132b281b261534140318621a321))).map Grid.toRows)
private def box27658_8_gram30_run32 : Option (Grid 12) := box27658_8_gram30_run32Rows.map Grid.ofRows
private theorem box27658_8_gram30_run32_eq : (box27658_8_gram30_run0.bind (run row27658Orientation.signs 27 0x65a36573a3527632a26153414370a3b96397a9b6b6a5a175b593b68395736573a763b352a35276326132b281b261534140318621a321)) = box27658_8_gram30_run32 := by decide +kernel

private theorem box27658_8_gram30_run : box27658_8_gram29_left.bind (run row27658Orientation.signs 59 0x65a36573a3527632a26153414370a3b96397a9b6b6a5a175b593b68395736573a763b352a35276326132b281b261534140318621a321437097409540213065baa3b96397b296a296b6a5a165b384b593b1939573657382735273917361739073507376326132a3515341403143709270327097407310) = box27658_8_gram30_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0x65a36573a3527632a26153414370a3b96397a9b6b6a5a175b593b68395736573a763b352a35276326132b281b261534140318621a321437097409540213065baa3b96397b296a296b6a5a165b384b593b1939573657382735273917361739073507376326132a3515341403143709270327097407310 box27658_8_gram30_run0_eq (box27658_8_gram30_run32_eq)

def box27658_8_gram30 : Tree 12 := .close 59 0x65a36573a3527632a26153414370a3b96397a9b6b6a5a175b593b68395736573a763b352a35276326132b281b261534140318621a321437097409540213065baa3b96397b296a296b6a5a165b384b593b1939573657382735273917361739073507376326132a3515341403143709270327097407310
private theorem box27658_8_gram30_checked : box27658_8_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram30_run (by decide +kernel)

private def box27658_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram29_right.bind (run row27658Orientation.signs 22 0xa352a2615341a3b9a9b6b6a5a165b384b5939573657352736173217376326132547153414370327071307310))).map Grid.toRows)
private def box27658_8_gram31_run0 : Option (Grid 12) := box27658_8_gram31_run0Rows.map Grid.ofRows
private theorem box27658_8_gram31_run0_eq : (box27658_8_gram29_right.bind (run row27658Orientation.signs 22 0xa352a2615341a3b9a9b6b6a5a165b384b5939573657352736173217376326132547153414370327071307310)) = box27658_8_gram31_run0 := by decide +kernel

private theorem box27658_8_gram31_run : box27658_8_gram29_right.bind (run row27658Orientation.signs 22 0xa352a2615341a3b9a9b6b6a5a165b384b5939573657352736173217376326132547153414370327071307310) = box27658_8_gram31_run0 :=
  box27658_8_gram31_run0_eq

def box27658_8_gram31 : Tree 12 := .close 22 0xa352a2615341a3b9a9b6b6a5a165b384b5939573657352736173217376326132547153414370327071307310
private theorem box27658_8_gram31_checked : box27658_8_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram31_run (by decide +kernel)

def box27658_8_gram29 : Tree 12 := .split 42 0x639776326397a95065bab287b593957390737632b790974095406397b384907353419740431090735041403197404310b084b083a0514051504140312130a1758673763254714371827132718071507132707310 0 7 (73923144172995) box27658_8_gram30 box27658_8_gram31
private theorem box27658_8_gram29_checked : box27658_8_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram29_run box27658_8_gram29_left_eq box27658_8_gram29_right_eq box27658_8_gram30_checked box27658_8_gram31_checked

private def box27658_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram28_right.bind (run row27658Orientation.signs 5 0x50735471437153414370))).map Grid.toRows)
private def box27658_8_gram32_run0 : Option (Grid 12) := box27658_8_gram32_run0Rows.map Grid.ofRows
private theorem box27658_8_gram32_run0_eq : (box27658_8_gram28_right.bind (run row27658Orientation.signs 5 0x50735471437153414370)) = box27658_8_gram32_run0 := by decide +kernel

private theorem box27658_8_gram32_run : box27658_8_gram28_right.bind (run row27658Orientation.signs 5 0x50735471437153414370) = box27658_8_gram32_run0 :=
  box27658_8_gram32_run0_eq

private def box27658_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram32_run0 0 0 0 7 (73923144172995) false).map Grid.toRows)
private def box27658_8_gram32_left : Option (Grid 12) := box27658_8_gram32_leftRows.map Grid.ofRows
private theorem box27658_8_gram32_left_eq : splitChild? row27658Orientation.signs box27658_8_gram32_run0 0 0 0 7 (73923144172995) false = box27658_8_gram32_left := by decide +kernel

private def box27658_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram32_run0 0 0 0 7 (73923144172995) true).map Grid.toRows)
private def box27658_8_gram32_right : Option (Grid 12) := box27658_8_gram32_rightRows.map Grid.ofRows
private theorem box27658_8_gram32_right_eq : splitChild? row27658Orientation.signs box27658_8_gram32_run0 0 0 0 7 (73923144172995) true = box27658_8_gram32_right := by decide +kernel

private def box27658_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram32_left.bind (run row27658Orientation.signs 8 0x97409073405197402130507140713270))).map Grid.toRows)
private def box27658_8_gram33_run0 : Option (Grid 12) := box27658_8_gram33_run0Rows.map Grid.ofRows
private theorem box27658_8_gram33_run0_eq : (box27658_8_gram32_left.bind (run row27658Orientation.signs 8 0x97409073405197402130507140713270)) = box27658_8_gram33_run0 := by decide +kernel

private theorem box27658_8_gram33_run : box27658_8_gram32_left.bind (run row27658Orientation.signs 8 0x97409073405197402130507140713270) = box27658_8_gram33_run0 :=
  box27658_8_gram33_run0_eq

private def box27658_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram33_run0 0 0 1 7 (-118993081225871) false).map Grid.toRows)
private def box27658_8_gram33_left : Option (Grid 12) := box27658_8_gram33_leftRows.map Grid.ofRows
private theorem box27658_8_gram33_left_eq : splitChild? row27658Orientation.signs box27658_8_gram33_run0 0 0 1 7 (-118993081225871) false = box27658_8_gram33_left := by decide +kernel

private def box27658_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram33_run0 0 0 1 7 (-118993081225871) true).map Grid.toRows)
private def box27658_8_gram33_right : Option (Grid 12) := box27658_8_gram33_rightRows.map Grid.ofRows
private theorem box27658_8_gram33_right_eq : splitChild? row27658Orientation.signs box27658_8_gram33_run0 0 0 1 7 (-118993081225871) true = box27658_8_gram33_right := by decide +kernel

private def box27658_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram33_left.bind (run row27658Orientation.signs 32 0x52a6529665a3a253a35265329270a3b96397a296a9527632974095406397a296405153419270a95097409540b3849073a05276325471437152715071327021707310))).map Grid.toRows)
private def box27658_8_gram34_run0 : Option (Grid 12) := box27658_8_gram34_run0Rows.map Grid.ofRows
private theorem box27658_8_gram34_run0_eq : (box27658_8_gram33_left.bind (run row27658Orientation.signs 32 0x52a6529665a3a253a35265329270a3b96397a296a9527632974095406397a296405153419270a95097409540b3849073a05276325471437152715071327021707310)) = box27658_8_gram34_run0 := by decide +kernel

private def box27658_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram34_run0.bind (run row27658Orientation.signs 1 0x52a6))).map Grid.toRows)
private def box27658_8_gram34_run32 : Option (Grid 12) := box27658_8_gram34_run32Rows.map Grid.ofRows
private theorem box27658_8_gram34_run32_eq : (box27658_8_gram34_run0.bind (run row27658Orientation.signs 1 0x52a6)) = box27658_8_gram34_run32 := by decide +kernel

private theorem box27658_8_gram34_run : box27658_8_gram33_left.bind (run row27658Orientation.signs 33 0x52a6529665a3a253a35265329270a3b96397a296a9527632974095406397a296405153419270a95097409540b3849073a05276325471437152715071327021707310) = box27658_8_gram34_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x52a6529665a3a253a35265329270a3b96397a296a9527632974095406397a296405153419270a95097409540b3849073a05276325471437152715071327021707310 box27658_8_gram34_run0_eq (box27658_8_gram34_run32_eq)

def box27658_8_gram34 : Tree 12 := .close 33 0x52a6529665a3a253a35265329270a3b96397a296a9527632974095406397a296405153419270a95097409540b3849073a05276325471437152715071327021707310
private theorem box27658_8_gram34_checked : box27658_8_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram34_run (by decide +kernel)

private def box27658_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram33_right.bind (run row27658Orientation.signs 32 0xa387a796a8b4a953a753a452a3527632a821a450a8b9a3b96397a296a0b4b084a952a152a0529870847092704270a450984097409540a29690734051534192708270a95097409540b384b08390738073a0527632547143715271507140714251327021707310))).map Grid.toRows)
private def box27658_8_gram35_run0 : Option (Grid 12) := box27658_8_gram35_run0Rows.map Grid.ofRows
private theorem box27658_8_gram35_run0_eq : (box27658_8_gram33_right.bind (run row27658Orientation.signs 32 0xa387a796a8b4a953a753a452a3527632a821a450a8b9a3b96397a296a0b4b084a952a152a0529870847092704270a450984097409540a29690734051534192708270a95097409540b384b08390738073a0527632547143715271507140714251327021707310)) = box27658_8_gram35_run0 := by decide +kernel

private def box27658_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram35_run0.bind (run row27658Orientation.signs 19 0xa387a796a8b4a953a753a452a3527632a821a450a8b9a3b96397a296a0b4b084a952a152a052))).map Grid.toRows)
private def box27658_8_gram35_run32 : Option (Grid 12) := box27658_8_gram35_run32Rows.map Grid.ofRows
private theorem box27658_8_gram35_run32_eq : (box27658_8_gram35_run0.bind (run row27658Orientation.signs 19 0xa387a796a8b4a953a753a452a3527632a821a450a8b9a3b96397a296a0b4b084a952a152a052)) = box27658_8_gram35_run32 := by decide +kernel

private theorem box27658_8_gram35_run : box27658_8_gram33_right.bind (run row27658Orientation.signs 51 0xa387a796a8b4a953a753a452a3527632a821a450a8b9a3b96397a296a0b4b084a952a152a0529870847092704270a450984097409540a29690734051534192708270a95097409540b384b08390738073a0527632547143715271507140714251327021707310) = box27658_8_gram35_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0xa387a796a8b4a953a753a452a3527632a821a450a8b9a3b96397a296a0b4b084a952a152a0529870847092704270a450984097409540a29690734051534192708270a95097409540b384b08390738073a0527632547143715271507140714251327021707310 box27658_8_gram35_run0_eq (box27658_8_gram35_run32_eq)

def box27658_8_gram35 : Tree 12 := .close 51 0xa387a796a8b4a953a753a452a3527632a821a450a8b9a3b96397a296a0b4b084a952a152a0529870847092704270a450984097409540a29690734051534192708270a95097409540b384b08390738073a0527632547143715271507140714251327021707310
private theorem box27658_8_gram35_checked : box27658_8_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram35_run (by decide +kernel)

def box27658_8_gram33 : Tree 12 := .split 8 0x97409073405197402130507140713270 1 7 (-118993081225871) box27658_8_gram34 box27658_8_gram35
private theorem box27658_8_gram33_checked : box27658_8_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram33_run box27658_8_gram33_left_eq box27658_8_gram33_right_eq box27658_8_gram34_checked box27658_8_gram35_checked

private def box27658_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram32_right.bind (run row27658Orientation.signs 32 0x63977632639776326397974065bab593907376324051b290927097409540b0839073507340515341403197402130b38482738073507343718071507153414031437032707310))).map Grid.toRows)
private def box27658_8_gram36_run0 : Option (Grid 12) := box27658_8_gram36_run0Rows.map Grid.ofRows
private theorem box27658_8_gram36_run0_eq : (box27658_8_gram32_right.bind (run row27658Orientation.signs 32 0x63977632639776326397974065bab593907376324051b290927097409540b0839073507340515341403197402130b38482738073507343718071507153414031437032707310)) = box27658_8_gram36_run0 := by decide +kernel

private def box27658_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram36_run0.bind (run row27658Orientation.signs 3 0x639776326397))).map Grid.toRows)
private def box27658_8_gram36_run32 : Option (Grid 12) := box27658_8_gram36_run32Rows.map Grid.ofRows
private theorem box27658_8_gram36_run32_eq : (box27658_8_gram36_run0.bind (run row27658Orientation.signs 3 0x639776326397)) = box27658_8_gram36_run32 := by decide +kernel

private theorem box27658_8_gram36_run : box27658_8_gram32_right.bind (run row27658Orientation.signs 35 0x63977632639776326397974065bab593907376324051b290927097409540b0839073507340515341403197402130b38482738073507343718071507153414031437032707310) = box27658_8_gram36_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x63977632639776326397974065bab593907376324051b290927097409540b0839073507340515341403197402130b38482738073507343718071507153414031437032707310 box27658_8_gram36_run0_eq (box27658_8_gram36_run32_eq)

private def box27658_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram36_run32 0 0 1 7 (-118993081225871) false).map Grid.toRows)
private def box27658_8_gram36_left : Option (Grid 12) := box27658_8_gram36_leftRows.map Grid.ofRows
private theorem box27658_8_gram36_left_eq : splitChild? row27658Orientation.signs box27658_8_gram36_run32 0 0 1 7 (-118993081225871) false = box27658_8_gram36_left := by decide +kernel

private def box27658_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram36_run32 0 0 1 7 (-118993081225871) true).map Grid.toRows)
private def box27658_8_gram36_right : Option (Grid 12) := box27658_8_gram36_rightRows.map Grid.ofRows
private theorem box27658_8_gram36_right_eq : splitChild? row27658Orientation.signs box27658_8_gram36_run32 0 0 1 7 (-118993081225871) true = box27658_8_gram36_right := by decide +kernel

private def box27658_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram36_left.bind (run row27658Orientation.signs 32 0x21b8b1a7a796b7a5b2a5a975a175b593b1935273a763a263a753a3527632a2615341a321b790974095402130a3b96397a9b6b6a5a265a165b384b084b5939573657382735273917361739073763261325471437150714071a35153414031437032707310))).map Grid.toRows)
private def box27658_8_gram37_run0 : Option (Grid 12) := box27658_8_gram37_run0Rows.map Grid.ofRows
private theorem box27658_8_gram37_run0_eq : (box27658_8_gram36_left.bind (run row27658Orientation.signs 32 0x21b8b1a7a796b7a5b2a5a975a175b593b1935273a763a263a753a3527632a2615341a321b790974095402130a3b96397a9b6b6a5a265a165b384b084b5939573657382735273917361739073763261325471437150714071a35153414031437032707310)) = box27658_8_gram37_run0 := by decide +kernel

private def box27658_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram37_run0.bind (run row27658Orientation.signs 18 0x21b8b1a7a796b7a5b2a5a975a175b593b1935273a763a263a753a3527632a2615341a321))).map Grid.toRows)
private def box27658_8_gram37_run32 : Option (Grid 12) := box27658_8_gram37_run32Rows.map Grid.ofRows
private theorem box27658_8_gram37_run32_eq : (box27658_8_gram37_run0.bind (run row27658Orientation.signs 18 0x21b8b1a7a796b7a5b2a5a975a175b593b1935273a763a263a753a3527632a2615341a321)) = box27658_8_gram37_run32 := by decide +kernel

private theorem box27658_8_gram37_run : box27658_8_gram36_left.bind (run row27658Orientation.signs 50 0x21b8b1a7a796b7a5b2a5a975a175b593b1935273a763a263a753a3527632a2615341a321b790974095402130a3b96397a9b6b6a5a265a165b384b084b5939573657382735273917361739073763261325471437150714071a35153414031437032707310) = box27658_8_gram37_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x21b8b1a7a796b7a5b2a5a975a175b593b1935273a763a263a753a3527632a2615341a321b790974095402130a3b96397a9b6b6a5a265a165b384b084b5939573657382735273917361739073763261325471437150714071a35153414031437032707310 box27658_8_gram37_run0_eq (box27658_8_gram37_run32_eq)

def box27658_8_gram37 : Tree 12 := .close 50 0x21b8b1a7a796b7a5b2a5a975a175b593b1935273a763a263a753a3527632a2615341a321b790974095402130a3b96397a9b6b6a5a265a165b384b084b5939573657382735273917361739073763261325471437150714071a35153414031437032707310
private theorem box27658_8_gram37_checked : box27658_8_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram37_run (by decide +kernel)

private def box27658_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram36_right.bind (run row27658Orientation.signs 32 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975a175a0b4b0a4b593b193b0839173a763a753a453b352a352a0527632b2819270a45097409540a3b96397a9b6b6a5b2a5a0b49174b593b1939173a2639053a352a0526532a321a450b7409740954065baa3b9a296b6a5b084b593b0835273925390536532a351405153414031a9509540b3849174a05254714371527150712170))).map Grid.toRows)
private def box27658_8_gram38_run0 : Option (Grid 12) := box27658_8_gram38_run0Rows.map Grid.ofRows
private theorem box27658_8_gram38_run0_eq : (box27658_8_gram36_right.bind (run row27658Orientation.signs 32 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975a175a0b4b0a4b593b193b0839173a763a753a453b352a352a0527632b2819270a45097409540a3b96397a9b6b6a5b2a5a0b49174b593b1939173a2639053a352a0526532a321a450b7409740954065baa3b9a296b6a5b084b593b0835273925390536532a351405153414031a9509540b3849174a05254714371527150712170)) = box27658_8_gram38_run0 := by decide +kernel

private def box27658_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram38_run0.bind (run row27658Orientation.signs 32 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975a175a0b4b0a4b593b193b0839173a763a753a453b352a352a0527632b2819270a45097409540a3b96397a9b6b6a5b2a5a0b49174b593b1939173a2639053a352))).map Grid.toRows)
private def box27658_8_gram38_run32 : Option (Grid 12) := box27658_8_gram38_run32Rows.map Grid.ofRows
private theorem box27658_8_gram38_run32_eq : (box27658_8_gram38_run0.bind (run row27658Orientation.signs 32 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975a175a0b4b0a4b593b193b0839173a763a753a453b352a352a0527632b2819270a45097409540a3b96397a9b6b6a5b2a5a0b49174b593b1939173a2639053a352)) = box27658_8_gram38_run32 := by decide +kernel

private def box27658_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram38_run32.bind (run row27658Orientation.signs 14 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975))).map Grid.toRows)
private def box27658_8_gram38_run64 : Option (Grid 12) := box27658_8_gram38_run64Rows.map Grid.ofRows
private theorem box27658_8_gram38_run64_eq : (box27658_8_gram38_run32.bind (run row27658Orientation.signs 14 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975)) = box27658_8_gram38_run64 := by decide +kernel

private theorem box27658_8_gram38_run : box27658_8_gram36_right.bind (run row27658Orientation.signs 78 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975a175a0b4b0a4b593b193b0839173a763a753a453b352a352a0527632b2819270a45097409540a3b96397a9b6b6a5b2a5a0b49174b593b1939173a2639053a352a0526532a321a450b7409740954065baa3b9a296b6a5b084b593b0835273925390536532a351405153414031a9509540b3849174a05254714371527150712170) = box27658_8_gram38_run64 :=
  run_from_eq row27658Orientation.signs 32 46 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975a175a0b4b0a4b593b193b0839173a763a753a453b352a352a0527632b2819270a45097409540a3b96397a9b6b6a5b2a5a0b49174b593b1939173a2639053a352a0526532a321a450b7409740954065baa3b9a296b6a5b084b593b0835273925390536532a351405153414031a9509540b3849174a05254714371527150712170 box27658_8_gram38_run0_eq (run_from_eq row27658Orientation.signs 32 14 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975a175a0b4b0a4b593b193b0839173a763a753a453b352a352a0527632b2819270a45097409540a3b96397a9b6b6a5b2a5a0b49174b593b1939173a2639053a352 box27658_8_gram38_run32_eq (box27658_8_gram38_run64_eq))

def box27658_8_gram38 : Tree 12 := .close 78 0xa362a352a2b1b281a17052baa3b9b1a76397b287a796a296b7a5a975a175a0b4b0a4b593b193b0839173a763a753a453b352a352a0527632b2819270a45097409540a3b96397a9b6b6a5b2a5a0b49174b593b1939173a2639053a352a0526532a321a450b7409740954065baa3b9a296b6a5b084b593b0835273925390536532a351405153414031a9509540b3849174a05254714371527150712170
private theorem box27658_8_gram38_checked : box27658_8_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram38_run (by decide +kernel)

def box27658_8_gram36 : Tree 12 := .split 35 0x63977632639776326397974065bab593907376324051b290927097409540b0839073507340515341403197402130b38482738073507343718071507153414031437032707310 1 7 (-118993081225871) box27658_8_gram37 box27658_8_gram38
private theorem box27658_8_gram36_checked : box27658_8_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram36_run box27658_8_gram36_left_eq box27658_8_gram36_right_eq box27658_8_gram37_checked box27658_8_gram38_checked

def box27658_8_gram32 : Tree 12 := .split 5 0x50735471437153414370 0 7 (73923144172995) box27658_8_gram33 box27658_8_gram36
private theorem box27658_8_gram32_checked : box27658_8_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram32_run box27658_8_gram32_left_eq box27658_8_gram32_right_eq box27658_8_gram33_checked box27658_8_gram36_checked

def box27658_8_gram28 : Tree 12 := .split 2 0x80717310 1 7 (-123314242102241) box27658_8_gram29 box27658_8_gram32
theorem box27658_8_gram28_checked : box27658_8_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram28_run box27658_8_gram28_left_eq box27658_8_gram28_right_eq box27658_8_gram29_checked box27658_8_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
