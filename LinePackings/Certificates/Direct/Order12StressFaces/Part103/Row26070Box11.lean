module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box26070_11_start : Option (Grid 12) := box26070_11_startRows.map Grid.ofRows
private theorem box26070_11_start_eq : (some (angleStart row26070Pattern row26070Cuts (208221114021707, 208590549928640))) = box26070_11_start := by decide +kernel

private def box26070_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_start.bind (run row26070Orientation.signs 8 0x9571a194819397839541543143809840))).map Grid.toRows)
private def box26070_11_gram0_run0 : Option (Grid 12) := box26070_11_gram0_run0Rows.map Grid.ofRows
private theorem box26070_11_gram0_run0_eq : (box26070_11_start.bind (run row26070Orientation.signs 8 0x9571a194819397839541543143809840)) = box26070_11_gram0_run0 := by decide +kernel

private theorem box26070_11_gram0_run : box26070_11_start.bind (run row26070Orientation.signs 8 0x9571a194819397839541543143809840) = box26070_11_gram0_run0 :=
  box26070_11_gram0_run0_eq

private def box26070_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram0_run0 0 0 1 10 (98824429546880) false).map Grid.toRows)
private def box26070_11_gram0_left : Option (Grid 12) := box26070_11_gram0_leftRows.map Grid.ofRows
private theorem box26070_11_gram0_left_eq : splitChild? row26070Orientation.signs box26070_11_gram0_run0 0 0 1 10 (98824429546880) false = box26070_11_gram0_left := by decide +kernel

private def box26070_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram0_run0 0 0 1 10 (98824429546880) true).map Grid.toRows)
private def box26070_11_gram0_right : Option (Grid 12) := box26070_11_gram0_rightRows.map Grid.ofRows
private theorem box26070_11_gram0_right_eq : splitChild? row26070Orientation.signs box26070_11_gram0_run0 0 0 1 10 (98824429546880) true = box26070_11_gram0_right := by decide +kernel

private def box26070_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram0_left.bind (run row26070Orientation.signs 19 0x32102130321032712130321032712130321032712130321050973271b0512130327121303210))).map Grid.toRows)
private def box26070_11_gram1_run0 : Option (Grid 12) := box26070_11_gram1_run0Rows.map Grid.ofRows
private theorem box26070_11_gram1_run0_eq : (box26070_11_gram0_left.bind (run row26070Orientation.signs 19 0x32102130321032712130321032712130321032712130321050973271b0512130327121303210)) = box26070_11_gram1_run0 := by decide +kernel

private theorem box26070_11_gram1_run : box26070_11_gram0_left.bind (run row26070Orientation.signs 19 0x32102130321032712130321032712130321032712130321050973271b0512130327121303210) = box26070_11_gram1_run0 :=
  box26070_11_gram1_run0_eq

private def box26070_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram1_run0 0 0 3 10 (-88317786907027) false).map Grid.toRows)
private def box26070_11_gram1_left : Option (Grid 12) := box26070_11_gram1_leftRows.map Grid.ofRows
private theorem box26070_11_gram1_left_eq : splitChild? row26070Orientation.signs box26070_11_gram1_run0 0 0 3 10 (-88317786907027) false = box26070_11_gram1_left := by decide +kernel

private def box26070_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram1_run0 0 0 3 10 (-88317786907027) true).map Grid.toRows)
private def box26070_11_gram1_right : Option (Grid 12) := box26070_11_gram1_rightRows.map Grid.ofRows
private theorem box26070_11_gram1_right_eq : splitChild? row26070Orientation.signs box26070_11_gram1_run0 0 0 3 10 (-88317786907027) true = box26070_11_gram1_right := by decide +kernel

private def box26070_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram1_left.bind (run row26070Orientation.signs 4 0xa39595a3a093ba53))).map Grid.toRows)
private def box26070_11_gram2_run0 : Option (Grid 12) := box26070_11_gram2_run0Rows.map Grid.ofRows
private theorem box26070_11_gram2_run0_eq : (box26070_11_gram1_left.bind (run row26070Orientation.signs 4 0xa39595a3a093ba53)) = box26070_11_gram2_run0 := by decide +kernel

private theorem box26070_11_gram2_run : box26070_11_gram1_left.bind (run row26070Orientation.signs 4 0xa39595a3a093ba53) = box26070_11_gram2_run0 :=
  box26070_11_gram2_run0_eq

private def box26070_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram2_run0 0 0 3 10 (-118736341921659) false).map Grid.toRows)
private def box26070_11_gram2_left : Option (Grid 12) := box26070_11_gram2_leftRows.map Grid.ofRows
private theorem box26070_11_gram2_left_eq : splitChild? row26070Orientation.signs box26070_11_gram2_run0 0 0 3 10 (-118736341921659) false = box26070_11_gram2_left := by decide +kernel

private def box26070_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram2_run0 0 0 3 10 (-118736341921659) true).map Grid.toRows)
private def box26070_11_gram2_right : Option (Grid 12) := box26070_11_gram2_rightRows.map Grid.ofRows
private theorem box26070_11_gram2_right_eq : splitChild? row26070Orientation.signs box26070_11_gram2_run0 0 0 3 10 (-118736341921659) true = box26070_11_gram2_right := by decide +kernel

private def box26070_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073))).map Grid.toRows)
private def box26070_11_gram3_run0 : Option (Grid 12) := box26070_11_gram3_run0Rows.map Grid.ofRows
private theorem box26070_11_gram3_run0_eq : (box26070_11_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073)) = box26070_11_gram3_run0 := by decide +kernel

private theorem box26070_11_gram3_run : box26070_11_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073) = box26070_11_gram3_run0 :=
  box26070_11_gram3_run0_eq

def box26070_11_gram3 : Tree 12 := .close 2 0xa093a073
private theorem box26070_11_gram3_checked : box26070_11_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box26070_11_gram3_run (by decide +kernel)

private def box26070_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram2_right.bind (run row26070Orientation.signs 32 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a064a02170a62075a974a964a963a943a971a961a960a9b3a891a7a697a397a197a097719370939573917390738073769297a187a192a14081a9719571a27184a0213071a9a1979276b4a5819370939783a27391738073769287a14081327198a0521071a991a7a19781939783807387a154a198a0a940a19787a390a3a983a073))).map Grid.toRows)
private def box26070_11_gram4_run0 : Option (Grid 12) := box26070_11_gram4_run0Rows.map Grid.ofRows
private theorem box26070_11_gram4_run0_eq : (box26070_11_gram2_right.bind (run row26070Orientation.signs 32 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a064a02170a62075a974a964a963a943a971a961a960a9b3a891a7a697a397a197a097719370939573917390738073769297a187a192a14081a9719571a27184a0213071a9a1979276b4a5819370939783a27391738073769287a14081327198a0521071a991a7a19781939783807387a154a198a0a940a19787a390a3a983a073)) = box26070_11_gram4_run0 := by decide +kernel

private def box26070_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram4_run0.bind (run row26070Orientation.signs 32 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a064a02170a62075a974a964a963a943a971a961a960a9b3a891a7a697a397a197a097719370939573917390738073769297a187a192a14081a9719571a27184a0))).map Grid.toRows)
private def box26070_11_gram4_run32 : Option (Grid 12) := box26070_11_gram4_run32Rows.map Grid.ofRows
private theorem box26070_11_gram4_run32_eq : (box26070_11_gram4_run0.bind (run row26070Orientation.signs 32 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a064a02170a62075a974a964a963a943a971a961a960a9b3a891a7a697a397a197a097719370939573917390738073769297a187a192a14081a9719571a27184a0)) = box26070_11_gram4_run32 := by decide +kernel

private def box26070_11_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram4_run32.bind (run row26070Orientation.signs 31 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a0))).map Grid.toRows)
private def box26070_11_gram4_run64 : Option (Grid 12) := box26070_11_gram4_run64Rows.map Grid.ofRows
private theorem box26070_11_gram4_run64_eq : (box26070_11_gram4_run32.bind (run row26070Orientation.signs 31 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a0)) = box26070_11_gram4_run64 := by decide +kernel

private theorem box26070_11_gram4_run : box26070_11_gram2_right.bind (run row26070Orientation.signs 95 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a064a02170a62075a974a964a963a943a971a961a960a9b3a891a7a697a397a197a097719370939573917390738073769297a187a192a14081a9719571a27184a0213071a9a1979276b4a5819370939783a27391738073769287a14081327198a0521071a991a7a19781939783807387a154a198a0a940a19787a390a3a983a073) = box26070_11_gram4_run64 :=
  run_from_eq row26070Orientation.signs 32 63 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a064a02170a62075a974a964a963a943a971a961a960a9b3a891a7a697a397a197a097719370939573917390738073769297a187a192a14081a9719571a27184a0213071a9a1979276b4a5819370939783a27391738073769287a14081327198a0521071a991a7a19781939783807387a154a198a0a940a19787a390a3a983a073 box26070_11_gram4_run0_eq (run_from_eq row26070Orientation.signs 32 31 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a064a02170a62075a974a964a963a943a971a961a960a9b3a891a7a697a397a197a097719370939573917390738073769297a187a192a14081a9719571a27184a0 box26070_11_gram4_run32_eq (box26070_11_gram4_run64_eq))

def box26070_11_gram4 : Tree 12 := .close 95 0xb065b08465b380a3a093b463b45363a2a6926592607295a154a152a150a140a14391a9716571a37153714371a271927152713271a07150717031762184a064a02170a62075a974a964a963a943a971a961a960a9b3a891a7a697a397a197a097719370939573917390738073769297a187a192a14081a9719571a27184a0213071a9a1979276b4a5819370939783a27391738073769287a14081327198a0521071a991a7a19781939783807387a154a198a0a940a19787a390a3a983a073
private theorem box26070_11_gram4_checked : box26070_11_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram4_run (by decide +kernel)

def box26070_11_gram2 : Tree 12 := .split 4 0xa39595a3a093ba53 3 10 (-118736341921659) box26070_11_gram3 box26070_11_gram4
private theorem box26070_11_gram2_checked : box26070_11_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box26070_11_gram2_run box26070_11_gram2_left_eq box26070_11_gram2_right_eq box26070_11_gram3_checked box26070_11_gram4_checked

private def box26070_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram1_right.bind (run row26070Orientation.signs 1 0xa083))).map Grid.toRows)
private def box26070_11_gram5_run0 : Option (Grid 12) := box26070_11_gram5_run0Rows.map Grid.ofRows
private theorem box26070_11_gram5_run0_eq : (box26070_11_gram1_right.bind (run row26070Orientation.signs 1 0xa083)) = box26070_11_gram5_run0 := by decide +kernel

private theorem box26070_11_gram5_run : box26070_11_gram1_right.bind (run row26070Orientation.signs 1 0xa083) = box26070_11_gram5_run0 :=
  box26070_11_gram5_run0_eq

private def box26070_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram5_run0 0 0 1 10 (65733297632839) false).map Grid.toRows)
private def box26070_11_gram5_left : Option (Grid 12) := box26070_11_gram5_leftRows.map Grid.ofRows
private theorem box26070_11_gram5_left_eq : splitChild? row26070Orientation.signs box26070_11_gram5_run0 0 0 1 10 (65733297632839) false = box26070_11_gram5_left := by decide +kernel

private def box26070_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram5_run0 0 0 1 10 (65733297632839) true).map Grid.toRows)
private def box26070_11_gram5_right : Option (Grid 12) := box26070_11_gram5_rightRows.map Grid.ofRows
private theorem box26070_11_gram5_right_eq : splitChild? row26070Orientation.signs box26070_11_gram5_run0 0 0 1 10 (65733297632839) true = box26070_11_gram5_right := by decide +kernel

private def box26070_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram5_left.bind (run row26070Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box26070_11_gram6_run0 : Option (Grid 12) := box26070_11_gram6_run0Rows.map Grid.ofRows
private theorem box26070_11_gram6_run0_eq : (box26070_11_gram5_left.bind (run row26070Orientation.signs 2 0xa041a031)) = box26070_11_gram6_run0 := by decide +kernel

private theorem box26070_11_gram6_run : box26070_11_gram5_left.bind (run row26070Orientation.signs 2 0xa041a031) = box26070_11_gram6_run0 :=
  box26070_11_gram6_run0_eq

def box26070_11_gram6 : Tree 12 := .close 2 0xa041a031
private theorem box26070_11_gram6_checked : box26070_11_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box26070_11_gram6_run (by decide +kernel)

private def box26070_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram5_right.bind (run row26070Orientation.signs 7 0x30a1a031a083807387a1a081a051))).map Grid.toRows)
private def box26070_11_gram7_run0 : Option (Grid 12) := box26070_11_gram7_run0Rows.map Grid.ofRows
private theorem box26070_11_gram7_run0_eq : (box26070_11_gram5_right.bind (run row26070Orientation.signs 7 0x30a1a031a083807387a1a081a051)) = box26070_11_gram7_run0 := by decide +kernel

private theorem box26070_11_gram7_run : box26070_11_gram5_right.bind (run row26070Orientation.signs 7 0x30a1a031a083807387a1a081a051) = box26070_11_gram7_run0 :=
  box26070_11_gram7_run0_eq

def box26070_11_gram7 : Tree 12 := .close 7 0x30a1a031a083807387a1a081a051
private theorem box26070_11_gram7_checked : box26070_11_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram7_run (by decide +kernel)

def box26070_11_gram5 : Tree 12 := .split 1 0xa083 1 10 (65733297632839) box26070_11_gram6 box26070_11_gram7
private theorem box26070_11_gram5_checked : box26070_11_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box26070_11_gram5_run box26070_11_gram5_left_eq box26070_11_gram5_right_eq box26070_11_gram6_checked box26070_11_gram7_checked

def box26070_11_gram1 : Tree 12 := .split 19 0x32102130321032712130321032712130321032712130321050973271b0512130327121303210 3 10 (-88317786907027) box26070_11_gram2 box26070_11_gram5
private theorem box26070_11_gram1_checked : box26070_11_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_11_gram1_run box26070_11_gram1_left_eq box26070_11_gram1_right_eq box26070_11_gram2_checked box26070_11_gram5_checked

private def box26070_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram0_right.bind (run row26070Orientation.signs 14 0x2130321032712130321021303210327121303210b1a5ba8132712130))).map Grid.toRows)
private def box26070_11_gram8_run0 : Option (Grid 12) := box26070_11_gram8_run0Rows.map Grid.ofRows
private theorem box26070_11_gram8_run0_eq : (box26070_11_gram0_right.bind (run row26070Orientation.signs 14 0x2130321032712130321021303210327121303210b1a5ba8132712130)) = box26070_11_gram8_run0 := by decide +kernel

private theorem box26070_11_gram8_run : box26070_11_gram0_right.bind (run row26070Orientation.signs 14 0x2130321032712130321021303210327121303210b1a5ba8132712130) = box26070_11_gram8_run0 :=
  box26070_11_gram8_run0_eq

private def box26070_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram8_run0 0 0 3 10 (-89335647872181) false).map Grid.toRows)
private def box26070_11_gram8_left : Option (Grid 12) := box26070_11_gram8_leftRows.map Grid.ofRows
private theorem box26070_11_gram8_left_eq : splitChild? row26070Orientation.signs box26070_11_gram8_run0 0 0 3 10 (-89335647872181) false = box26070_11_gram8_left := by decide +kernel

private def box26070_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram8_run0 0 0 3 10 (-89335647872181) true).map Grid.toRows)
private def box26070_11_gram8_right : Option (Grid 12) := box26070_11_gram8_rightRows.map Grid.ofRows
private theorem box26070_11_gram8_right_eq : splitChild? row26070Orientation.signs box26070_11_gram8_run0 0 0 3 10 (-89335647872181) true = box26070_11_gram8_right := by decide +kernel

private def box26070_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093))).map Grid.toRows)
private def box26070_11_gram9_run0 : Option (Grid 12) := box26070_11_gram9_run0Rows.map Grid.ofRows
private theorem box26070_11_gram9_run0_eq : (box26070_11_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093)) = box26070_11_gram9_run0 := by decide +kernel

private theorem box26070_11_gram9_run : box26070_11_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093) = box26070_11_gram9_run0 :=
  box26070_11_gram9_run0_eq

private def box26070_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram9_run0 0 0 3 10 (-118933722668096) false).map Grid.toRows)
private def box26070_11_gram9_left : Option (Grid 12) := box26070_11_gram9_leftRows.map Grid.ofRows
private theorem box26070_11_gram9_left_eq : splitChild? row26070Orientation.signs box26070_11_gram9_run0 0 0 3 10 (-118933722668096) false = box26070_11_gram9_left := by decide +kernel

private def box26070_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram9_run0 0 0 3 10 (-118933722668096) true).map Grid.toRows)
private def box26070_11_gram9_right : Option (Grid 12) := box26070_11_gram9_rightRows.map Grid.ofRows
private theorem box26070_11_gram9_right_eq : splitChild? row26070Orientation.signs box26070_11_gram9_run0 0 0 3 10 (-118933722668096) true = box26070_11_gram9_right := by decide +kernel

private def box26070_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram9_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_11_gram10_run0 : Option (Grid 12) := box26070_11_gram10_run0Rows.map Grid.ofRows
private theorem box26070_11_gram10_run0_eq : (box26070_11_gram9_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_11_gram10_run0 := by decide +kernel

private theorem box26070_11_gram10_run : box26070_11_gram9_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_11_gram10_run0 :=
  box26070_11_gram10_run0_eq

def box26070_11_gram10 : Tree 12 := .close 1 0xa031
private theorem box26070_11_gram10_checked : box26070_11_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box26070_11_gram10_run (by decide +kernel)

private def box26070_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram9_right.bind (run row26070Orientation.signs 4 0x8073509787a3a073))).map Grid.toRows)
private def box26070_11_gram11_run0 : Option (Grid 12) := box26070_11_gram11_run0Rows.map Grid.ofRows
private theorem box26070_11_gram11_run0_eq : (box26070_11_gram9_right.bind (run row26070Orientation.signs 4 0x8073509787a3a073)) = box26070_11_gram11_run0 := by decide +kernel

private theorem box26070_11_gram11_run : box26070_11_gram9_right.bind (run row26070Orientation.signs 4 0x8073509787a3a073) = box26070_11_gram11_run0 :=
  box26070_11_gram11_run0_eq

private def box26070_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram11_run0 0 0 1 10 (118299632763702) false).map Grid.toRows)
private def box26070_11_gram11_left : Option (Grid 12) := box26070_11_gram11_leftRows.map Grid.ofRows
private theorem box26070_11_gram11_left_eq : splitChild? row26070Orientation.signs box26070_11_gram11_run0 0 0 1 10 (118299632763702) false = box26070_11_gram11_left := by decide +kernel

private def box26070_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram11_run0 0 0 1 10 (118299632763702) true).map Grid.toRows)
private def box26070_11_gram11_right : Option (Grid 12) := box26070_11_gram11_rightRows.map Grid.ofRows
private theorem box26070_11_gram11_right_eq : splitChild? row26070Orientation.signs box26070_11_gram11_run0 0 0 1 10 (118299632763702) true = box26070_11_gram11_right := by decide +kernel

private def box26070_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram11_left.bind (run row26070Orientation.signs 8 0xba818193978398404051954154a150a1))).map Grid.toRows)
private def box26070_11_gram12_run0 : Option (Grid 12) := box26070_11_gram12_run0Rows.map Grid.ofRows
private theorem box26070_11_gram12_run0_eq : (box26070_11_gram11_left.bind (run row26070Orientation.signs 8 0xba818193978398404051954154a150a1)) = box26070_11_gram12_run0 := by decide +kernel

private theorem box26070_11_gram12_run : box26070_11_gram11_left.bind (run row26070Orientation.signs 8 0xba818193978398404051954154a150a1) = box26070_11_gram12_run0 :=
  box26070_11_gram12_run0_eq

private def box26070_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram12_run0 0 0 3 10 (-104134685270139) false).map Grid.toRows)
private def box26070_11_gram12_left : Option (Grid 12) := box26070_11_gram12_leftRows.map Grid.ofRows
private theorem box26070_11_gram12_left_eq : splitChild? row26070Orientation.signs box26070_11_gram12_run0 0 0 3 10 (-104134685270139) false = box26070_11_gram12_left := by decide +kernel

private def box26070_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram12_run0 0 0 3 10 (-104134685270139) true).map Grid.toRows)
private def box26070_11_gram12_right : Option (Grid 12) := box26070_11_gram12_rightRows.map Grid.ofRows
private theorem box26070_11_gram12_right_eq : splitChild? row26070Orientation.signs box26070_11_gram12_run0 0 0 3 10 (-104134685270139) true = box26070_11_gram12_right := by decide +kernel

private def box26070_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram12_left.bind (run row26070Orientation.signs 1 0xa931))).map Grid.toRows)
private def box26070_11_gram13_run0 : Option (Grid 12) := box26070_11_gram13_run0Rows.map Grid.ofRows
private theorem box26070_11_gram13_run0_eq : (box26070_11_gram12_left.bind (run row26070Orientation.signs 1 0xa931)) = box26070_11_gram13_run0 := by decide +kernel

private theorem box26070_11_gram13_run : box26070_11_gram12_left.bind (run row26070Orientation.signs 1 0xa931) = box26070_11_gram13_run0 :=
  box26070_11_gram13_run0_eq

def box26070_11_gram13 : Tree 12 := .close 1 0xa931
private theorem box26070_11_gram13_checked : box26070_11_gram13.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box26070_11_gram13_run (by decide +kernel)

private def box26070_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram12_right.bind (run row26070Orientation.signs 32 0xb976b795b9757692b962b781b2818271b72192a0a290218075a9a29792b6b296b9a5819397838073b781b28182719270a940713098a387a395a390a370a3a073))).map Grid.toRows)
private def box26070_11_gram14_run0 : Option (Grid 12) := box26070_11_gram14_run0Rows.map Grid.ofRows
private theorem box26070_11_gram14_run0_eq : (box26070_11_gram12_right.bind (run row26070Orientation.signs 32 0xb976b795b9757692b962b781b2818271b72192a0a290218075a9a29792b6b296b9a5819397838073b781b28182719270a940713098a387a395a390a370a3a073)) = box26070_11_gram14_run0 := by decide +kernel

private theorem box26070_11_gram14_run : box26070_11_gram12_right.bind (run row26070Orientation.signs 32 0xb976b795b9757692b962b781b2818271b72192a0a290218075a9a29792b6b296b9a5819397838073b781b28182719270a940713098a387a395a390a370a3a073) = box26070_11_gram14_run0 :=
  box26070_11_gram14_run0_eq

def box26070_11_gram14 : Tree 12 := .close 32 0xb976b795b9757692b962b781b2818271b72192a0a290218075a9a29792b6b296b9a5819397838073b781b28182719270a940713098a387a395a390a370a3a073
private theorem box26070_11_gram14_checked : box26070_11_gram14.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram14_run (by decide +kernel)

def box26070_11_gram12 : Tree 12 := .split 8 0xba818193978398404051954154a150a1 3 10 (-104134685270139) box26070_11_gram13 box26070_11_gram14
private theorem box26070_11_gram12_checked : box26070_11_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box26070_11_gram12_run box26070_11_gram12_left_eq box26070_11_gram12_right_eq box26070_11_gram13_checked box26070_11_gram14_checked

private def box26070_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram11_right.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_11_gram15_run0 : Option (Grid 12) := box26070_11_gram15_run0Rows.map Grid.ofRows
private theorem box26070_11_gram15_run0_eq : (box26070_11_gram11_right.bind (run row26070Orientation.signs 1 0xa031)) = box26070_11_gram15_run0 := by decide +kernel

private theorem box26070_11_gram15_run : box26070_11_gram11_right.bind (run row26070Orientation.signs 1 0xa031) = box26070_11_gram15_run0 :=
  box26070_11_gram15_run0_eq

def box26070_11_gram15 : Tree 12 := .close 1 0xa031
private theorem box26070_11_gram15_checked : box26070_11_gram15.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram15_run (by decide +kernel)

def box26070_11_gram11 : Tree 12 := .split 4 0x8073509787a3a073 1 10 (118299632763702) box26070_11_gram12 box26070_11_gram15
private theorem box26070_11_gram11_checked : box26070_11_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box26070_11_gram11_run box26070_11_gram11_left_eq box26070_11_gram11_right_eq box26070_11_gram12_checked box26070_11_gram15_checked

def box26070_11_gram9 : Tree 12 := .split 2 0x91a3a093 3 10 (-118933722668096) box26070_11_gram10 box26070_11_gram11
private theorem box26070_11_gram9_checked : box26070_11_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box26070_11_gram9_run box26070_11_gram9_left_eq box26070_11_gram9_right_eq box26070_11_gram10_checked box26070_11_gram11_checked

private def box26070_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram8_right.bind (run row26070Orientation.signs 3 0x2180827187a3))).map Grid.toRows)
private def box26070_11_gram16_run0 : Option (Grid 12) := box26070_11_gram16_run0Rows.map Grid.ofRows
private theorem box26070_11_gram16_run0_eq : (box26070_11_gram8_right.bind (run row26070Orientation.signs 3 0x2180827187a3)) = box26070_11_gram16_run0 := by decide +kernel

private theorem box26070_11_gram16_run : box26070_11_gram8_right.bind (run row26070Orientation.signs 3 0x2180827187a3) = box26070_11_gram16_run0 :=
  box26070_11_gram16_run0_eq

private def box26070_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram16_run0 0 0 1 10 (134942563578091) false).map Grid.toRows)
private def box26070_11_gram16_left : Option (Grid 12) := box26070_11_gram16_leftRows.map Grid.ofRows
private theorem box26070_11_gram16_left_eq : splitChild? row26070Orientation.signs box26070_11_gram16_run0 0 0 1 10 (134942563578091) false = box26070_11_gram16_left := by decide +kernel

private def box26070_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram16_run0 0 0 1 10 (134942563578091) true).map Grid.toRows)
private def box26070_11_gram16_right : Option (Grid 12) := box26070_11_gram16_rightRows.map Grid.ofRows
private theorem box26070_11_gram16_right_eq : splitChild? row26070Orientation.signs box26070_11_gram16_run0 0 0 1 10 (134942563578091) true = box26070_11_gram16_right := by decide +kernel

private theorem box26070_11_gram17_run : box26070_11_gram16_left.bind (run row26070Orientation.signs 0 0x0) = box26070_11_gram16_left :=
  run_from_zero row26070Orientation.signs 0 box26070_11_gram16_left

private def box26070_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram16_left 0 0 3 10 (-57961904678320) false).map Grid.toRows)
private def box26070_11_gram17_left : Option (Grid 12) := box26070_11_gram17_leftRows.map Grid.ofRows
private theorem box26070_11_gram17_left_eq : splitChild? row26070Orientation.signs box26070_11_gram16_left 0 0 3 10 (-57961904678320) false = box26070_11_gram17_left := by decide +kernel

private def box26070_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram16_left 0 0 3 10 (-57961904678320) true).map Grid.toRows)
private def box26070_11_gram17_right : Option (Grid 12) := box26070_11_gram17_rightRows.map Grid.ofRows
private theorem box26070_11_gram17_right_eq : splitChild? row26070Orientation.signs box26070_11_gram16_left 0 0 3 10 (-57961904678320) true = box26070_11_gram17_right := by decide +kernel

private def box26070_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram17_left.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_11_gram18_run0 : Option (Grid 12) := box26070_11_gram18_run0Rows.map Grid.ofRows
private theorem box26070_11_gram18_run0_eq : (box26070_11_gram17_left.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_11_gram18_run0 := by decide +kernel

private theorem box26070_11_gram18_run : box26070_11_gram17_left.bind (run row26070Orientation.signs 1 0x87a3) = box26070_11_gram18_run0 :=
  box26070_11_gram18_run0_eq

private def box26070_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram18_run0 0 0 1 10 (116883496562485) false).map Grid.toRows)
private def box26070_11_gram18_left : Option (Grid 12) := box26070_11_gram18_leftRows.map Grid.ofRows
private theorem box26070_11_gram18_left_eq : splitChild? row26070Orientation.signs box26070_11_gram18_run0 0 0 1 10 (116883496562485) false = box26070_11_gram18_left := by decide +kernel

private def box26070_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram18_run0 0 0 1 10 (116883496562485) true).map Grid.toRows)
private def box26070_11_gram18_right : Option (Grid 12) := box26070_11_gram18_rightRows.map Grid.ofRows
private theorem box26070_11_gram18_right_eq : splitChild? row26070Orientation.signs box26070_11_gram18_run0 0 0 1 10 (116883496562485) true = box26070_11_gram18_right := by decide +kernel

private def box26070_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram18_left.bind (run row26070Orientation.signs 6 0x5097a05195415097917354a1))).map Grid.toRows)
private def box26070_11_gram19_run0 : Option (Grid 12) := box26070_11_gram19_run0Rows.map Grid.ofRows
private theorem box26070_11_gram19_run0_eq : (box26070_11_gram18_left.bind (run row26070Orientation.signs 6 0x5097a05195415097917354a1)) = box26070_11_gram19_run0 := by decide +kernel

private theorem box26070_11_gram19_run : box26070_11_gram18_left.bind (run row26070Orientation.signs 6 0x5097a05195415097917354a1) = box26070_11_gram19_run0 :=
  box26070_11_gram19_run0_eq

private def box26070_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram19_run0 0 0 3 10 (-73648776275251) false).map Grid.toRows)
private def box26070_11_gram19_left : Option (Grid 12) := box26070_11_gram19_leftRows.map Grid.ofRows
private theorem box26070_11_gram19_left_eq : splitChild? row26070Orientation.signs box26070_11_gram19_run0 0 0 3 10 (-73648776275251) false = box26070_11_gram19_left := by decide +kernel

private def box26070_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram19_run0 0 0 3 10 (-73648776275251) true).map Grid.toRows)
private def box26070_11_gram19_right : Option (Grid 12) := box26070_11_gram19_rightRows.map Grid.ofRows
private theorem box26070_11_gram19_right_eq : splitChild? row26070Orientation.signs box26070_11_gram19_run0 0 0 3 10 (-73648776275251) true = box26070_11_gram19_right := by decide +kernel

private def box26070_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram19_left.bind (run row26070Orientation.signs 24 0x927121808271954121809173b281a281b08182712180a940819397838271405150a498a387a395a390a3a093a0734051))).map Grid.toRows)
private def box26070_11_gram20_run0 : Option (Grid 12) := box26070_11_gram20_run0Rows.map Grid.ofRows
private theorem box26070_11_gram20_run0_eq : (box26070_11_gram19_left.bind (run row26070Orientation.signs 24 0x927121808271954121809173b281a281b08182712180a940819397838271405150a498a387a395a390a3a093a0734051)) = box26070_11_gram20_run0 := by decide +kernel

private theorem box26070_11_gram20_run : box26070_11_gram19_left.bind (run row26070Orientation.signs 24 0x927121808271954121809173b281a281b08182712180a940819397838271405150a498a387a395a390a3a093a0734051) = box26070_11_gram20_run0 :=
  box26070_11_gram20_run0_eq

private def box26070_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram20_run0 0 0 1 10 (107853963054682) false).map Grid.toRows)
private def box26070_11_gram20_left : Option (Grid 12) := box26070_11_gram20_leftRows.map Grid.ofRows
private theorem box26070_11_gram20_left_eq : splitChild? row26070Orientation.signs box26070_11_gram20_run0 0 0 1 10 (107853963054682) false = box26070_11_gram20_left := by decide +kernel

private def box26070_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_11_gram20_run0 0 0 1 10 (107853963054682) true).map Grid.toRows)
private def box26070_11_gram20_right : Option (Grid 12) := box26070_11_gram20_rightRows.map Grid.ofRows
private theorem box26070_11_gram20_right_eq : splitChild? row26070Orientation.signs box26070_11_gram20_run0 0 0 1 10 (107853963054682) true = box26070_11_gram20_right := by decide +kernel

private def box26070_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram20_left.bind (run row26070Orientation.signs 22 0x85b282b152a1b281854152b084a082a0a290b0a892b6b296b9a580a354a192a150a140a1ba81a971a271a031))).map Grid.toRows)
private def box26070_11_gram21_run0 : Option (Grid 12) := box26070_11_gram21_run0Rows.map Grid.ofRows
private theorem box26070_11_gram21_run0_eq : (box26070_11_gram20_left.bind (run row26070Orientation.signs 22 0x85b282b152a1b281854152b084a082a0a290b0a892b6b296b9a580a354a192a150a140a1ba81a971a271a031)) = box26070_11_gram21_run0 := by decide +kernel

private theorem box26070_11_gram21_run : box26070_11_gram20_left.bind (run row26070Orientation.signs 22 0x85b282b152a1b281854152b084a082a0a290b0a892b6b296b9a580a354a192a150a140a1ba81a971a271a031) = box26070_11_gram21_run0 :=
  box26070_11_gram21_run0_eq

def box26070_11_gram21 : Tree 12 := .close 22 0x85b282b152a1b281854152b084a082a0a290b0a892b6b296b9a580a354a192a150a140a1ba81a971a271a031
private theorem box26070_11_gram21_checked : box26070_11_gram21.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box26070_11_gram21_run (by decide +kernel)

private def box26070_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram20_right.bind (run row26070Orientation.signs 23 0x21a921b8a29792b6b296b9758193b96292a1b281a971a2719541b721b7a8a29792b6b296b9a5b1a591a454a1ba81))).map Grid.toRows)
private def box26070_11_gram22_run0 : Option (Grid 12) := box26070_11_gram22_run0Rows.map Grid.ofRows
private theorem box26070_11_gram22_run0_eq : (box26070_11_gram20_right.bind (run row26070Orientation.signs 23 0x21a921b8a29792b6b296b9758193b96292a1b281a971a2719541b721b7a8a29792b6b296b9a5b1a591a454a1ba81)) = box26070_11_gram22_run0 := by decide +kernel

private theorem box26070_11_gram22_run : box26070_11_gram20_right.bind (run row26070Orientation.signs 23 0x21a921b8a29792b6b296b9758193b96292a1b281a971a2719541b721b7a8a29792b6b296b9a5b1a591a454a1ba81) = box26070_11_gram22_run0 :=
  box26070_11_gram22_run0_eq

def box26070_11_gram22 : Tree 12 := .close 23 0x21a921b8a29792b6b296b9758193b96292a1b281a971a2719541b721b7a8a29792b6b296b9a5b1a591a454a1ba81
private theorem box26070_11_gram22_checked : box26070_11_gram22.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram22_run (by decide +kernel)

def box26070_11_gram20 : Tree 12 := .split 24 0x927121808271954121809173b281a281b08182712180a940819397838271405150a498a387a395a390a3a093a0734051 1 10 (107853963054682) box26070_11_gram21 box26070_11_gram22
private theorem box26070_11_gram20_checked : box26070_11_gram20.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box26070_11_gram20_run box26070_11_gram20_left_eq box26070_11_gram20_right_eq box26070_11_gram21_checked box26070_11_gram22_checked

private def box26070_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram19_right.bind (run row26070Orientation.signs 3 0x30a1a083a031))).map Grid.toRows)
private def box26070_11_gram23_run0 : Option (Grid 12) := box26070_11_gram23_run0Rows.map Grid.ofRows
private theorem box26070_11_gram23_run0_eq : (box26070_11_gram19_right.bind (run row26070Orientation.signs 3 0x30a1a083a031)) = box26070_11_gram23_run0 := by decide +kernel

private theorem box26070_11_gram23_run : box26070_11_gram19_right.bind (run row26070Orientation.signs 3 0x30a1a083a031) = box26070_11_gram23_run0 :=
  box26070_11_gram23_run0_eq

def box26070_11_gram23 : Tree 12 := .close 3 0x30a1a083a031
private theorem box26070_11_gram23_checked : box26070_11_gram23.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram23_run (by decide +kernel)

def box26070_11_gram19 : Tree 12 := .split 6 0x5097a05195415097917354a1 3 10 (-73648776275251) box26070_11_gram20 box26070_11_gram23
private theorem box26070_11_gram19_checked : box26070_11_gram19.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box26070_11_gram19_run box26070_11_gram19_left_eq box26070_11_gram19_right_eq box26070_11_gram20_checked box26070_11_gram23_checked

private def box26070_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram18_right.bind (run row26070Orientation.signs 15 0x82908210219792b6b2968193b281b97182712180b7a8b1a591a4ba818271))).map Grid.toRows)
private def box26070_11_gram24_run0 : Option (Grid 12) := box26070_11_gram24_run0Rows.map Grid.ofRows
private theorem box26070_11_gram24_run0_eq : (box26070_11_gram18_right.bind (run row26070Orientation.signs 15 0x82908210219792b6b2968193b281b97182712180b7a8b1a591a4ba818271)) = box26070_11_gram24_run0 := by decide +kernel

private theorem box26070_11_gram24_run : box26070_11_gram18_right.bind (run row26070Orientation.signs 15 0x82908210219792b6b2968193b281b97182712180b7a8b1a591a4ba818271) = box26070_11_gram24_run0 :=
  box26070_11_gram24_run0_eq

def box26070_11_gram24 : Tree 12 := .close 15 0x82908210219792b6b2968193b281b97182712180b7a8b1a591a4ba818271
private theorem box26070_11_gram24_checked : box26070_11_gram24.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram24_run (by decide +kernel)

def box26070_11_gram18 : Tree 12 := .split 1 0x87a3 1 10 (116883496562485) box26070_11_gram19 box26070_11_gram24
private theorem box26070_11_gram18_checked : box26070_11_gram18.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box26070_11_gram18_run box26070_11_gram18_left_eq box26070_11_gram18_right_eq box26070_11_gram19_checked box26070_11_gram24_checked

private def box26070_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram17_right.bind (run row26070Orientation.signs 1 0xa873))).map Grid.toRows)
private def box26070_11_gram25_run0 : Option (Grid 12) := box26070_11_gram25_run0Rows.map Grid.ofRows
private theorem box26070_11_gram25_run0_eq : (box26070_11_gram17_right.bind (run row26070Orientation.signs 1 0xa873)) = box26070_11_gram25_run0 := by decide +kernel

private theorem box26070_11_gram25_run : box26070_11_gram17_right.bind (run row26070Orientation.signs 1 0xa873) = box26070_11_gram25_run0 :=
  box26070_11_gram25_run0_eq

def box26070_11_gram25 : Tree 12 := .close 1 0xa873
private theorem box26070_11_gram25_checked : box26070_11_gram25.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram25_run (by decide +kernel)

def box26070_11_gram17 : Tree 12 := .split 0 0x0 3 10 (-57961904678320) box26070_11_gram18 box26070_11_gram25
private theorem box26070_11_gram17_checked : box26070_11_gram17.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box26070_11_gram17_run box26070_11_gram17_left_eq box26070_11_gram17_right_eq box26070_11_gram18_checked box26070_11_gram25_checked

private def box26070_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_11_gram16_right.bind (run row26070Orientation.signs 9 0xb296b281b97192718271b7a8b1a591a4ba81))).map Grid.toRows)
private def box26070_11_gram26_run0 : Option (Grid 12) := box26070_11_gram26_run0Rows.map Grid.ofRows
private theorem box26070_11_gram26_run0_eq : (box26070_11_gram16_right.bind (run row26070Orientation.signs 9 0xb296b281b97192718271b7a8b1a591a4ba81)) = box26070_11_gram26_run0 := by decide +kernel

private theorem box26070_11_gram26_run : box26070_11_gram16_right.bind (run row26070Orientation.signs 9 0xb296b281b97192718271b7a8b1a591a4ba81) = box26070_11_gram26_run0 :=
  box26070_11_gram26_run0_eq

def box26070_11_gram26 : Tree 12 := .close 9 0xb296b281b97192718271b7a8b1a591a4ba81
private theorem box26070_11_gram26_checked : box26070_11_gram26.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box26070_11_gram26_run (by decide +kernel)

def box26070_11_gram16 : Tree 12 := .split 3 0x2180827187a3 1 10 (134942563578091) box26070_11_gram17 box26070_11_gram26
private theorem box26070_11_gram16_checked : box26070_11_gram16.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box26070_11_gram16_run box26070_11_gram16_left_eq box26070_11_gram16_right_eq box26070_11_gram17_checked box26070_11_gram26_checked

def box26070_11_gram8 : Tree 12 := .split 14 0x2130321032712130321021303210327121303210b1a5ba8132712130 3 10 (-89335647872181) box26070_11_gram9 box26070_11_gram16
private theorem box26070_11_gram8_checked : box26070_11_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_11_gram8_run box26070_11_gram8_left_eq box26070_11_gram8_right_eq box26070_11_gram9_checked box26070_11_gram16_checked

def box26070_11_gram0 : Tree 12 := .split 8 0x9571a194819397839541543143809840 1 10 (98824429546880) box26070_11_gram1 box26070_11_gram8
private theorem box26070_11_gram0_checked : box26070_11_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_11_start = true :=
  Tree.checkToFrom_split_eq box26070_11_gram0_run box26070_11_gram0_left_eq box26070_11_gram0_right_eq box26070_11_gram1_checked box26070_11_gram8_checked

def box26070_11 : CoherenceTree 12 := .box box26070_11_gram0

theorem box26070_11_checked : box26070_11.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26070_11_gram0)
    box26070_11_start_eq box26070_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
