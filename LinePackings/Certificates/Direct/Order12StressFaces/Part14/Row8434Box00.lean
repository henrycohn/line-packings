module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box8434_0_start : Option (Grid 12) := box8434_0_startRows.map Grid.ofRows
private theorem box8434_0_start_eq : (some (angleStart row8434Pattern row8434Cuts (203787883138514, 204157319045446))) = box8434_0_start := by decide +kernel

private def box8434_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_start.bind (run row8434Orientation.signs 14 0x7143213032102130321054b976a864a887a6ba959874817440312130))).map Grid.toRows)
private def box8434_0_gram0_run0 : Option (Grid 12) := box8434_0_gram0_run0Rows.map Grid.ofRows
private theorem box8434_0_gram0_run0_eq : (box8434_0_start.bind (run row8434Orientation.signs 14 0x7143213032102130321054b976a864a887a6ba959874817440312130)) = box8434_0_gram0_run0 := by decide +kernel

private theorem box8434_0_gram0_run : box8434_0_start.bind (run row8434Orientation.signs 14 0x7143213032102130321054b976a864a887a6ba959874817440312130) = box8434_0_gram0_run0 :=
  box8434_0_gram0_run0_eq

private def box8434_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram0_run0 0 0 1 8 (121189748390332) false).map Grid.toRows)
private def box8434_0_gram0_left : Option (Grid 12) := box8434_0_gram0_leftRows.map Grid.ofRows
private theorem box8434_0_gram0_left_eq : splitChild? row8434Orientation.signs box8434_0_gram0_run0 0 0 1 8 (121189748390332) false = box8434_0_gram0_left := by decide +kernel

private def box8434_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram0_run0 0 0 1 8 (121189748390332) true).map Grid.toRows)
private def box8434_0_gram0_right : Option (Grid 12) := box8434_0_gram0_rightRows.map Grid.ofRows
private theorem box8434_0_gram0_right_eq : splitChild? row8434Orientation.signs box8434_0_gram0_run0 0 0 1 8 (121189748390332) true = box8434_0_gram0_right := by decide +kernel

private def box8434_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_0_gram1_run0 : Option (Grid 12) := box8434_0_gram1_run0Rows.map Grid.ofRows
private theorem box8434_0_gram1_run0_eq : (box8434_0_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_0_gram1_run0 := by decide +kernel

private theorem box8434_0_gram1_run : box8434_0_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_0_gram1_run0 :=
  box8434_0_gram1_run0_eq

private def box8434_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram1_run0 0 0 1 7 (65998897179087) false).map Grid.toRows)
private def box8434_0_gram1_left : Option (Grid 12) := box8434_0_gram1_leftRows.map Grid.ofRows
private theorem box8434_0_gram1_left_eq : splitChild? row8434Orientation.signs box8434_0_gram1_run0 0 0 1 7 (65998897179087) false = box8434_0_gram1_left := by decide +kernel

private def box8434_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram1_run0 0 0 1 7 (65998897179087) true).map Grid.toRows)
private def box8434_0_gram1_right : Option (Grid 12) := box8434_0_gram1_rightRows.map Grid.ofRows
private theorem box8434_0_gram1_right_eq : splitChild? row8434Orientation.signs box8434_0_gram1_run0 0 0 1 7 (65998897179087) true = box8434_0_gram1_right := by decide +kernel

private def box8434_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram1_left.bind (run row8434Orientation.signs 7 0xa0419041804191a4a17440717031))).map Grid.toRows)
private def box8434_0_gram2_run0 : Option (Grid 12) := box8434_0_gram2_run0Rows.map Grid.ofRows
private theorem box8434_0_gram2_run0_eq : (box8434_0_gram1_left.bind (run row8434Orientation.signs 7 0xa0419041804191a4a17440717031)) = box8434_0_gram2_run0 := by decide +kernel

private theorem box8434_0_gram2_run : box8434_0_gram1_left.bind (run row8434Orientation.signs 7 0xa0419041804191a4a17440717031) = box8434_0_gram2_run0 :=
  box8434_0_gram2_run0_eq

private def box8434_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram2_run0 0 0 1 8 (79705963062775) false).map Grid.toRows)
private def box8434_0_gram2_left : Option (Grid 12) := box8434_0_gram2_leftRows.map Grid.ofRows
private theorem box8434_0_gram2_left_eq : splitChild? row8434Orientation.signs box8434_0_gram2_run0 0 0 1 8 (79705963062775) false = box8434_0_gram2_left := by decide +kernel

private def box8434_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram2_run0 0 0 1 8 (79705963062775) true).map Grid.toRows)
private def box8434_0_gram2_right : Option (Grid 12) := box8434_0_gram2_rightRows.map Grid.ofRows
private theorem box8434_0_gram2_right_eq : splitChild? row8434Orientation.signs box8434_0_gram2_run0 0 0 1 8 (79705963062775) true = box8434_0_gram2_right := by decide +kernel

private def box8434_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram2_left.bind (run row8434Orientation.signs 9 0x6120729660747691649172a861a8a8949841))).map Grid.toRows)
private def box8434_0_gram3_run0 : Option (Grid 12) := box8434_0_gram3_run0Rows.map Grid.ofRows
private theorem box8434_0_gram3_run0_eq : (box8434_0_gram2_left.bind (run row8434Orientation.signs 9 0x6120729660747691649172a861a8a8949841)) = box8434_0_gram3_run0 := by decide +kernel

private theorem box8434_0_gram3_run : box8434_0_gram2_left.bind (run row8434Orientation.signs 9 0x6120729660747691649172a861a8a8949841) = box8434_0_gram3_run0 :=
  box8434_0_gram3_run0_eq

private def box8434_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram3_run0 0 0 1 7 (39804387626498) false).map Grid.toRows)
private def box8434_0_gram3_left : Option (Grid 12) := box8434_0_gram3_leftRows.map Grid.ofRows
private theorem box8434_0_gram3_left_eq : splitChild? row8434Orientation.signs box8434_0_gram3_run0 0 0 1 7 (39804387626498) false = box8434_0_gram3_left := by decide +kernel

private def box8434_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram3_run0 0 0 1 7 (39804387626498) true).map Grid.toRows)
private def box8434_0_gram3_right : Option (Grid 12) := box8434_0_gram3_rightRows.map Grid.ofRows
private theorem box8434_0_gram3_right_eq : splitChild? row8434Orientation.signs box8434_0_gram3_run0 0 0 1 7 (39804387626498) true = box8434_0_gram3_right := by decide +kernel

private def box8434_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram3_left.bind (run row8434Orientation.signs 18 0x92819861926121306120321060a82198829692869874a074607482718071407187417031))).map Grid.toRows)
private def box8434_0_gram4_run0 : Option (Grid 12) := box8434_0_gram4_run0Rows.map Grid.ofRows
private theorem box8434_0_gram4_run0_eq : (box8434_0_gram3_left.bind (run row8434Orientation.signs 18 0x92819861926121306120321060a82198829692869874a074607482718071407187417031)) = box8434_0_gram4_run0 := by decide +kernel

private theorem box8434_0_gram4_run : box8434_0_gram3_left.bind (run row8434Orientation.signs 18 0x92819861926121306120321060a82198829692869874a074607482718071407187417031) = box8434_0_gram4_run0 :=
  box8434_0_gram4_run0_eq

def box8434_0_gram4 : Tree 12 := .close 18 0x92819861926121306120321060a82198829692869874a074607482718071407187417031
private theorem box8434_0_gram4_checked : box8434_0_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_0_gram4_run (by decide +kernel)

private def box8434_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram3_right.bind (run row8434Orientation.signs 7 0x8096907480746071407187417031))).map Grid.toRows)
private def box8434_0_gram5_run0 : Option (Grid 12) := box8434_0_gram5_run0Rows.map Grid.ofRows
private theorem box8434_0_gram5_run0_eq : (box8434_0_gram3_right.bind (run row8434Orientation.signs 7 0x8096907480746071407187417031)) = box8434_0_gram5_run0 := by decide +kernel

private theorem box8434_0_gram5_run : box8434_0_gram3_right.bind (run row8434Orientation.signs 7 0x8096907480746071407187417031) = box8434_0_gram5_run0 :=
  box8434_0_gram5_run0_eq

def box8434_0_gram5 : Tree 12 := .close 7 0x8096907480746071407187417031
private theorem box8434_0_gram5_checked : box8434_0_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_0_gram5_run (by decide +kernel)

def box8434_0_gram3 : Tree 12 := .split 9 0x6120729660747691649172a861a8a8949841 1 7 (39804387626498) box8434_0_gram4 box8434_0_gram5
private theorem box8434_0_gram3_checked : box8434_0_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_0_gram3_run box8434_0_gram3_left_eq box8434_0_gram3_right_eq box8434_0_gram4_checked box8434_0_gram5_checked

private def box8434_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram2_right.bind (run row8434Orientation.signs 2 0x61a89841))).map Grid.toRows)
private def box8434_0_gram6_run0 : Option (Grid 12) := box8434_0_gram6_run0Rows.map Grid.ofRows
private theorem box8434_0_gram6_run0_eq : (box8434_0_gram2_right.bind (run row8434Orientation.signs 2 0x61a89841)) = box8434_0_gram6_run0 := by decide +kernel

private theorem box8434_0_gram6_run : box8434_0_gram2_right.bind (run row8434Orientation.signs 2 0x61a89841) = box8434_0_gram6_run0 :=
  box8434_0_gram6_run0_eq

private def box8434_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram6_run0 0 0 1 7 (39804387626498) false).map Grid.toRows)
private def box8434_0_gram6_left : Option (Grid 12) := box8434_0_gram6_leftRows.map Grid.ofRows
private theorem box8434_0_gram6_left_eq : splitChild? row8434Orientation.signs box8434_0_gram6_run0 0 0 1 7 (39804387626498) false = box8434_0_gram6_left := by decide +kernel

private def box8434_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram6_run0 0 0 1 7 (39804387626498) true).map Grid.toRows)
private def box8434_0_gram6_right : Option (Grid 12) := box8434_0_gram6_rightRows.map Grid.ofRows
private theorem box8434_0_gram6_right_eq : splitChild? row8434Orientation.signs box8434_0_gram6_run0 0 0 1 7 (39804387626498) true = box8434_0_gram6_right := by decide +kernel

private def box8434_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram6_left.bind (run row8434Orientation.signs 29 0x60526591607151a06170a07450747054506276916591617061a854a7a89454a17691759160714071984161a891a451a4a1746074704376914371))).map Grid.toRows)
private def box8434_0_gram7_run0 : Option (Grid 12) := box8434_0_gram7_run0Rows.map Grid.ofRows
private theorem box8434_0_gram7_run0_eq : (box8434_0_gram6_left.bind (run row8434Orientation.signs 29 0x60526591607151a06170a07450747054506276916591617061a854a7a89454a17691759160714071984161a891a451a4a1746074704376914371)) = box8434_0_gram7_run0 := by decide +kernel

private theorem box8434_0_gram7_run : box8434_0_gram6_left.bind (run row8434Orientation.signs 29 0x60526591607151a06170a07450747054506276916591617061a854a7a89454a17691759160714071984161a891a451a4a1746074704376914371) = box8434_0_gram7_run0 :=
  box8434_0_gram7_run0_eq

def box8434_0_gram7 : Tree 12 := .close 29 0x60526591607151a06170a07450747054506276916591617061a854a7a89454a17691759160714071984161a891a451a4a1746074704376914371
private theorem box8434_0_gram7_checked : box8434_0_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_0_gram7_run (by decide +kernel)

private def box8434_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram6_right.bind (run row8434Orientation.signs 21 0x40755062605250a175916591617061a860a8809691a451a4a174a0749074769180716071407187417031))).map Grid.toRows)
private def box8434_0_gram8_run0 : Option (Grid 12) := box8434_0_gram8_run0Rows.map Grid.ofRows
private theorem box8434_0_gram8_run0_eq : (box8434_0_gram6_right.bind (run row8434Orientation.signs 21 0x40755062605250a175916591617061a860a8809691a451a4a174a0749074769180716071407187417031)) = box8434_0_gram8_run0 := by decide +kernel

private theorem box8434_0_gram8_run : box8434_0_gram6_right.bind (run row8434Orientation.signs 21 0x40755062605250a175916591617061a860a8809691a451a4a174a0749074769180716071407187417031) = box8434_0_gram8_run0 :=
  box8434_0_gram8_run0_eq

def box8434_0_gram8 : Tree 12 := .close 21 0x40755062605250a175916591617061a860a8809691a451a4a174a0749074769180716071407187417031
private theorem box8434_0_gram8_checked : box8434_0_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_0_gram8_run (by decide +kernel)

def box8434_0_gram6 : Tree 12 := .split 2 0x61a89841 1 7 (39804387626498) box8434_0_gram7 box8434_0_gram8
private theorem box8434_0_gram6_checked : box8434_0_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_0_gram6_run box8434_0_gram6_left_eq box8434_0_gram6_right_eq box8434_0_gram7_checked box8434_0_gram8_checked

def box8434_0_gram2 : Tree 12 := .split 7 0xa0419041804191a4a17440717031 1 8 (79705963062775) box8434_0_gram3 box8434_0_gram6
private theorem box8434_0_gram2_checked : box8434_0_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_0_gram2_run box8434_0_gram2_left_eq box8434_0_gram2_right_eq box8434_0_gram3_checked box8434_0_gram6_checked

private def box8434_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram1_right.bind (run row8434Orientation.signs 32 0x91a451a4b374a174a07490747143437160714071703176a864a861a8b487a8949874b0737143437187416397a09760978374714398a1769143719071874190417031403161a893a491a4a174817471434371))).map Grid.toRows)
private def box8434_0_gram9_run0 : Option (Grid 12) := box8434_0_gram9_run0Rows.map Grid.ofRows
private theorem box8434_0_gram9_run0_eq : (box8434_0_gram1_right.bind (run row8434Orientation.signs 32 0x91a451a4b374a174a07490747143437160714071703176a864a861a8b487a8949874b0737143437187416397a09760978374714398a1769143719071874190417031403161a893a491a4a174817471434371)) = box8434_0_gram9_run0 := by decide +kernel

private def box8434_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram9_run0.bind (run row8434Orientation.signs 9 0x91a451a4b374a174a0749074714343716071))).map Grid.toRows)
private def box8434_0_gram9_run32 : Option (Grid 12) := box8434_0_gram9_run32Rows.map Grid.ofRows
private theorem box8434_0_gram9_run32_eq : (box8434_0_gram9_run0.bind (run row8434Orientation.signs 9 0x91a451a4b374a174a0749074714343716071)) = box8434_0_gram9_run32 := by decide +kernel

private theorem box8434_0_gram9_run : box8434_0_gram1_right.bind (run row8434Orientation.signs 41 0x91a451a4b374a174a07490747143437160714071703176a864a861a8b487a8949874b0737143437187416397a09760978374714398a1769143719071874190417031403161a893a491a4a174817471434371) = box8434_0_gram9_run32 :=
  run_from_eq row8434Orientation.signs 32 9 0x91a451a4b374a174a07490747143437160714071703176a864a861a8b487a8949874b0737143437187416397a09760978374714398a1769143719071874190417031403161a893a491a4a174817471434371 box8434_0_gram9_run0_eq (box8434_0_gram9_run32_eq)

private def box8434_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram9_run32 0 0 1 8 (94186648995436) false).map Grid.toRows)
private def box8434_0_gram9_left : Option (Grid 12) := box8434_0_gram9_leftRows.map Grid.ofRows
private theorem box8434_0_gram9_left_eq : splitChild? row8434Orientation.signs box8434_0_gram9_run32 0 0 1 8 (94186648995436) false = box8434_0_gram9_left := by decide +kernel

private def box8434_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram9_run32 0 0 1 8 (94186648995436) true).map Grid.toRows)
private def box8434_0_gram9_right : Option (Grid 12) := box8434_0_gram9_rightRows.map Grid.ofRows
private theorem box8434_0_gram9_right_eq : splitChild? row8434Orientation.signs box8434_0_gram9_run32 0 0 1 8 (94186648995436) true = box8434_0_gram9_right := by decide +kernel

private def box8434_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram9_left.bind (run row8434Orientation.signs 17 0x806282919261613063a861a860a883a6829680969286a89498748371807187418031))).map Grid.toRows)
private def box8434_0_gram10_run0 : Option (Grid 12) := box8434_0_gram10_run0Rows.map Grid.ofRows
private theorem box8434_0_gram10_run0_eq : (box8434_0_gram9_left.bind (run row8434Orientation.signs 17 0x806282919261613063a861a860a883a6829680969286a89498748371807187418031)) = box8434_0_gram10_run0 := by decide +kernel

private theorem box8434_0_gram10_run : box8434_0_gram9_left.bind (run row8434Orientation.signs 17 0x806282919261613063a861a860a883a6829680969286a89498748371807187418031) = box8434_0_gram10_run0 :=
  box8434_0_gram10_run0_eq

def box8434_0_gram10 : Tree 12 := .close 17 0x806282919261613063a861a860a883a6829680969286a89498748371807187418031
private theorem box8434_0_gram10_checked : box8434_0_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_0_gram10_run (by decide +kernel)

private def box8434_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram9_right.bind (run row8434Orientation.signs 5 0x607176947691649161a8))).map Grid.toRows)
private def box8434_0_gram11_run0 : Option (Grid 12) := box8434_0_gram11_run0Rows.map Grid.ofRows
private theorem box8434_0_gram11_run0_eq : (box8434_0_gram9_right.bind (run row8434Orientation.signs 5 0x607176947691649161a8)) = box8434_0_gram11_run0 := by decide +kernel

private theorem box8434_0_gram11_run : box8434_0_gram9_right.bind (run row8434Orientation.signs 5 0x607176947691649161a8) = box8434_0_gram11_run0 :=
  box8434_0_gram11_run0_eq

private def box8434_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram11_run0 0 0 1 7 (86883429974405) false).map Grid.toRows)
private def box8434_0_gram11_left : Option (Grid 12) := box8434_0_gram11_leftRows.map Grid.ofRows
private theorem box8434_0_gram11_left_eq : splitChild? row8434Orientation.signs box8434_0_gram11_run0 0 0 1 7 (86883429974405) false = box8434_0_gram11_left := by decide +kernel

private def box8434_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram11_run0 0 0 1 7 (86883429974405) true).map Grid.toRows)
private def box8434_0_gram11_right : Option (Grid 12) := box8434_0_gram11_rightRows.map Grid.ofRows
private theorem box8434_0_gram11_right_eq : splitChild? row8434Orientation.signs box8434_0_gram11_run0 0 0 1 7 (86883429974405) true = box8434_0_gram11_right := by decide +kernel

private def box8434_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram11_left.bind (run row8434Orientation.signs 21 0x5190951050b99086b0a591a451a49874a174a07490745074b04350626591437180716071407187416170))).map Grid.toRows)
private def box8434_0_gram12_run0 : Option (Grid 12) := box8434_0_gram12_run0Rows.map Grid.ofRows
private theorem box8434_0_gram12_run0_eq : (box8434_0_gram11_left.bind (run row8434Orientation.signs 21 0x5190951050b99086b0a591a451a49874a174a07490745074b04350626591437180716071407187416170)) = box8434_0_gram12_run0 := by decide +kernel

private theorem box8434_0_gram12_run : box8434_0_gram11_left.bind (run row8434Orientation.signs 21 0x5190951050b99086b0a591a451a49874a174a07490745074b04350626591437180716071407187416170) = box8434_0_gram12_run0 :=
  box8434_0_gram12_run0_eq

def box8434_0_gram12 : Tree 12 := .close 21 0x5190951050b99086b0a591a451a49874a174a07490745074b04350626591437180716071407187416170
private theorem box8434_0_gram12_checked : box8434_0_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_0_gram12_run (by decide +kernel)

private def box8434_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram11_right.bind (run row8434Orientation.signs 30 0x9261925151a02190613050b963a861a860a8a397a09783a680969286908691a4a89498749374a174b074907480745062837180716071407187417031))).map Grid.toRows)
private def box8434_0_gram13_run0 : Option (Grid 12) := box8434_0_gram13_run0Rows.map Grid.ofRows
private theorem box8434_0_gram13_run0_eq : (box8434_0_gram11_right.bind (run row8434Orientation.signs 30 0x9261925151a02190613050b963a861a860a8a397a09783a680969286908691a4a89498749374a174b074907480745062837180716071407187417031)) = box8434_0_gram13_run0 := by decide +kernel

private theorem box8434_0_gram13_run : box8434_0_gram11_right.bind (run row8434Orientation.signs 30 0x9261925151a02190613050b963a861a860a8a397a09783a680969286908691a4a89498749374a174b074907480745062837180716071407187417031) = box8434_0_gram13_run0 :=
  box8434_0_gram13_run0_eq

def box8434_0_gram13 : Tree 12 := .close 30 0x9261925151a02190613050b963a861a860a8a397a09783a680969286908691a4a89498749374a174b074907480745062837180716071407187417031
private theorem box8434_0_gram13_checked : box8434_0_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_0_gram13_run (by decide +kernel)

def box8434_0_gram11 : Tree 12 := .split 5 0x607176947691649161a8 1 7 (86883429974405) box8434_0_gram12 box8434_0_gram13
private theorem box8434_0_gram11_checked : box8434_0_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_0_gram11_run box8434_0_gram11_left_eq box8434_0_gram11_right_eq box8434_0_gram12_checked box8434_0_gram13_checked

def box8434_0_gram9 : Tree 12 := .split 41 0x91a451a4b374a174a07490747143437160714071703176a864a861a8b487a8949874b0737143437187416397a09760978374714398a1769143719071874190417031403161a893a491a4a174817471434371 1 8 (94186648995436) box8434_0_gram10 box8434_0_gram11
private theorem box8434_0_gram9_checked : box8434_0_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_0_gram9_run box8434_0_gram9_left_eq box8434_0_gram9_right_eq box8434_0_gram10_checked box8434_0_gram11_checked

def box8434_0_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (65998897179087) box8434_0_gram2 box8434_0_gram9
private theorem box8434_0_gram1_checked : box8434_0_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_0_gram1_run box8434_0_gram1_left_eq box8434_0_gram1_right_eq box8434_0_gram2_checked box8434_0_gram9_checked

private theorem box8434_0_gram14_run : box8434_0_gram0_right.bind (run row8434Orientation.signs 0 0x0) = box8434_0_gram0_right :=
  run_from_zero row8434Orientation.signs 0 box8434_0_gram0_right

private def box8434_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram0_right 0 0 1 7 (65998897179087) false).map Grid.toRows)
private def box8434_0_gram14_left : Option (Grid 12) := box8434_0_gram14_leftRows.map Grid.ofRows
private theorem box8434_0_gram14_left_eq : splitChild? row8434Orientation.signs box8434_0_gram0_right 0 0 1 7 (65998897179087) false = box8434_0_gram14_left := by decide +kernel

private def box8434_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram0_right 0 0 1 7 (65998897179087) true).map Grid.toRows)
private def box8434_0_gram14_right : Option (Grid 12) := box8434_0_gram14_rightRows.map Grid.ofRows
private theorem box8434_0_gram14_right_eq : splitChild? row8434Orientation.signs box8434_0_gram0_right 0 0 1 7 (65998897179087) true = box8434_0_gram14_right := by decide +kernel

private def box8434_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram14_left.bind (run row8434Orientation.signs 13 0xa074704376914071a04161a961a891a451a4a174a19743717031))).map Grid.toRows)
private def box8434_0_gram15_run0 : Option (Grid 12) := box8434_0_gram15_run0Rows.map Grid.ofRows
private theorem box8434_0_gram15_run0_eq : (box8434_0_gram14_left.bind (run row8434Orientation.signs 13 0xa074704376914071a04161a961a891a451a4a174a19743717031)) = box8434_0_gram15_run0 := by decide +kernel

private theorem box8434_0_gram15_run : box8434_0_gram14_left.bind (run row8434Orientation.signs 13 0xa074704376914071a04161a961a891a451a4a174a19743717031) = box8434_0_gram15_run0 :=
  box8434_0_gram15_run0_eq

private def box8434_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram15_run0 0 0 1 8 (162673533717889) false).map Grid.toRows)
private def box8434_0_gram15_left : Option (Grid 12) := box8434_0_gram15_leftRows.map Grid.ofRows
private theorem box8434_0_gram15_left_eq : splitChild? row8434Orientation.signs box8434_0_gram15_run0 0 0 1 8 (162673533717889) false = box8434_0_gram15_left := by decide +kernel

private def box8434_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram15_run0 0 0 1 8 (162673533717889) true).map Grid.toRows)
private def box8434_0_gram15_right : Option (Grid 12) := box8434_0_gram15_rightRows.map Grid.ofRows
private theorem box8434_0_gram15_right_eq : splitChild? row8434Orientation.signs box8434_0_gram15_run0 0 0 1 8 (162673533717889) true = box8434_0_gram15_right := by decide +kernel

private def box8434_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram15_left.bind (run row8434Orientation.signs 1 0x6074))).map Grid.toRows)
private def box8434_0_gram16_run0 : Option (Grid 12) := box8434_0_gram16_run0Rows.map Grid.ofRows
private theorem box8434_0_gram16_run0_eq : (box8434_0_gram15_left.bind (run row8434Orientation.signs 1 0x6074)) = box8434_0_gram16_run0 := by decide +kernel

private theorem box8434_0_gram16_run : box8434_0_gram15_left.bind (run row8434Orientation.signs 1 0x6074) = box8434_0_gram16_run0 :=
  box8434_0_gram16_run0_eq

private def box8434_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram16_run0 0 0 1 7 (39804387626498) false).map Grid.toRows)
private def box8434_0_gram16_left : Option (Grid 12) := box8434_0_gram16_leftRows.map Grid.ofRows
private theorem box8434_0_gram16_left_eq : splitChild? row8434Orientation.signs box8434_0_gram16_run0 0 0 1 7 (39804387626498) false = box8434_0_gram16_left := by decide +kernel

private def box8434_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram16_run0 0 0 1 7 (39804387626498) true).map Grid.toRows)
private def box8434_0_gram16_right : Option (Grid 12) := box8434_0_gram16_rightRows.map Grid.ofRows
private theorem box8434_0_gram16_right_eq : splitChild? row8434Orientation.signs box8434_0_gram16_run0 0 0 1 7 (39804387626498) true = box8434_0_gram16_right := by decide +kernel

private def box8434_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram16_left.bind (run row8434Orientation.signs 32 0xa085a074705454a35062605250a160715341804154a0617075405340532051b965a865a754a7b18787b4b1746174a074506254a176917591659160714071a841617085b9649885b7b48791a451a49874a1746174704376917591437180718741))).map Grid.toRows)
private def box8434_0_gram17_run0 : Option (Grid 12) := box8434_0_gram17_run0Rows.map Grid.ofRows
private theorem box8434_0_gram17_run0_eq : (box8434_0_gram16_left.bind (run row8434Orientation.signs 32 0xa085a074705454a35062605250a160715341804154a0617075405340532051b965a865a754a7b18787b4b1746174a074506254a176917591659160714071a841617085b9649885b7b48791a451a49874a1746174704376917591437180718741)) = box8434_0_gram17_run0 := by decide +kernel

private def box8434_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram17_run0.bind (run row8434Orientation.signs 16 0xa085a074705454a35062605250a160715341804154a0617075405340532051b9))).map Grid.toRows)
private def box8434_0_gram17_run32 : Option (Grid 12) := box8434_0_gram17_run32Rows.map Grid.ofRows
private theorem box8434_0_gram17_run32_eq : (box8434_0_gram17_run0.bind (run row8434Orientation.signs 16 0xa085a074705454a35062605250a160715341804154a0617075405340532051b9)) = box8434_0_gram17_run32 := by decide +kernel

private theorem box8434_0_gram17_run : box8434_0_gram16_left.bind (run row8434Orientation.signs 48 0xa085a074705454a35062605250a160715341804154a0617075405340532051b965a865a754a7b18787b4b1746174a074506254a176917591659160714071a841617085b9649885b7b48791a451a49874a1746174704376917591437180718741) = box8434_0_gram17_run32 :=
  run_from_eq row8434Orientation.signs 32 16 0xa085a074705454a35062605250a160715341804154a0617075405340532051b965a865a754a7b18787b4b1746174a074506254a176917591659160714071a841617085b9649885b7b48791a451a49874a1746174704376917591437180718741 box8434_0_gram17_run0_eq (box8434_0_gram17_run32_eq)

def box8434_0_gram17 : Tree 12 := .close 48 0xa085a074705454a35062605250a160715341804154a0617075405340532051b965a865a754a7b18787b4b1746174a074506254a176917591659160714071a841617085b9649885b7b48791a451a49874a1746174704376917591437180718741
private theorem box8434_0_gram17_checked : box8434_0_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box8434_0_gram17_run (by decide +kernel)

private def box8434_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram16_right.bind (run row8434Orientation.signs 13 0x7450506265916071617061a891a4a17460747691407170316170))).map Grid.toRows)
private def box8434_0_gram18_run0 : Option (Grid 12) := box8434_0_gram18_run0Rows.map Grid.ofRows
private theorem box8434_0_gram18_run0_eq : (box8434_0_gram16_right.bind (run row8434Orientation.signs 13 0x7450506265916071617061a891a4a17460747691407170316170)) = box8434_0_gram18_run0 := by decide +kernel

private theorem box8434_0_gram18_run : box8434_0_gram16_right.bind (run row8434Orientation.signs 13 0x7450506265916071617061a891a4a17460747691407170316170) = box8434_0_gram18_run0 :=
  box8434_0_gram18_run0_eq

def box8434_0_gram18 : Tree 12 := .close 13 0x7450506265916071617061a891a4a17460747691407170316170
private theorem box8434_0_gram18_checked : box8434_0_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_0_gram18_run (by decide +kernel)

def box8434_0_gram16 : Tree 12 := .split 1 0x6074 1 7 (39804387626498) box8434_0_gram17 box8434_0_gram18
private theorem box8434_0_gram16_checked : box8434_0_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_0_gram16_run box8434_0_gram16_left_eq box8434_0_gram16_right_eq box8434_0_gram17_checked box8434_0_gram18_checked

private def box8434_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram15_right.bind (run row8434Orientation.signs 14 0x7540b0a5506265916071617451b96497b184b174769161a8b4878741))).map Grid.toRows)
private def box8434_0_gram19_run0 : Option (Grid 12) := box8434_0_gram19_run0Rows.map Grid.ofRows
private theorem box8434_0_gram19_run0_eq : (box8434_0_gram15_right.bind (run row8434Orientation.signs 14 0x7540b0a5506265916071617451b96497b184b174769161a8b4878741)) = box8434_0_gram19_run0 := by decide +kernel

private theorem box8434_0_gram19_run : box8434_0_gram15_right.bind (run row8434Orientation.signs 14 0x7540b0a5506265916071617451b96497b184b174769161a8b4878741) = box8434_0_gram19_run0 :=
  box8434_0_gram19_run0_eq

private def box8434_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram19_run0 0 0 1 7 (39804387626498) false).map Grid.toRows)
private def box8434_0_gram19_left : Option (Grid 12) := box8434_0_gram19_leftRows.map Grid.ofRows
private theorem box8434_0_gram19_left_eq : splitChild? row8434Orientation.signs box8434_0_gram19_run0 0 0 1 7 (39804387626498) false = box8434_0_gram19_left := by decide +kernel

private def box8434_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram19_run0 0 0 1 7 (39804387626498) true).map Grid.toRows)
private def box8434_0_gram19_right : Option (Grid 12) := box8434_0_gram19_rightRows.map Grid.ofRows
private theorem box8434_0_gram19_right_eq : splitChild? row8434Orientation.signs box8434_0_gram19_run0 0 0 1 7 (39804387626498) true = box8434_0_gram19_right := by decide +kernel

private def box8434_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram19_left.bind (run row8434Orientation.signs 3 0x71b8b184b471))).map Grid.toRows)
private def box8434_0_gram20_run0 : Option (Grid 12) := box8434_0_gram20_run0Rows.map Grid.ofRows
private theorem box8434_0_gram20_run0_eq : (box8434_0_gram19_left.bind (run row8434Orientation.signs 3 0x71b8b184b471)) = box8434_0_gram20_run0 := by decide +kernel

private theorem box8434_0_gram20_run : box8434_0_gram19_left.bind (run row8434Orientation.signs 3 0x71b8b184b471) = box8434_0_gram20_run0 :=
  box8434_0_gram20_run0_eq

def box8434_0_gram20 : Tree 12 := .close 3 0x71b8b184b471
private theorem box8434_0_gram20_checked : box8434_0_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box8434_0_gram20_run (by decide +kernel)

private def box8434_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram19_right.bind (run row8434Orientation.signs 11 0x40b7b487b09590745074b07350626071407187417031))).map Grid.toRows)
private def box8434_0_gram21_run0 : Option (Grid 12) := box8434_0_gram21_run0Rows.map Grid.ofRows
private theorem box8434_0_gram21_run0_eq : (box8434_0_gram19_right.bind (run row8434Orientation.signs 11 0x40b7b487b09590745074b07350626071407187417031)) = box8434_0_gram21_run0 := by decide +kernel

private theorem box8434_0_gram21_run : box8434_0_gram19_right.bind (run row8434Orientation.signs 11 0x40b7b487b09590745074b07350626071407187417031) = box8434_0_gram21_run0 :=
  box8434_0_gram21_run0_eq

def box8434_0_gram21 : Tree 12 := .close 11 0x40b7b487b09590745074b07350626071407187417031
private theorem box8434_0_gram21_checked : box8434_0_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box8434_0_gram21_run (by decide +kernel)

def box8434_0_gram19 : Tree 12 := .split 14 0x7540b0a5506265916071617451b96497b184b174769161a8b4878741 1 7 (39804387626498) box8434_0_gram20 box8434_0_gram21
private theorem box8434_0_gram19_checked : box8434_0_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_0_gram19_run box8434_0_gram19_left_eq box8434_0_gram19_right_eq box8434_0_gram20_checked box8434_0_gram21_checked

def box8434_0_gram15 : Tree 12 := .split 13 0xa074704376914071a04161a961a891a451a4a174a19743717031 1 8 (162673533717889) box8434_0_gram16 box8434_0_gram19
private theorem box8434_0_gram15_checked : box8434_0_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_0_gram15_run box8434_0_gram15_left_eq box8434_0_gram15_right_eq box8434_0_gram16_checked box8434_0_gram19_checked

private def box8434_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram14_right.bind (run row8434Orientation.signs 13 0x71434371a1747143437190414031a1979174a073714343717031))).map Grid.toRows)
private def box8434_0_gram22_run0 : Option (Grid 12) := box8434_0_gram22_run0Rows.map Grid.ofRows
private theorem box8434_0_gram22_run0_eq : (box8434_0_gram14_right.bind (run row8434Orientation.signs 13 0x71434371a1747143437190414031a1979174a073714343717031)) = box8434_0_gram22_run0 := by decide +kernel

private theorem box8434_0_gram22_run : box8434_0_gram14_right.bind (run row8434Orientation.signs 13 0x71434371a1747143437190414031a1979174a073714343717031) = box8434_0_gram22_run0 :=
  box8434_0_gram22_run0_eq

private def box8434_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram22_run0 0 0 1 8 (162673533717889) false).map Grid.toRows)
private def box8434_0_gram22_left : Option (Grid 12) := box8434_0_gram22_leftRows.map Grid.ofRows
private theorem box8434_0_gram22_left_eq : splitChild? row8434Orientation.signs box8434_0_gram22_run0 0 0 1 8 (162673533717889) false = box8434_0_gram22_left := by decide +kernel

private def box8434_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram22_run0 0 0 1 8 (162673533717889) true).map Grid.toRows)
private def box8434_0_gram22_right : Option (Grid 12) := box8434_0_gram22_rightRows.map Grid.ofRows
private theorem box8434_0_gram22_right_eq : splitChild? row8434Orientation.signs box8434_0_gram22_run0 0 0 1 8 (162673533717889) true = box8434_0_gram22_right := by decide +kernel

private def box8434_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram22_left.bind (run row8434Orientation.signs 2 0x61a86184))).map Grid.toRows)
private def box8434_0_gram23_run0 : Option (Grid 12) := box8434_0_gram23_run0Rows.map Grid.ofRows
private theorem box8434_0_gram23_run0_eq : (box8434_0_gram22_left.bind (run row8434Orientation.signs 2 0x61a86184)) = box8434_0_gram23_run0 := by decide +kernel

private theorem box8434_0_gram23_run : box8434_0_gram22_left.bind (run row8434Orientation.signs 2 0x61a86184) = box8434_0_gram23_run0 :=
  box8434_0_gram23_run0_eq

private def box8434_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram23_run0 0 0 1 7 (86883429974405) false).map Grid.toRows)
private def box8434_0_gram23_left : Option (Grid 12) := box8434_0_gram23_leftRows.map Grid.ofRows
private theorem box8434_0_gram23_left_eq : splitChild? row8434Orientation.signs box8434_0_gram23_run0 0 0 1 7 (86883429974405) false = box8434_0_gram23_left := by decide +kernel

private def box8434_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram23_run0 0 0 1 7 (86883429974405) true).map Grid.toRows)
private def box8434_0_gram23_right : Option (Grid 12) := box8434_0_gram23_rightRows.map Grid.ofRows
private theorem box8434_0_gram23_right_eq : splitChild? row8434Orientation.signs box8434_0_gram23_run0 0 0 1 7 (86883429974405) true = box8434_0_gram23_right := by decide +kernel

private def box8434_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram23_left.bind (run row8434Orientation.signs 15 0x605265915091607151a061a891a451a4a174a07490745074769140717031))).map Grid.toRows)
private def box8434_0_gram24_run0 : Option (Grid 12) := box8434_0_gram24_run0Rows.map Grid.ofRows
private theorem box8434_0_gram24_run0_eq : (box8434_0_gram23_left.bind (run row8434Orientation.signs 15 0x605265915091607151a061a891a451a4a174a07490745074769140717031)) = box8434_0_gram24_run0 := by decide +kernel

private theorem box8434_0_gram24_run : box8434_0_gram23_left.bind (run row8434Orientation.signs 15 0x605265915091607151a061a891a451a4a174a07490745074769140717031) = box8434_0_gram24_run0 :=
  box8434_0_gram24_run0_eq

def box8434_0_gram24 : Tree 12 := .close 15 0x605265915091607151a061a891a451a4a174a07490745074769140717031
private theorem box8434_0_gram24_checked : box8434_0_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box8434_0_gram24_run (by decide +kernel)

private def box8434_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram23_right.bind (run row8434Orientation.signs 17 0x60526591609150919071607151a061a8a09791a451a4a17471437691437190717031))).map Grid.toRows)
private def box8434_0_gram25_run0 : Option (Grid 12) := box8434_0_gram25_run0Rows.map Grid.ofRows
private theorem box8434_0_gram25_run0_eq : (box8434_0_gram23_right.bind (run row8434Orientation.signs 17 0x60526591609150919071607151a061a8a09791a451a4a17471437691437190717031)) = box8434_0_gram25_run0 := by decide +kernel

private theorem box8434_0_gram25_run : box8434_0_gram23_right.bind (run row8434Orientation.signs 17 0x60526591609150919071607151a061a8a09791a451a4a17471437691437190717031) = box8434_0_gram25_run0 :=
  box8434_0_gram25_run0_eq

def box8434_0_gram25 : Tree 12 := .close 17 0x60526591609150919071607151a061a8a09791a451a4a17471437691437190717031
private theorem box8434_0_gram25_checked : box8434_0_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box8434_0_gram25_run (by decide +kernel)

def box8434_0_gram23 : Tree 12 := .split 2 0x61a86184 1 7 (86883429974405) box8434_0_gram24 box8434_0_gram25
private theorem box8434_0_gram23_checked : box8434_0_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box8434_0_gram23_run box8434_0_gram23_left_eq box8434_0_gram23_right_eq box8434_0_gram24_checked box8434_0_gram25_checked

private def box8434_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram22_right.bind (run row8434Orientation.signs 3 0x769161a86184))).map Grid.toRows)
private def box8434_0_gram26_run0 : Option (Grid 12) := box8434_0_gram26_run0Rows.map Grid.ofRows
private theorem box8434_0_gram26_run0_eq : (box8434_0_gram22_right.bind (run row8434Orientation.signs 3 0x769161a86184)) = box8434_0_gram26_run0 := by decide +kernel

private theorem box8434_0_gram26_run : box8434_0_gram22_right.bind (run row8434Orientation.signs 3 0x769161a86184) = box8434_0_gram26_run0 :=
  box8434_0_gram26_run0_eq

private def box8434_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram26_run0 0 0 1 7 (86883429974405) false).map Grid.toRows)
private def box8434_0_gram26_left : Option (Grid 12) := box8434_0_gram26_leftRows.map Grid.ofRows
private theorem box8434_0_gram26_left_eq : splitChild? row8434Orientation.signs box8434_0_gram26_run0 0 0 1 7 (86883429974405) false = box8434_0_gram26_left := by decide +kernel

private def box8434_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_0_gram26_run0 0 0 1 7 (86883429974405) true).map Grid.toRows)
private def box8434_0_gram26_right : Option (Grid 12) := box8434_0_gram26_rightRows.map Grid.ofRows
private theorem box8434_0_gram26_right_eq : splitChild? row8434Orientation.signs box8434_0_gram26_run0 0 0 1 7 (86883429974405) true = box8434_0_gram26_right := by decide +kernel

private def box8434_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram26_left.bind (run row8434Orientation.signs 16 0x60526591509151a091a451a4a1746174a0749074607450747691647140717031))).map Grid.toRows)
private def box8434_0_gram27_run0 : Option (Grid 12) := box8434_0_gram27_run0Rows.map Grid.ofRows
private theorem box8434_0_gram27_run0_eq : (box8434_0_gram26_left.bind (run row8434Orientation.signs 16 0x60526591509151a091a451a4a1746174a0749074607450747691647140717031)) = box8434_0_gram27_run0 := by decide +kernel

private theorem box8434_0_gram27_run : box8434_0_gram26_left.bind (run row8434Orientation.signs 16 0x60526591509151a091a451a4a1746174a0749074607450747691647140717031) = box8434_0_gram27_run0 :=
  box8434_0_gram27_run0_eq

def box8434_0_gram27 : Tree 12 := .close 16 0x60526591509151a091a451a4a1746174a0749074607450747691647140717031
private theorem box8434_0_gram27_checked : box8434_0_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box8434_0_gram27_run (by decide +kernel)

private def box8434_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_0_gram26_right.bind (run row8434Orientation.signs 20 0x60526591609150919071703151a061a8a09791a451a4a17490746074507471434371907140717031))).map Grid.toRows)
private def box8434_0_gram28_run0 : Option (Grid 12) := box8434_0_gram28_run0Rows.map Grid.ofRows
private theorem box8434_0_gram28_run0_eq : (box8434_0_gram26_right.bind (run row8434Orientation.signs 20 0x60526591609150919071703151a061a8a09791a451a4a17490746074507471434371907140717031)) = box8434_0_gram28_run0 := by decide +kernel

private theorem box8434_0_gram28_run : box8434_0_gram26_right.bind (run row8434Orientation.signs 20 0x60526591609150919071703151a061a8a09791a451a4a17490746074507471434371907140717031) = box8434_0_gram28_run0 :=
  box8434_0_gram28_run0_eq

def box8434_0_gram28 : Tree 12 := .close 20 0x60526591609150919071703151a061a8a09791a451a4a17490746074507471434371907140717031
private theorem box8434_0_gram28_checked : box8434_0_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box8434_0_gram28_run (by decide +kernel)

def box8434_0_gram26 : Tree 12 := .split 3 0x769161a86184 1 7 (86883429974405) box8434_0_gram27 box8434_0_gram28
private theorem box8434_0_gram26_checked : box8434_0_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box8434_0_gram26_run box8434_0_gram26_left_eq box8434_0_gram26_right_eq box8434_0_gram27_checked box8434_0_gram28_checked

def box8434_0_gram22 : Tree 12 := .split 13 0x71434371a1747143437190414031a1979174a073714343717031 1 8 (162673533717889) box8434_0_gram23 box8434_0_gram26
private theorem box8434_0_gram22_checked : box8434_0_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_0_gram22_run box8434_0_gram22_left_eq box8434_0_gram22_right_eq box8434_0_gram23_checked box8434_0_gram26_checked

def box8434_0_gram14 : Tree 12 := .split 0 0x0 1 7 (65998897179087) box8434_0_gram15 box8434_0_gram22
private theorem box8434_0_gram14_checked : box8434_0_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_0_gram14_run box8434_0_gram14_left_eq box8434_0_gram14_right_eq box8434_0_gram15_checked box8434_0_gram22_checked

def box8434_0_gram0 : Tree 12 := .split 14 0x7143213032102130321054b976a864a887a6ba959874817440312130 1 8 (121189748390332) box8434_0_gram1 box8434_0_gram14
private theorem box8434_0_gram0_checked : box8434_0_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_0_start = true :=
  Tree.checkToFrom_split_eq box8434_0_gram0_run box8434_0_gram0_left_eq box8434_0_gram0_right_eq box8434_0_gram1_checked box8434_0_gram14_checked

def box8434_0 : CoherenceTree 12 := .box box8434_0_gram0

theorem box8434_0_checked : box8434_0.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box8434_0_gram0)
    box8434_0_start_eq box8434_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
