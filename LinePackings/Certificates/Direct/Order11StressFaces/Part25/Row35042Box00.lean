module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35042 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35042_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35042Pattern row35042Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
private def box35042_0_start : Option (Grid 11) := box35042_0_startRows.map Grid.ofRows
private theorem box35042_0_start_eq : (some (angleStart row35042Pattern row35042Cuts (194217733930352, 194647598996347))) = box35042_0_start := by decide +kernel

private def box35042_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_start.bind (run row35042Orientation.signs 8 0x63203210a27676a2a38121303210a276a185a1835481803150319140))).map Grid.toRows)
private def box35042_0_gram0_run0 : Option (Grid 11) := box35042_0_gram0_run0Rows.map Grid.ofRows
private theorem box35042_0_gram0_run0_eq : (box35042_0_start.bind (run row35042Orientation.signs 8 0x63203210a27676a2a38121303210a276a185a1835481803150319140)) = box35042_0_gram0_run0 := by decide +kernel

private def box35042_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram0_run0.bind (run row35042Orientation.signs 6 0x63203210a27676a2a3812130))).map Grid.toRows)
private def box35042_0_gram0_run8 : Option (Grid 11) := box35042_0_gram0_run8Rows.map Grid.ofRows
private theorem box35042_0_gram0_run8_eq : (box35042_0_gram0_run0.bind (run row35042Orientation.signs 6 0x63203210a27676a2a3812130)) = box35042_0_gram0_run8 := by decide +kernel

private theorem box35042_0_gram0_run : box35042_0_start.bind (run row35042Orientation.signs 14 0x63203210a27676a2a38121303210a276a185a1835481803150319140) = box35042_0_gram0_run8 :=
  run_from_eq row35042Orientation.signs 8 6 0x63203210a27676a2a38121303210a276a185a1835481803150319140 box35042_0_gram0_run0_eq (box35042_0_gram0_run8_eq)

private def box35042_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram0_run8 0 0 3 7 (94090350652408) false).map Grid.toRows)
private def box35042_0_gram0_left : Option (Grid 11) := box35042_0_gram0_leftRows.map Grid.ofRows
private theorem box35042_0_gram0_left_eq : splitChild? row35042Orientation.signs box35042_0_gram0_run8 0 0 3 7 (94090350652408) false = box35042_0_gram0_left := by decide +kernel

private def box35042_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram0_run8 0 0 3 7 (94090350652408) true).map Grid.toRows)
private def box35042_0_gram0_right : Option (Grid 11) := box35042_0_gram0_rightRows.map Grid.ofRows
private theorem box35042_0_gram0_right_eq : splitChild? row35042Orientation.signs box35042_0_gram0_run8 0 0 3 7 (94090350652408) true = box35042_0_gram0_right := by decide +kernel

private def box35042_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram0_left.bind (run row35042Orientation.signs 1 0xa387))).map Grid.toRows)
private def box35042_0_gram1_run0 : Option (Grid 11) := box35042_0_gram1_run0Rows.map Grid.ofRows
private theorem box35042_0_gram1_run0_eq : (box35042_0_gram0_left.bind (run row35042Orientation.signs 1 0xa387)) = box35042_0_gram1_run0 := by decide +kernel

private theorem box35042_0_gram1_run : box35042_0_gram0_left.bind (run row35042Orientation.signs 1 0xa387) = box35042_0_gram1_run0 :=
  box35042_0_gram1_run0_eq

private def box35042_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram1_run0 0 0 1 7 (-74395268120202) false).map Grid.toRows)
private def box35042_0_gram1_left : Option (Grid 11) := box35042_0_gram1_leftRows.map Grid.ofRows
private theorem box35042_0_gram1_left_eq : splitChild? row35042Orientation.signs box35042_0_gram1_run0 0 0 1 7 (-74395268120202) false = box35042_0_gram1_left := by decide +kernel

private def box35042_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram1_run0 0 0 1 7 (-74395268120202) true).map Grid.toRows)
private def box35042_0_gram1_right : Option (Grid 11) := box35042_0_gram1_rightRows.map Grid.ofRows
private theorem box35042_0_gram1_right_eq : splitChild? row35042Orientation.signs box35042_0_gram1_run0 0 0 1 7 (-74395268120202) true = box35042_0_gram1_right := by decide +kernel

private def box35042_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram1_left.bind (run row35042Orientation.signs 3 0x718484717184))).map Grid.toRows)
private def box35042_0_gram2_run0 : Option (Grid 11) := box35042_0_gram2_run0Rows.map Grid.ofRows
private theorem box35042_0_gram2_run0_eq : (box35042_0_gram1_left.bind (run row35042Orientation.signs 3 0x718484717184)) = box35042_0_gram2_run0 := by decide +kernel

private theorem box35042_0_gram2_run : box35042_0_gram1_left.bind (run row35042Orientation.signs 3 0x718484717184) = box35042_0_gram2_run0 :=
  box35042_0_gram2_run0_eq

private def box35042_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram2_run0 0 0 3 7 (43811726480438) false).map Grid.toRows)
private def box35042_0_gram2_left : Option (Grid 11) := box35042_0_gram2_leftRows.map Grid.ofRows
private theorem box35042_0_gram2_left_eq : splitChild? row35042Orientation.signs box35042_0_gram2_run0 0 0 3 7 (43811726480438) false = box35042_0_gram2_left := by decide +kernel

private def box35042_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram2_run0 0 0 3 7 (43811726480438) true).map Grid.toRows)
private def box35042_0_gram2_right : Option (Grid 11) := box35042_0_gram2_rightRows.map Grid.ofRows
private theorem box35042_0_gram2_right_eq : splitChild? row35042Orientation.signs box35042_0_gram2_run0 0 0 3 7 (43811726480438) true = box35042_0_gram2_right := by decide +kernel

private def box35042_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram2_left.bind (run row35042Orientation.signs 8 0xa165a174a573a741a49061a771a4a174a0838073a072a490a276709497a3a493a083a073765343a9a387437575838073))).map Grid.toRows)
private def box35042_0_gram3_run0 : Option (Grid 11) := box35042_0_gram3_run0Rows.map Grid.ofRows
private theorem box35042_0_gram3_run0_eq : (box35042_0_gram2_left.bind (run row35042Orientation.signs 8 0xa165a174a573a741a49061a771a4a174a0838073a072a490a276709497a3a493a083a073765343a9a387437575838073)) = box35042_0_gram3_run0 := by decide +kernel

private def box35042_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram3_run0.bind (run row35042Orientation.signs 8 0xa165a174a573a741a49061a771a4a174a0838073a072a490a276709497a3a493))).map Grid.toRows)
private def box35042_0_gram3_run8 : Option (Grid 11) := box35042_0_gram3_run8Rows.map Grid.ofRows
private theorem box35042_0_gram3_run8_eq : (box35042_0_gram3_run0.bind (run row35042Orientation.signs 8 0xa165a174a573a741a49061a771a4a174a0838073a072a490a276709497a3a493)) = box35042_0_gram3_run8 := by decide +kernel

private def box35042_0_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram3_run8.bind (run row35042Orientation.signs 8 0xa165a174a573a741a49061a771a4a174))).map Grid.toRows)
private def box35042_0_gram3_run16 : Option (Grid 11) := box35042_0_gram3_run16Rows.map Grid.ofRows
private theorem box35042_0_gram3_run16_eq : (box35042_0_gram3_run8.bind (run row35042Orientation.signs 8 0xa165a174a573a741a49061a771a4a174)) = box35042_0_gram3_run16 := by decide +kernel

private theorem box35042_0_gram3_run : box35042_0_gram2_left.bind (run row35042Orientation.signs 24 0xa165a174a573a741a49061a771a4a174a0838073a072a490a276709497a3a493a083a073765343a9a387437575838073) = box35042_0_gram3_run16 :=
  run_from_eq row35042Orientation.signs 8 16 0xa165a174a573a741a49061a771a4a174a0838073a072a490a276709497a3a493a083a073765343a9a387437575838073 box35042_0_gram3_run0_eq (run_from_eq row35042Orientation.signs 8 8 0xa165a174a573a741a49061a771a4a174a0838073a072a490a276709497a3a493 box35042_0_gram3_run8_eq (box35042_0_gram3_run16_eq))

def box35042_0_gram3 : Tree 11 := .close 24 0xa165a174a573a741a49061a771a4a174a0838073a072a490a276709497a3a493a083a073765343a9a387437575838073
private theorem box35042_0_gram3_checked : box35042_0_gram3.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box35042_0_gram3_run (by decide +kernel)

private def box35042_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram2_right.bind (run row35042Orientation.signs 1 0xa573))).map Grid.toRows)
private def box35042_0_gram4_run0 : Option (Grid 11) := box35042_0_gram4_run0Rows.map Grid.ofRows
private theorem box35042_0_gram4_run0_eq : (box35042_0_gram2_right.bind (run row35042Orientation.signs 1 0xa573)) = box35042_0_gram4_run0 := by decide +kernel

private theorem box35042_0_gram4_run : box35042_0_gram2_right.bind (run row35042Orientation.signs 1 0xa573) = box35042_0_gram4_run0 :=
  box35042_0_gram4_run0_eq

private def box35042_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram4_run0 0 0 1 7 (-113906665513849) false).map Grid.toRows)
private def box35042_0_gram4_left : Option (Grid 11) := box35042_0_gram4_leftRows.map Grid.ofRows
private theorem box35042_0_gram4_left_eq : splitChild? row35042Orientation.signs box35042_0_gram4_run0 0 0 1 7 (-113906665513849) false = box35042_0_gram4_left := by decide +kernel

private def box35042_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram4_run0 0 0 1 7 (-113906665513849) true).map Grid.toRows)
private def box35042_0_gram4_right : Option (Grid 11) := box35042_0_gram4_rightRows.map Grid.ofRows
private theorem box35042_0_gram4_right_eq : splitChild? row35042Orientation.signs box35042_0_gram4_run0 0 0 1 7 (-113906665513849) true = box35042_0_gram4_right := by decide +kernel

private def box35042_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram4_left.bind (run row35042Orientation.signs 8 0x7690976076306320321076a963a973a896a7a39760979670974096a721737653758197417031))).map Grid.toRows)
private def box35042_0_gram5_run0 : Option (Grid 11) := box35042_0_gram5_run0Rows.map Grid.ofRows
private theorem box35042_0_gram5_run0_eq : (box35042_0_gram4_left.bind (run row35042Orientation.signs 8 0x7690976076306320321076a963a973a896a7a39760979670974096a721737653758197417031)) = box35042_0_gram5_run0 := by decide +kernel

private def box35042_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram5_run0.bind (run row35042Orientation.signs 8 0x7690976076306320321076a963a973a896a7a3976097))).map Grid.toRows)
private def box35042_0_gram5_run8 : Option (Grid 11) := box35042_0_gram5_run8Rows.map Grid.ofRows
private theorem box35042_0_gram5_run8_eq : (box35042_0_gram5_run0.bind (run row35042Orientation.signs 8 0x7690976076306320321076a963a973a896a7a3976097)) = box35042_0_gram5_run8 := by decide +kernel

private def box35042_0_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram5_run8.bind (run row35042Orientation.signs 3 0x769097607630))).map Grid.toRows)
private def box35042_0_gram5_run16 : Option (Grid 11) := box35042_0_gram5_run16Rows.map Grid.ofRows
private theorem box35042_0_gram5_run16_eq : (box35042_0_gram5_run8.bind (run row35042Orientation.signs 3 0x769097607630)) = box35042_0_gram5_run16 := by decide +kernel

private theorem box35042_0_gram5_run : box35042_0_gram4_left.bind (run row35042Orientation.signs 19 0x7690976076306320321076a963a973a896a7a39760979670974096a721737653758197417031) = box35042_0_gram5_run16 :=
  run_from_eq row35042Orientation.signs 8 11 0x7690976076306320321076a963a973a896a7a39760979670974096a721737653758197417031 box35042_0_gram5_run0_eq (run_from_eq row35042Orientation.signs 8 3 0x7690976076306320321076a963a973a896a7a3976097 box35042_0_gram5_run8_eq (box35042_0_gram5_run16_eq))

def box35042_0_gram5 : Tree 11 := .close 19 0x7690976076306320321076a963a973a896a7a39760979670974096a721737653758197417031
private theorem box35042_0_gram5_checked : box35042_0_gram5.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box35042_0_gram5_run (by decide +kernel)

private def box35042_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram4_right.bind (run row35042Orientation.signs 8 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397a1979841974191a8a1939174975395a8a593954095a895419840758184715471))).map Grid.toRows)
private def box35042_0_gram6_run0 : Option (Grid 11) := box35042_0_gram6_run0Rows.map Grid.ofRows
private theorem box35042_0_gram6_run0_eq : (box35042_0_gram4_right.bind (run row35042Orientation.signs 8 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397a1979841974191a8a1939174975395a8a593954095a895419840758184715471)) = box35042_0_gram6_run0 := by decide +kernel

private def box35042_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram6_run0.bind (run row35042Orientation.signs 8 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397a1979841974191a8a1939174975395a8))).map Grid.toRows)
private def box35042_0_gram6_run8 : Option (Grid 11) := box35042_0_gram6_run8Rows.map Grid.ofRows
private theorem box35042_0_gram6_run8_eq : (box35042_0_gram6_run0.bind (run row35042Orientation.signs 8 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397a1979841974191a8a1939174975395a8)) = box35042_0_gram6_run8 := by decide +kernel

private def box35042_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram6_run8.bind (run row35042Orientation.signs 8 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397))).map Grid.toRows)
private def box35042_0_gram6_run16 : Option (Grid 11) := box35042_0_gram6_run16Rows.map Grid.ofRows
private theorem box35042_0_gram6_run16_eq : (box35042_0_gram6_run8.bind (run row35042Orientation.signs 8 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397)) = box35042_0_gram6_run16 := by decide +kernel

private def box35042_0_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram6_run16.bind (run row35042Orientation.signs 8 0x312032a721a7a397a197a2769174a273))).map Grid.toRows)
private def box35042_0_gram6_run24 : Option (Grid 11) := box35042_0_gram6_run24Rows.map Grid.ofRows
private theorem box35042_0_gram6_run24_eq : (box35042_0_gram6_run16.bind (run row35042Orientation.signs 8 0x312032a721a7a397a197a2769174a273)) = box35042_0_gram6_run24 := by decide +kernel

private theorem box35042_0_gram6_run : box35042_0_gram4_right.bind (run row35042Orientation.signs 32 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397a1979841974191a8a1939174975395a8a593954095a895419840758184715471) = box35042_0_gram6_run24 :=
  run_from_eq row35042Orientation.signs 8 24 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397a1979841974191a8a1939174975395a8a593954095a895419840758184715471 box35042_0_gram6_run0_eq (run_from_eq row35042Orientation.signs 8 16 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397a1979841974191a8a1939174975395a8 box35042_0_gram6_run8_eq (run_from_eq row35042Orientation.signs 8 8 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397 box35042_0_gram6_run16_eq (box35042_0_gram6_run24_eq)))

def box35042_0_gram6 : Tree 11 := .close 32 0x312032a721a7a397a197a2769174a27397537653a781974195a863a891a8a397a1979841974191a8a1939174975395a8a593954095a895419840758184715471
private theorem box35042_0_gram6_checked : box35042_0_gram6.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box35042_0_gram6_run (by decide +kernel)

def box35042_0_gram4 : Tree 11 := .split 1 0xa573 1 7 (-113906665513849) box35042_0_gram5 box35042_0_gram6
private theorem box35042_0_gram4_checked : box35042_0_gram4.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box35042_0_gram4_run box35042_0_gram4_left_eq box35042_0_gram4_right_eq box35042_0_gram5_checked box35042_0_gram6_checked

def box35042_0_gram2 : Tree 11 := .split 3 0x718484717184 3 7 (43811726480438) box35042_0_gram3 box35042_0_gram4
private theorem box35042_0_gram2_checked : box35042_0_gram2.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box35042_0_gram2_run box35042_0_gram2_left_eq box35042_0_gram2_right_eq box35042_0_gram3_checked box35042_0_gram4_checked

private def box35042_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram1_right.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4a174a0838073a072a49070a4a0838073a0727031a490a0838073a07273817031))).map Grid.toRows)
private def box35042_0_gram7_run0 : Option (Grid 11) := box35042_0_gram7_run0Rows.map Grid.ofRows
private theorem box35042_0_gram7_run0_eq : (box35042_0_gram1_right.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4a174a0838073a072a49070a4a0838073a0727031a490a0838073a07273817031)) = box35042_0_gram7_run0 := by decide +kernel

private def box35042_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram7_run0.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4a174a0838073a072a49070a4a0838073))).map Grid.toRows)
private def box35042_0_gram7_run8 : Option (Grid 11) := box35042_0_gram7_run8Rows.map Grid.ofRows
private theorem box35042_0_gram7_run8_eq : (box35042_0_gram7_run0.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4a174a0838073a072a49070a4a0838073)) = box35042_0_gram7_run8 := by decide +kernel

private def box35042_0_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram7_run8.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4))).map Grid.toRows)
private def box35042_0_gram7_run16 : Option (Grid 11) := box35042_0_gram7_run16Rows.map Grid.ofRows
private theorem box35042_0_gram7_run16_eq : (box35042_0_gram7_run8.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4)) = box35042_0_gram7_run16 := by decide +kernel

private def box35042_0_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram7_run16.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4))).map Grid.toRows)
private def box35042_0_gram7_run24 : Option (Grid 11) := box35042_0_gram7_run24Rows.map Grid.ofRows
private theorem box35042_0_gram7_run24_eq : (box35042_0_gram7_run16.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4)) = box35042_0_gram7_run24 := by decide +kernel

private def box35042_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram7_run24.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a7815481))).map Grid.toRows)
private def box35042_0_gram7_run32 : Option (Grid 11) := box35042_0_gram7_run32Rows.map Grid.ofRows
private theorem box35042_0_gram7_run32_eq : (box35042_0_gram7_run24.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a7815481)) = box35042_0_gram7_run32 := by decide +kernel

private def box35042_0_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram7_run32.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4))).map Grid.toRows)
private def box35042_0_gram7_run40 : Option (Grid 11) := box35042_0_gram7_run40Rows.map Grid.ofRows
private theorem box35042_0_gram7_run40_eq : (box35042_0_gram7_run32.bind (run row35042Orientation.signs 8 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4)) = box35042_0_gram7_run40 := by decide +kernel

private def box35042_0_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram7_run40.bind (run row35042Orientation.signs 6 0xa462a281827164514251a490))).map Grid.toRows)
private def box35042_0_gram7_run48 : Option (Grid 11) := box35042_0_gram7_run48Rows.map Grid.ofRows
private theorem box35042_0_gram7_run48_eq : (box35042_0_gram7_run40.bind (run row35042Orientation.signs 6 0xa462a281827164514251a490)) = box35042_0_gram7_run48 := by decide +kernel

private theorem box35042_0_gram7_run : box35042_0_gram1_right.bind (run row35042Orientation.signs 54 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4a174a0838073a072a49070a4a0838073a0727031a490a0838073a07273817031) = box35042_0_gram7_run48 :=
  run_from_eq row35042Orientation.signs 8 46 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4a174a0838073a072a49070a4a0838073a0727031a490a0838073a07273817031 box35042_0_gram7_run0_eq (run_from_eq row35042Orientation.signs 8 38 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4a174a0838073a072a49070a4a0838073 box35042_0_gram7_run8_eq (run_from_eq row35042Orientation.signs 8 30 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4 box35042_0_gram7_run16_eq (run_from_eq row35042Orientation.signs 8 22 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4 box35042_0_gram7_run24_eq (run_from_eq row35042Orientation.signs 8 14 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a7815481 box35042_0_gram7_run32_eq (run_from_eq row35042Orientation.signs 8 6 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4 box35042_0_gram7_run40_eq (box35042_0_gram7_run48_eq))))))

def box35042_0_gram7 : Tree 11 := .close 54 0xa462a281827164514251a4902130321042a761a721a752a6a27671a4a083a573a173807376a2a072a781548173818471a371a490a24042a771a470a4a174a0838073a072a371a49071a470a4a174a0838073a072a49070a4a0838073a0727031a490a0838073a07273817031
private theorem box35042_0_gram7_checked : box35042_0_gram7.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box35042_0_gram7_run (by decide +kernel)

def box35042_0_gram1 : Tree 11 := .split 1 0xa387 1 7 (-74395268120202) box35042_0_gram2 box35042_0_gram7
private theorem box35042_0_gram1_checked : box35042_0_gram1.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box35042_0_gram1_run box35042_0_gram1_left_eq box35042_0_gram1_right_eq box35042_0_gram2_checked box35042_0_gram7_checked

private def box35042_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram0_right.bind (run row35042Orientation.signs 1 0x7183))).map Grid.toRows)
private def box35042_0_gram8_run0 : Option (Grid 11) := box35042_0_gram8_run0Rows.map Grid.ofRows
private theorem box35042_0_gram8_run0_eq : (box35042_0_gram0_right.bind (run row35042Orientation.signs 1 0x7183)) = box35042_0_gram8_run0 := by decide +kernel

private theorem box35042_0_gram8_run : box35042_0_gram0_right.bind (run row35042Orientation.signs 1 0x7183) = box35042_0_gram8_run0 :=
  box35042_0_gram8_run0_eq

private def box35042_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram8_run0 0 0 1 7 (-68832676454715) false).map Grid.toRows)
private def box35042_0_gram8_left : Option (Grid 11) := box35042_0_gram8_leftRows.map Grid.ofRows
private theorem box35042_0_gram8_left_eq : splitChild? row35042Orientation.signs box35042_0_gram8_run0 0 0 1 7 (-68832676454715) false = box35042_0_gram8_left := by decide +kernel

private def box35042_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram8_run0 0 0 1 7 (-68832676454715) true).map Grid.toRows)
private def box35042_0_gram8_right : Option (Grid 11) := box35042_0_gram8_rightRows.map Grid.ofRows
private theorem box35042_0_gram8_right_eq : splitChild? row35042Orientation.signs box35042_0_gram8_run0 0 0 1 7 (-68832676454715) true = box35042_0_gram8_right := by decide +kernel

private def box35042_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram8_left.bind (run row35042Orientation.signs 8 0x32102130321021303210213073813271))).map Grid.toRows)
private def box35042_0_gram9_run0 : Option (Grid 11) := box35042_0_gram9_run0Rows.map Grid.ofRows
private theorem box35042_0_gram9_run0_eq : (box35042_0_gram8_left.bind (run row35042Orientation.signs 8 0x32102130321021303210213073813271)) = box35042_0_gram9_run0 := by decide +kernel

private theorem box35042_0_gram9_run : box35042_0_gram8_left.bind (run row35042Orientation.signs 8 0x32102130321021303210213073813271) = box35042_0_gram9_run0 :=
  box35042_0_gram9_run0_eq

private def box35042_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram9_run0 0 0 1 7 (-109976266625458) false).map Grid.toRows)
private def box35042_0_gram9_left : Option (Grid 11) := box35042_0_gram9_leftRows.map Grid.ofRows
private theorem box35042_0_gram9_left_eq : splitChild? row35042Orientation.signs box35042_0_gram9_run0 0 0 1 7 (-109976266625458) false = box35042_0_gram9_left := by decide +kernel

private def box35042_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram9_run0 0 0 1 7 (-109976266625458) true).map Grid.toRows)
private def box35042_0_gram9_right : Option (Grid 11) := box35042_0_gram9_rightRows.map Grid.ofRows
private theorem box35042_0_gram9_right_eq : splitChild? row35042Orientation.signs box35042_0_gram9_run0 0 0 1 7 (-109976266625458) true = box35042_0_gram9_right := by decide +kernel

private def box35042_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram9_left.bind (run row35042Orientation.signs 8 0x9670974096a776536372738163717651973175317031))).map Grid.toRows)
private def box35042_0_gram10_run0 : Option (Grid 11) := box35042_0_gram10_run0Rows.map Grid.ofRows
private theorem box35042_0_gram10_run0_eq : (box35042_0_gram9_left.bind (run row35042Orientation.signs 8 0x9670974096a776536372738163717651973175317031)) = box35042_0_gram10_run0 := by decide +kernel

private def box35042_0_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram10_run0.bind (run row35042Orientation.signs 3 0x9670974096a7))).map Grid.toRows)
private def box35042_0_gram10_run8 : Option (Grid 11) := box35042_0_gram10_run8Rows.map Grid.ofRows
private theorem box35042_0_gram10_run8_eq : (box35042_0_gram10_run0.bind (run row35042Orientation.signs 3 0x9670974096a7)) = box35042_0_gram10_run8 := by decide +kernel

private theorem box35042_0_gram10_run : box35042_0_gram9_left.bind (run row35042Orientation.signs 11 0x9670974096a776536372738163717651973175317031) = box35042_0_gram10_run8 :=
  run_from_eq row35042Orientation.signs 8 3 0x9670974096a776536372738163717651973175317031 box35042_0_gram10_run0_eq (box35042_0_gram10_run8_eq)

def box35042_0_gram10 : Tree 11 := .close 11 0x9670974096a776536372738163717651973175317031
private theorem box35042_0_gram10_checked : box35042_0_gram10.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box35042_0_gram10_run (by decide +kernel)

private def box35042_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram9_right.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a497217497834281327198402130321021748073703242813271213032102174827342813271213021748273428132712130321021748273428121303210827321303210703121307581738184713271))).map Grid.toRows)
private def box35042_0_gram11_run0 : Option (Grid 11) := box35042_0_gram11_run0Rows.map Grid.ofRows
private theorem box35042_0_gram11_run0_eq : (box35042_0_gram9_right.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a497217497834281327198402130321021748073703242813271213032102174827342813271213021748273428132712130321021748273428121303210827321303210703121307581738184713271)) = box35042_0_gram11_run0 := by decide +kernel

private def box35042_0_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram11_run0.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a4972174978342813271984021303210217480737032428132712130321021748273428132712130217482734281327121303210217482734281213032108273))).map Grid.toRows)
private def box35042_0_gram11_run8 : Option (Grid 11) := box35042_0_gram11_run8Rows.map Grid.ofRows
private theorem box35042_0_gram11_run8_eq : (box35042_0_gram11_run0.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a4972174978342813271984021303210217480737032428132712130321021748273428132712130217482734281327121303210217482734281213032108273)) = box35042_0_gram11_run8 := by decide +kernel

private def box35042_0_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram11_run8.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a49721749783428132719840213032102174807370324281327121303210217482734281327121302174827342813271))).map Grid.toRows)
private def box35042_0_gram11_run16 : Option (Grid 11) := box35042_0_gram11_run16Rows.map Grid.ofRows
private theorem box35042_0_gram11_run16_eq : (box35042_0_gram11_run8.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a49721749783428132719840213032102174807370324281327121303210217482734281327121302174827342813271)) = box35042_0_gram11_run16 := by decide +kernel

private def box35042_0_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram11_run16.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a497217497834281327198402130321021748073703242813271213032102174))).map Grid.toRows)
private def box35042_0_gram11_run24 : Option (Grid 11) := box35042_0_gram11_run24Rows.map Grid.ofRows
private theorem box35042_0_gram11_run24_eq : (box35042_0_gram11_run16.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a497217497834281327198402130321021748073703242813271213032102174)) = box35042_0_gram11_run24 := by decide +kernel

private def box35042_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram11_run24.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a4972174978342813271984021303210))).map Grid.toRows)
private def box35042_0_gram11_run32 : Option (Grid 11) := box35042_0_gram11_run32Rows.map Grid.ofRows
private theorem box35042_0_gram11_run32_eq : (box35042_0_gram11_run24.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a4972174978342813271984021303210)) = box35042_0_gram11_run32 := by decide +kernel

private def box35042_0_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram11_run32.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398))).map Grid.toRows)
private def box35042_0_gram11_run40 : Option (Grid 11) := box35042_0_gram11_run40Rows.map Grid.ofRows
private theorem box35042_0_gram11_run40_eq : (box35042_0_gram11_run32.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398)) = box35042_0_gram11_run40 := by decide +kernel

private def box35042_0_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram11_run40.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653))).map Grid.toRows)
private def box35042_0_gram11_run48 : Option (Grid 11) := box35042_0_gram11_run48Rows.map Grid.ofRows
private theorem box35042_0_gram11_run48_eq : (box35042_0_gram11_run40.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653)) = box35042_0_gram11_run48 := by decide +kernel

private def box35042_0_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram11_run48.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a174765363724281))).map Grid.toRows)
private def box35042_0_gram11_run56 : Option (Grid 11) := box35042_0_gram11_run56Rows.map Grid.ofRows
private theorem box35042_0_gram11_run56_eq : (box35042_0_gram11_run48.bind (run row35042Orientation.signs 8 0x74212130321042a721a721a6a27671a4a274a174765363724281)) = box35042_0_gram11_run56 := by decide +kernel

private def box35042_0_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram11_run56.bind (run row35042Orientation.signs 5 0x74212130321042a721a7))).map Grid.toRows)
private def box35042_0_gram11_run64 : Option (Grid 11) := box35042_0_gram11_run64Rows.map Grid.ofRows
private theorem box35042_0_gram11_run64_eq : (box35042_0_gram11_run56.bind (run row35042Orientation.signs 5 0x74212130321042a721a7)) = box35042_0_gram11_run64 := by decide +kernel

private theorem box35042_0_gram11_run : box35042_0_gram9_right.bind (run row35042Orientation.signs 69 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a497217497834281327198402130321021748073703242813271213032102174827342813271213021748273428132712130321021748273428121303210827321303210703121307581738184713271) = box35042_0_gram11_run64 :=
  run_from_eq row35042Orientation.signs 8 61 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a497217497834281327198402130321021748073703242813271213032102174827342813271213021748273428132712130321021748273428121303210827321303210703121307581738184713271 box35042_0_gram11_run0_eq (run_from_eq row35042Orientation.signs 8 53 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a4972174978342813271984021303210217480737032428132712130321021748273428132712130217482734281327121303210217482734281213032108273 box35042_0_gram11_run8_eq (run_from_eq row35042Orientation.signs 8 45 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a49721749783428132719840213032102174807370324281327121303210217482734281327121302174827342813271 box35042_0_gram11_run16_eq (run_from_eq row35042Orientation.signs 8 37 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a497217497834281327198402130321021748073703242813271213032102174 box35042_0_gram11_run24_eq (run_from_eq row35042Orientation.signs 8 29 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a4972174978342813271984021303210 box35042_0_gram11_run32_eq (run_from_eq row35042Orientation.signs 8 21 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398 box35042_0_gram11_run40_eq (run_from_eq row35042Orientation.signs 8 13 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653 box35042_0_gram11_run48_eq (run_from_eq row35042Orientation.signs 8 5 0x74212130321042a721a721a6a27671a4a274a174765363724281 box35042_0_gram11_run56_eq (box35042_0_gram11_run64_eq))))))))

def box35042_0_gram11 : Tree 11 := .close 69 0x74212130321042a721a721a6a27671a4a274a1747653637242818271a4902130321063a8a08386537653a3726372a0727032327121303210a398a497217497834281327198402130321021748073703242813271213032102174827342813271213021748273428132712130321021748273428121303210827321303210703121307581738184713271
private theorem box35042_0_gram11_checked : box35042_0_gram11.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box35042_0_gram11_run (by decide +kernel)

def box35042_0_gram9 : Tree 11 := .split 8 0x32102130321021303210213073813271 1 7 (-109976266625458) box35042_0_gram10 box35042_0_gram11
private theorem box35042_0_gram9_checked : box35042_0_gram9.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box35042_0_gram9_run box35042_0_gram9_left_eq box35042_0_gram9_right_eq box35042_0_gram10_checked box35042_0_gram11_checked

private theorem box35042_0_gram12_run : box35042_0_gram8_right.bind (run row35042Orientation.signs 0 0x0) = box35042_0_gram8_right :=
  run_from_zero row35042Orientation.signs 0 box35042_0_gram8_right

private def box35042_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram8_right 0 0 3 7 (144368974824377) false).map Grid.toRows)
private def box35042_0_gram12_left : Option (Grid 11) := box35042_0_gram12_leftRows.map Grid.ofRows
private theorem box35042_0_gram12_left_eq : splitChild? row35042Orientation.signs box35042_0_gram8_right 0 0 3 7 (144368974824377) false = box35042_0_gram12_left := by decide +kernel

private def box35042_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram8_right 0 0 3 7 (144368974824377) true).map Grid.toRows)
private def box35042_0_gram12_right : Option (Grid 11) := box35042_0_gram12_rightRows.map Grid.ofRows
private theorem box35042_0_gram12_right_eq : splitChild? row35042Orientation.signs box35042_0_gram8_right 0 0 3 7 (144368974824377) true = box35042_0_gram12_right := by decide +kernel

private def box35042_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram12_left.bind (run row35042Orientation.signs 2 0xa0838073))).map Grid.toRows)
private def box35042_0_gram13_run0 : Option (Grid 11) := box35042_0_gram13_run0Rows.map Grid.ofRows
private theorem box35042_0_gram13_run0_eq : (box35042_0_gram12_left.bind (run row35042Orientation.signs 2 0xa0838073)) = box35042_0_gram13_run0 := by decide +kernel

private theorem box35042_0_gram13_run : box35042_0_gram12_left.bind (run row35042Orientation.signs 2 0xa0838073) = box35042_0_gram13_run0 :=
  box35042_0_gram13_run0_eq

private def box35042_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram13_run0 0 0 1 7 (-27689086283972) false).map Grid.toRows)
private def box35042_0_gram13_left : Option (Grid 11) := box35042_0_gram13_leftRows.map Grid.ofRows
private theorem box35042_0_gram13_left_eq : splitChild? row35042Orientation.signs box35042_0_gram13_run0 0 0 1 7 (-27689086283972) false = box35042_0_gram13_left := by decide +kernel

private def box35042_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram13_run0 0 0 1 7 (-27689086283972) true).map Grid.toRows)
private def box35042_0_gram13_right : Option (Grid 11) := box35042_0_gram13_rightRows.map Grid.ofRows
private theorem box35042_0_gram13_right_eq : splitChild? row35042Orientation.signs box35042_0_gram13_run0 0 0 1 7 (-27689086283972) true = box35042_0_gram13_right := by decide +kernel

private def box35042_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram13_left.bind (run row35042Orientation.signs 1 0x8471))).map Grid.toRows)
private def box35042_0_gram14_run0 : Option (Grid 11) := box35042_0_gram14_run0Rows.map Grid.ofRows
private theorem box35042_0_gram14_run0_eq : (box35042_0_gram13_left.bind (run row35042Orientation.signs 1 0x8471)) = box35042_0_gram14_run0 := by decide +kernel

private theorem box35042_0_gram14_run : box35042_0_gram13_left.bind (run row35042Orientation.signs 1 0x8471) = box35042_0_gram14_run0 :=
  box35042_0_gram14_run0_eq

private def box35042_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram14_run0 0 0 3 7 (119229662738392) false).map Grid.toRows)
private def box35042_0_gram14_left : Option (Grid 11) := box35042_0_gram14_leftRows.map Grid.ofRows
private theorem box35042_0_gram14_left_eq : splitChild? row35042Orientation.signs box35042_0_gram14_run0 0 0 3 7 (119229662738392) false = box35042_0_gram14_left := by decide +kernel

private def box35042_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_0_gram14_run0 0 0 3 7 (119229662738392) true).map Grid.toRows)
private def box35042_0_gram14_right : Option (Grid 11) := box35042_0_gram14_rightRows.map Grid.ofRows
private theorem box35042_0_gram14_right_eq : splitChild? row35042Orientation.signs box35042_0_gram14_run0 0 0 3 7 (119229662738392) true = box35042_0_gram14_right := by decide +kernel

private def box35042_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram14_left.bind (run row35042Orientation.signs 8 0xa42121a0a120a21042a721a771a4a084a274a174a4904280a08382738073a0727031))).map Grid.toRows)
private def box35042_0_gram15_run0 : Option (Grid 11) := box35042_0_gram15_run0Rows.map Grid.ofRows
private theorem box35042_0_gram15_run0_eq : (box35042_0_gram14_left.bind (run row35042Orientation.signs 8 0xa42121a0a120a21042a721a771a4a084a274a174a4904280a08382738073a0727031)) = box35042_0_gram15_run0 := by decide +kernel

private def box35042_0_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram15_run0.bind (run row35042Orientation.signs 8 0xa42121a0a120a21042a721a771a4a084a274))).map Grid.toRows)
private def box35042_0_gram15_run8 : Option (Grid 11) := box35042_0_gram15_run8Rows.map Grid.ofRows
private theorem box35042_0_gram15_run8_eq : (box35042_0_gram15_run0.bind (run row35042Orientation.signs 8 0xa42121a0a120a21042a721a771a4a084a274)) = box35042_0_gram15_run8 := by decide +kernel

private def box35042_0_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram15_run8.bind (run row35042Orientation.signs 1 0xa421))).map Grid.toRows)
private def box35042_0_gram15_run16 : Option (Grid 11) := box35042_0_gram15_run16Rows.map Grid.ofRows
private theorem box35042_0_gram15_run16_eq : (box35042_0_gram15_run8.bind (run row35042Orientation.signs 1 0xa421)) = box35042_0_gram15_run16 := by decide +kernel

private theorem box35042_0_gram15_run : box35042_0_gram14_left.bind (run row35042Orientation.signs 17 0xa42121a0a120a21042a721a771a4a084a274a174a4904280a08382738073a0727031) = box35042_0_gram15_run16 :=
  run_from_eq row35042Orientation.signs 8 9 0xa42121a0a120a21042a721a771a4a084a274a174a4904280a08382738073a0727031 box35042_0_gram15_run0_eq (run_from_eq row35042Orientation.signs 8 1 0xa42121a0a120a21042a721a771a4a084a274 box35042_0_gram15_run8_eq (box35042_0_gram15_run16_eq))

def box35042_0_gram15 : Tree 11 := .close 17 0xa42121a0a120a21042a721a771a4a084a274a174a4904280a08382738073a0727031
private theorem box35042_0_gram15_checked : box35042_0_gram15.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box35042_0_gram15_run (by decide +kernel)

private def box35042_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram14_right.bind (run row35042Orientation.signs 8 0x7321321021a821a7a276a17476a2a2718271a4902180a193a0838073a072708182712180827391738073))).map Grid.toRows)
private def box35042_0_gram16_run0 : Option (Grid 11) := box35042_0_gram16_run0Rows.map Grid.ofRows
private theorem box35042_0_gram16_run0_eq : (box35042_0_gram14_right.bind (run row35042Orientation.signs 8 0x7321321021a821a7a276a17476a2a2718271a4902180a193a0838073a072708182712180827391738073)) = box35042_0_gram16_run0 := by decide +kernel

private def box35042_0_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram16_run0.bind (run row35042Orientation.signs 8 0x7321321021a821a7a276a17476a2a2718271a4902180a193a083))).map Grid.toRows)
private def box35042_0_gram16_run8 : Option (Grid 11) := box35042_0_gram16_run8Rows.map Grid.ofRows
private theorem box35042_0_gram16_run8_eq : (box35042_0_gram16_run0.bind (run row35042Orientation.signs 8 0x7321321021a821a7a276a17476a2a2718271a4902180a193a083)) = box35042_0_gram16_run8 := by decide +kernel

private def box35042_0_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram16_run8.bind (run row35042Orientation.signs 5 0x7321321021a821a7a276))).map Grid.toRows)
private def box35042_0_gram16_run16 : Option (Grid 11) := box35042_0_gram16_run16Rows.map Grid.ofRows
private theorem box35042_0_gram16_run16_eq : (box35042_0_gram16_run8.bind (run row35042Orientation.signs 5 0x7321321021a821a7a276)) = box35042_0_gram16_run16 := by decide +kernel

private theorem box35042_0_gram16_run : box35042_0_gram14_right.bind (run row35042Orientation.signs 21 0x7321321021a821a7a276a17476a2a2718271a4902180a193a0838073a072708182712180827391738073) = box35042_0_gram16_run16 :=
  run_from_eq row35042Orientation.signs 8 13 0x7321321021a821a7a276a17476a2a2718271a4902180a193a0838073a072708182712180827391738073 box35042_0_gram16_run0_eq (run_from_eq row35042Orientation.signs 8 5 0x7321321021a821a7a276a17476a2a2718271a4902180a193a083 box35042_0_gram16_run8_eq (box35042_0_gram16_run16_eq))

def box35042_0_gram16 : Tree 11 := .close 21 0x7321321021a821a7a276a17476a2a2718271a4902180a193a0838073a072708182712180827391738073
private theorem box35042_0_gram16_checked : box35042_0_gram16.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box35042_0_gram16_run (by decide +kernel)

def box35042_0_gram14 : Tree 11 := .split 1 0x8471 3 7 (119229662738392) box35042_0_gram15 box35042_0_gram16
private theorem box35042_0_gram14_checked : box35042_0_gram14.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box35042_0_gram14_run box35042_0_gram14_left_eq box35042_0_gram14_right_eq box35042_0_gram15_checked box35042_0_gram16_checked

private def box35042_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram13_right.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a28182712130a276a17476a2a271a49021803270a072758154818471437182717031))).map Grid.toRows)
private def box35042_0_gram17_run0 : Option (Grid 11) := box35042_0_gram17_run0Rows.map Grid.ofRows
private theorem box35042_0_gram17_run0_eq : (box35042_0_gram13_right.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a28182712130a276a17476a2a271a49021803270a072758154818471437182717031)) = box35042_0_gram17_run0 := by decide +kernel

private def box35042_0_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram17_run0.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a28182712130a276a17476a2a271a4902180))).map Grid.toRows)
private def box35042_0_gram17_run8 : Option (Grid 11) := box35042_0_gram17_run8Rows.map Grid.ofRows
private theorem box35042_0_gram17_run8_eq : (box35042_0_gram17_run0.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a28182712130a276a17476a2a271a4902180)) = box35042_0_gram17_run8 := by decide +kernel

private def box35042_0_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram17_run8.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a281))).map Grid.toRows)
private def box35042_0_gram17_run16 : Option (Grid 11) := box35042_0_gram17_run16Rows.map Grid.ofRows
private theorem box35042_0_gram17_run16_eq : (box35042_0_gram17_run8.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a281)) = box35042_0_gram17_run16 := by decide +kernel

private def box35042_0_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram17_run16.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042))).map Grid.toRows)
private def box35042_0_gram17_run24 : Option (Grid 11) := box35042_0_gram17_run24Rows.map Grid.ofRows
private theorem box35042_0_gram17_run24_eq : (box35042_0_gram17_run16.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042)) = box35042_0_gram17_run24 := by decide +kernel

private def box35042_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram17_run24.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781))).map Grid.toRows)
private def box35042_0_gram17_run32 : Option (Grid 11) := box35042_0_gram17_run32Rows.map Grid.ofRows
private theorem box35042_0_gram17_run32_eq : (box35042_0_gram17_run24.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781)) = box35042_0_gram17_run32 := by decide +kernel

private def box35042_0_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram17_run32.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a7))).map Grid.toRows)
private def box35042_0_gram17_run40 : Option (Grid 11) := box35042_0_gram17_run40Rows.map Grid.ofRows
private theorem box35042_0_gram17_run40_eq : (box35042_0_gram17_run32.bind (run row35042Orientation.signs 8 0xa48284525432a28182714251a4902130321042a721a7)) = box35042_0_gram17_run40 := by decide +kernel

private def box35042_0_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram17_run40.bind (run row35042Orientation.signs 3 0xa48284525432))).map Grid.toRows)
private def box35042_0_gram17_run48 : Option (Grid 11) := box35042_0_gram17_run48Rows.map Grid.ofRows
private theorem box35042_0_gram17_run48_eq : (box35042_0_gram17_run40.bind (run row35042Orientation.signs 3 0xa48284525432)) = box35042_0_gram17_run48 := by decide +kernel

private theorem box35042_0_gram17_run : box35042_0_gram13_right.bind (run row35042Orientation.signs 51 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a28182712130a276a17476a2a271a49021803270a072758154818471437182717031) = box35042_0_gram17_run48 :=
  run_from_eq row35042Orientation.signs 8 43 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a28182712130a276a17476a2a271a49021803270a072758154818471437182717031 box35042_0_gram17_run0_eq (run_from_eq row35042Orientation.signs 8 35 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a28182712130a276a17476a2a271a4902180 box35042_0_gram17_run8_eq (run_from_eq row35042Orientation.signs 8 27 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a281 box35042_0_gram17_run16_eq (run_from_eq row35042Orientation.signs 8 19 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042 box35042_0_gram17_run24_eq (run_from_eq row35042Orientation.signs 8 11 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781 box35042_0_gram17_run32_eq (run_from_eq row35042Orientation.signs 8 3 0xa48284525432a28182714251a4902130321042a721a7 box35042_0_gram17_run40_eq (box35042_0_gram17_run48_eq))))))

def box35042_0_gram17 : Tree 11 := .close 51 0xa48284525432a28182714251a4902130321042a721a752a6a276a574a174a08376a28042a781a281a490a34042a7a174a083a0728042a371a49042a7a276a08376a2a372a28182712130a276a17476a2a271a49021803270a072758154818471437182717031
private theorem box35042_0_gram17_checked : box35042_0_gram17.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box35042_0_gram17_run (by decide +kernel)

def box35042_0_gram13 : Tree 11 := .split 2 0xa0838073 1 7 (-27689086283972) box35042_0_gram14 box35042_0_gram17
private theorem box35042_0_gram13_checked : box35042_0_gram13.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box35042_0_gram13_run box35042_0_gram13_left_eq box35042_0_gram13_right_eq box35042_0_gram14_checked box35042_0_gram17_checked

private def box35042_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram12_right.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4a194a49021303210a072a276a083807376a2a27182712130a397328770839730))).map Grid.toRows)
private def box35042_0_gram18_run0 : Option (Grid 11) := box35042_0_gram18_run0Rows.map Grid.ofRows
private theorem box35042_0_gram18_run0_eq : (box35042_0_gram12_right.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4a194a49021303210a072a276a083807376a2a27182712130a397328770839730)) = box35042_0_gram18_run0 := by decide +kernel

private def box35042_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram18_run0.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4a194a49021303210a072a276a0838073))).map Grid.toRows)
private def box35042_0_gram18_run8 : Option (Grid 11) := box35042_0_gram18_run8Rows.map Grid.ofRows
private theorem box35042_0_gram18_run8_eq : (box35042_0_gram18_run0.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4a194a49021303210a072a276a0838073)) = box35042_0_gram18_run8 := by decide +kernel

private def box35042_0_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram18_run8.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4))).map Grid.toRows)
private def box35042_0_gram18_run16 : Option (Grid 11) := box35042_0_gram18_run16Rows.map Grid.ofRows
private theorem box35042_0_gram18_run16_eq : (box35042_0_gram18_run8.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4)) = box35042_0_gram18_run16 := by decide +kernel

private def box35042_0_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram18_run16.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481))).map Grid.toRows)
private def box35042_0_gram18_run24 : Option (Grid 11) := box35042_0_gram18_run24Rows.map Grid.ofRows
private theorem box35042_0_gram18_run24_eq : (box35042_0_gram18_run16.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481)) = box35042_0_gram18_run24 := by decide +kernel

private def box35042_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram18_run24.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a5439143))).map Grid.toRows)
private def box35042_0_gram18_run32 : Option (Grid 11) := box35042_0_gram18_run32Rows.map Grid.ofRows
private theorem box35042_0_gram18_run32_eq : (box35042_0_gram18_run24.bind (run row35042Orientation.signs 8 0x54212130321042a721a752a6a27671a4a193a5439143)) = box35042_0_gram18_run32 := by decide +kernel

private def box35042_0_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_0_gram18_run32.bind (run row35042Orientation.signs 3 0x542121303210))).map Grid.toRows)
private def box35042_0_gram18_run40 : Option (Grid 11) := box35042_0_gram18_run40Rows.map Grid.ofRows
private theorem box35042_0_gram18_run40_eq : (box35042_0_gram18_run32.bind (run row35042Orientation.signs 3 0x542121303210)) = box35042_0_gram18_run40 := by decide +kernel

private theorem box35042_0_gram18_run : box35042_0_gram12_right.bind (run row35042Orientation.signs 43 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4a194a49021303210a072a276a083807376a2a27182712130a397328770839730) = box35042_0_gram18_run40 :=
  run_from_eq row35042Orientation.signs 8 35 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4a194a49021303210a072a276a083807376a2a27182712130a397328770839730 box35042_0_gram18_run0_eq (run_from_eq row35042Orientation.signs 8 27 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4a194a49021303210a072a276a0838073 box35042_0_gram18_run8_eq (run_from_eq row35042Orientation.signs 8 19 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4 box35042_0_gram18_run16_eq (run_from_eq row35042Orientation.signs 8 11 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481 box35042_0_gram18_run24_eq (run_from_eq row35042Orientation.signs 8 3 0x54212130321042a721a752a6a27671a4a193a5439143 box35042_0_gram18_run32_eq (box35042_0_gram18_run40_eq)))))

def box35042_0_gram18 : Tree 11 := .close 43 0x54212130321042a721a752a6a27671a4a193a543914376a2a490a3404387a27676a2a0725481a2818271842121308420321042a770a4a194a49021303210a072a276a083807376a2a27182712130a397328770839730
private theorem box35042_0_gram18_checked : box35042_0_gram18.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box35042_0_gram18_run (by decide +kernel)

def box35042_0_gram12 : Tree 11 := .split 0 0x0 3 7 (144368974824377) box35042_0_gram13 box35042_0_gram18
private theorem box35042_0_gram12_checked : box35042_0_gram12.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box35042_0_gram12_run box35042_0_gram12_left_eq box35042_0_gram12_right_eq box35042_0_gram13_checked box35042_0_gram18_checked

def box35042_0_gram8 : Tree 11 := .split 1 0x7183 1 7 (-68832676454715) box35042_0_gram9 box35042_0_gram12
private theorem box35042_0_gram8_checked : box35042_0_gram8.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box35042_0_gram8_run box35042_0_gram8_left_eq box35042_0_gram8_right_eq box35042_0_gram9_checked box35042_0_gram12_checked

def box35042_0_gram0 : Tree 11 := .split 14 0x63203210a27676a2a38121303210a276a185a1835481803150319140 3 7 (94090350652408) box35042_0_gram1 box35042_0_gram8
private theorem box35042_0_gram0_checked : box35042_0_gram0.checkToFrom row35042Orientation.signs (fun _ => false) box35042_0_start = true :=
  Tree.checkToFrom_split_eq box35042_0_gram0_run box35042_0_gram0_left_eq box35042_0_gram0_right_eq box35042_0_gram1_checked box35042_0_gram8_checked

def box35042_0 : CoherenceTree 11 := .box box35042_0_gram0

theorem box35042_0_checked : box35042_0.withAngles row35042Pattern row35042Orientation.signs row35042Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35042Pattern) (s := row35042Orientation.signs) (cuts := row35042Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box35042_0_gram0)
    box35042_0_start_eq box35042_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
