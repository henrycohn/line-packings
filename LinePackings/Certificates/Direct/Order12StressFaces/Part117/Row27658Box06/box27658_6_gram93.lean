module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram92_left.bind (run row27658Orientation.signs 26 0x76325021b2903210b084b083807376212130732032106197b19342519170217097402130b3977653407192703270974097307310))).map Grid.toRows)
private def box27658_6_gram93_run0 : Option (Grid 12) := box27658_6_gram93_run0Rows.map Grid.ofRows
private theorem box27658_6_gram93_run0_eq : (box27658_6_gram92_left.bind (run row27658Orientation.signs 26 0x76325021b2903210b084b083807376212130732032106197b19342519170217097402130b3977653407192703270974097307310)) = box27658_6_gram93_run0 := by decide +kernel

private theorem box27658_6_gram93_run : box27658_6_gram92_left.bind (run row27658Orientation.signs 26 0x76325021b2903210b084b083807376212130732032106197b19342519170217097402130b3977653407192703270974097307310) = box27658_6_gram93_run0 :=
  box27658_6_gram93_run0_eq

private def box27658_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram93_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27658_6_gram93_left : Option (Grid 12) := box27658_6_gram93_leftRows.map Grid.ofRows
private theorem box27658_6_gram93_left_eq : splitChild? row27658Orientation.signs box27658_6_gram93_run0 0 0 1 7 (-78285928836312) false = box27658_6_gram93_left := by decide +kernel

private def box27658_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram93_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27658_6_gram93_right : Option (Grid 12) := box27658_6_gram93_rightRows.map Grid.ofRows
private theorem box27658_6_gram93_right_eq : splitChild? row27658Orientation.signs box27658_6_gram93_run0 0 0 1 7 (-78285928836312) true = box27658_6_gram93_right := by decide +kernel

private def box27658_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram93_left.bind (run row27658Orientation.signs 11 0xb6906097974095406094b08440515310507150745471))).map Grid.toRows)
private def box27658_6_gram94_run0 : Option (Grid 12) := box27658_6_gram94_run0Rows.map Grid.ofRows
private theorem box27658_6_gram94_run0_eq : (box27658_6_gram93_left.bind (run row27658Orientation.signs 11 0xb6906097974095406094b08440515310507150745471)) = box27658_6_gram94_run0 := by decide +kernel

private theorem box27658_6_gram94_run : box27658_6_gram93_left.bind (run row27658Orientation.signs 11 0xb6906097974095406094b08440515310507150745471) = box27658_6_gram94_run0 :=
  box27658_6_gram94_run0_eq

private def box27658_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram94_run0 0 0 0 7 (78190246005256) false).map Grid.toRows)
private def box27658_6_gram94_left : Option (Grid 12) := box27658_6_gram94_leftRows.map Grid.ofRows
private theorem box27658_6_gram94_left_eq : splitChild? row27658Orientation.signs box27658_6_gram94_run0 0 0 0 7 (78190246005256) false = box27658_6_gram94_left := by decide +kernel

private def box27658_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram94_run0 0 0 0 7 (78190246005256) true).map Grid.toRows)
private def box27658_6_gram94_right : Option (Grid 12) := box27658_6_gram94_rightRows.map Grid.ofRows
private theorem box27658_6_gram94_right_eq : splitChild? row27658Orientation.signs box27658_6_gram94_run0 0 0 0 7 (78190246005256) true = box27658_6_gram94_right := by decide +kernel

private def box27658_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram94_left.bind (run row27658Orientation.signs 32 0x21b8b296b18492839873827392538132b621987084709740b14021307320531052103210b296b284b08492839573827380736132b2818271507142703270217073207310))).map Grid.toRows)
private def box27658_6_gram95_run0 : Option (Grid 12) := box27658_6_gram95_run0Rows.map Grid.ofRows
private theorem box27658_6_gram95_run0_eq : (box27658_6_gram94_left.bind (run row27658Orientation.signs 32 0x21b8b296b18492839873827392538132b621987084709740b14021307320531052103210b296b284b08492839573827380736132b2818271507142703270217073207310)) = box27658_6_gram95_run0 := by decide +kernel

private def box27658_6_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram95_run0.bind (run row27658Orientation.signs 2 0x21b8b296))).map Grid.toRows)
private def box27658_6_gram95_run32 : Option (Grid 12) := box27658_6_gram95_run32Rows.map Grid.ofRows
private theorem box27658_6_gram95_run32_eq : (box27658_6_gram95_run0.bind (run row27658Orientation.signs 2 0x21b8b296)) = box27658_6_gram95_run32 := by decide +kernel

private theorem box27658_6_gram95_run : box27658_6_gram94_left.bind (run row27658Orientation.signs 34 0x21b8b296b18492839873827392538132b621987084709740b14021307320531052103210b296b284b08492839573827380736132b2818271507142703270217073207310) = box27658_6_gram95_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x21b8b296b18492839873827392538132b621987084709740b14021307320531052103210b296b284b08492839573827380736132b2818271507142703270217073207310 box27658_6_gram95_run0_eq (box27658_6_gram95_run32_eq)

def box27658_6_gram95 : Tree 12 := .close 34 0x21b8b296b18492839873827392538132b621987084709740b14021307320531052103210b296b284b08492839573827380736132b2818271507142703270217073207310
private theorem box27658_6_gram95_checked : box27658_6_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram94_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram95_run (by decide +kernel)

private def box27658_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram94_right.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16581939253a1b291b2b1829562615282718261b52165bab296a2659265b184816363526152b52165ba86b9b296b6218621b52186b96197b296b284b1848193925376326132b621987084708270b1709840954061205310321061976097b296b284b084807392537632b281827152718071405150219270427032709170217097407310))).map Grid.toRows)
private def box27658_6_gram96_run0 : Option (Grid 12) := box27658_6_gram96_run0Rows.map Grid.ofRows
private theorem box27658_6_gram96_run0_eq : (box27658_6_gram94_right.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16581939253a1b291b2b1829562615282718261b52165bab296a2659265b184816363526152b52165ba86b9b296b6218621b52186b96197b296b284b1848193925376326132b621987084708270b1709840954061205310321061976097b296b284b084807392537632b281827152718071405150219270427032709170217097407310)) = box27658_6_gram96_run0 := by decide +kernel

private def box27658_6_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram96_run0.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16581939253a1b291b2b1829562615282718261b52165bab296a2659265b184816363526152b52165ba86b9b296b6218621b52186b96197b296b284b184819392537632))).map Grid.toRows)
private def box27658_6_gram96_run32 : Option (Grid 12) := box27658_6_gram96_run32Rows.map Grid.ofRows
private theorem box27658_6_gram96_run32_eq : (box27658_6_gram96_run0.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16581939253a1b291b2b1829562615282718261b52165bab296a2659265b184816363526152b52165ba86b9b296b6218621b52186b96197b296b284b184819392537632)) = box27658_6_gram96_run32 := by decide +kernel

private def box27658_6_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram96_run32.bind (run row27658Orientation.signs 8 0xb281827121b8b296b1a59265a1658193))).map Grid.toRows)
private def box27658_6_gram96_run64 : Option (Grid 12) := box27658_6_gram96_run64Rows.map Grid.ofRows
private theorem box27658_6_gram96_run64_eq : (box27658_6_gram96_run32.bind (run row27658Orientation.signs 8 0xb281827121b8b296b1a59265a1658193)) = box27658_6_gram96_run64 := by decide +kernel

private theorem box27658_6_gram96_run : box27658_6_gram94_right.bind (run row27658Orientation.signs 72 0xb281827121b8b296b1a59265a16581939253a1b291b2b1829562615282718261b52165bab296a2659265b184816363526152b52165ba86b9b296b6218621b52186b96197b296b284b1848193925376326132b621987084708270b1709840954061205310321061976097b296b284b084807392537632b281827152718071405150219270427032709170217097407310) = box27658_6_gram96_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0xb281827121b8b296b1a59265a16581939253a1b291b2b1829562615282718261b52165bab296a2659265b184816363526152b52165ba86b9b296b6218621b52186b96197b296b284b1848193925376326132b621987084708270b1709840954061205310321061976097b296b284b084807392537632b281827152718071405150219270427032709170217097407310 box27658_6_gram96_run0_eq (run_from_eq row27658Orientation.signs 32 8 0xb281827121b8b296b1a59265a16581939253a1b291b2b1829562615282718261b52165bab296a2659265b184816363526152b52165ba86b9b296b6218621b52186b96197b296b284b184819392537632 box27658_6_gram96_run32_eq (box27658_6_gram96_run64_eq))

def box27658_6_gram96 : Tree 12 := .close 72 0xb281827121b8b296b1a59265a16581939253a1b291b2b1829562615282718261b52165bab296a2659265b184816363526152b52165ba86b9b296b6218621b52186b96197b296b284b1848193925376326132b621987084708270b1709840954061205310321061976097b296b284b084807392537632b281827152718071405150219270427032709170217097407310
private theorem box27658_6_gram96_checked : box27658_6_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram94_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram96_run (by decide +kernel)

def box27658_6_gram94 : Tree 12 := .split 11 0xb6906097974095406094b08440515310507150745471 0 7 (78190246005256) box27658_6_gram95 box27658_6_gram96
private theorem box27658_6_gram94_checked : box27658_6_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram93_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram94_run box27658_6_gram94_left_eq box27658_6_gram94_right_eq box27658_6_gram95_checked box27658_6_gram96_checked

private def box27658_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram93_right.bind (run row27658Orientation.signs 32 0x732032b8b397b387b796b29692538271b62176216170b74097409540b140213053103210b2966094b284b0848073925381326132603282714271405176215021b690954021307320531052103210649760978132613282715071974021306197b08450747632b281547182718071407132707310))).map Grid.toRows)
private def box27658_6_gram97_run0 : Option (Grid 12) := box27658_6_gram97_run0Rows.map Grid.ofRows
private theorem box27658_6_gram97_run0_eq : (box27658_6_gram93_right.bind (run row27658Orientation.signs 32 0x732032b8b397b387b796b29692538271b62176216170b74097409540b140213053103210b2966094b284b0848073925381326132603282714271405176215021b690954021307320531052103210649760978132613282715071974021306197b08450747632b281547182718071407132707310)) = box27658_6_gram97_run0 := by decide +kernel

private def box27658_6_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram97_run0.bind (run row27658Orientation.signs 26 0x732032b8b397b387b796b29692538271b62176216170b74097409540b140213053103210b2966094b284b0848073925381326132))).map Grid.toRows)
private def box27658_6_gram97_run32 : Option (Grid 12) := box27658_6_gram97_run32Rows.map Grid.ofRows
private theorem box27658_6_gram97_run32_eq : (box27658_6_gram97_run0.bind (run row27658Orientation.signs 26 0x732032b8b397b387b796b29692538271b62176216170b74097409540b140213053103210b2966094b284b0848073925381326132)) = box27658_6_gram97_run32 := by decide +kernel

private theorem box27658_6_gram97_run : box27658_6_gram93_right.bind (run row27658Orientation.signs 58 0x732032b8b397b387b796b29692538271b62176216170b74097409540b140213053103210b2966094b284b0848073925381326132603282714271405176215021b690954021307320531052103210649760978132613282715071974021306197b08450747632b281547182718071407132707310) = box27658_6_gram97_run32 :=
  run_from_eq row27658Orientation.signs 32 26 0x732032b8b397b387b796b29692538271b62176216170b74097409540b140213053103210b2966094b284b0848073925381326132603282714271405176215021b690954021307320531052103210649760978132613282715071974021306197b08450747632b281547182718071407132707310 box27658_6_gram97_run0_eq (box27658_6_gram97_run32_eq)

def box27658_6_gram97 : Tree 12 := .close 58 0x732032b8b397b387b796b29692538271b62176216170b74097409540b140213053103210b2966094b284b0848073925381326132603282714271405176215021b690954021307320531052103210649760978132613282715071974021306197b08450747632b281547182718071407132707310
private theorem box27658_6_gram97_checked : box27658_6_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram93_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram97_run (by decide +kernel)

def box27658_6_gram93 : Tree 12 := .split 26 0x76325021b2903210b084b083807376212130732032106197b19342519170217097402130b3977653407192703270974097307310 1 7 (-78285928836312) box27658_6_gram94 box27658_6_gram97
theorem box27658_6_gram93_checked : box27658_6_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram92_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram93_run box27658_6_gram93_left_eq box27658_6_gram93_right_eq box27658_6_gram94_checked box27658_6_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
