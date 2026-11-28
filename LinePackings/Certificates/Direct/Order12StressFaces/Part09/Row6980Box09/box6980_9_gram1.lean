module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.Bounds

/-! # Gram checks for row 6980 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram0_left.bind (run row6980Orientation.signs 8 0x213032102130326121303210326121303210))).map Grid.toRows)
private def box6980_9_gram1_run0 : Option (Grid 12) := box6980_9_gram1_run0Rows.map Grid.ofRows
private theorem box6980_9_gram1_run0_eq : (box6980_9_gram0_left.bind (run row6980Orientation.signs 8 0x213032102130326121303210326121303210)) = box6980_9_gram1_run0 := by decide +kernel

private def box6980_9_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram1_run0.bind (run row6980Orientation.signs 1 0x2130))).map Grid.toRows)
private def box6980_9_gram1_run8 : Option (Grid 12) := box6980_9_gram1_run8Rows.map Grid.ofRows
private theorem box6980_9_gram1_run8_eq : (box6980_9_gram1_run0.bind (run row6980Orientation.signs 1 0x2130)) = box6980_9_gram1_run8 := by decide +kernel

private theorem box6980_9_gram1_run : box6980_9_gram0_left.bind (run row6980Orientation.signs 9 0x213032102130326121303210326121303210) = box6980_9_gram1_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x213032102130326121303210326121303210 box6980_9_gram1_run0_eq (box6980_9_gram1_run8_eq)

private def box6980_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram1_run8 0 0 3 4 (113589029769133) false).map Grid.toRows)
private def box6980_9_gram1_left : Option (Grid 12) := box6980_9_gram1_leftRows.map Grid.ofRows
private theorem box6980_9_gram1_left_eq : splitChild? row6980Orientation.signs box6980_9_gram1_run8 0 0 3 4 (113589029769133) false = box6980_9_gram1_left := by decide +kernel

private def box6980_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram1_run8 0 0 3 4 (113589029769133) true).map Grid.toRows)
private def box6980_9_gram1_right : Option (Grid 12) := box6980_9_gram1_rightRows.map Grid.ofRows
private theorem box6980_9_gram1_right_eq : splitChild? row6980Orientation.signs box6980_9_gram1_run8 0 0 3 4 (113589029769133) true = box6980_9_gram1_right := by decide +kernel

private theorem box6980_9_gram2_run : box6980_9_gram1_left.bind (run row6980Orientation.signs 0 0x0) = box6980_9_gram1_left :=
  run_from_zero row6980Orientation.signs 0 box6980_9_gram1_left

private def box6980_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram1_left 0 0 3 5 (-126210472078430) false).map Grid.toRows)
private def box6980_9_gram2_left : Option (Grid 12) := box6980_9_gram2_leftRows.map Grid.ofRows
private theorem box6980_9_gram2_left_eq : splitChild? row6980Orientation.signs box6980_9_gram1_left 0 0 3 5 (-126210472078430) false = box6980_9_gram2_left := by decide +kernel

private def box6980_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram1_left 0 0 3 5 (-126210472078430) true).map Grid.toRows)
private def box6980_9_gram2_right : Option (Grid 12) := box6980_9_gram2_rightRows.map Grid.ofRows
private theorem box6980_9_gram2_right_eq : splitChild? row6980Orientation.signs box6980_9_gram1_left 0 0 3 5 (-126210472078430) true = box6980_9_gram2_right := by decide +kernel

private def box6980_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163))).map Grid.toRows)
private def box6980_9_gram3_run0 : Option (Grid 12) := box6980_9_gram3_run0Rows.map Grid.ofRows
private theorem box6980_9_gram3_run0_eq : (box6980_9_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163)) = box6980_9_gram3_run0 := by decide +kernel

private theorem box6980_9_gram3_run : box6980_9_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163) = box6980_9_gram3_run0 :=
  box6980_9_gram3_run0_eq

def box6980_9_gram3 : Tree 12 := .close 4 0x6185518365735163
private theorem box6980_9_gram3_checked : box6980_9_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram3_run (by decide +kernel)

private def box6980_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram2_right.bind (run row6980Orientation.signs 8 0x817551835371518353715183537151835371))).map Grid.toRows)
private def box6980_9_gram4_run0 : Option (Grid 12) := box6980_9_gram4_run0Rows.map Grid.ofRows
private theorem box6980_9_gram4_run0_eq : (box6980_9_gram2_right.bind (run row6980Orientation.signs 8 0x817551835371518353715183537151835371)) = box6980_9_gram4_run0 := by decide +kernel

private def box6980_9_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram4_run0.bind (run row6980Orientation.signs 1 0x8175))).map Grid.toRows)
private def box6980_9_gram4_run8 : Option (Grid 12) := box6980_9_gram4_run8Rows.map Grid.ofRows
private theorem box6980_9_gram4_run8_eq : (box6980_9_gram4_run0.bind (run row6980Orientation.signs 1 0x8175)) = box6980_9_gram4_run8 := by decide +kernel

private theorem box6980_9_gram4_run : box6980_9_gram2_right.bind (run row6980Orientation.signs 9 0x817551835371518353715183537151835371) = box6980_9_gram4_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x817551835371518353715183537151835371 box6980_9_gram4_run0_eq (box6980_9_gram4_run8_eq)

private def box6980_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram4_run8 0 0 3 4 (68453218315523) false).map Grid.toRows)
private def box6980_9_gram4_left : Option (Grid 12) := box6980_9_gram4_leftRows.map Grid.ofRows
private theorem box6980_9_gram4_left_eq : splitChild? row6980Orientation.signs box6980_9_gram4_run8 0 0 3 4 (68453218315523) false = box6980_9_gram4_left := by decide +kernel

private def box6980_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram4_run8 0 0 3 4 (68453218315523) true).map Grid.toRows)
private def box6980_9_gram4_right : Option (Grid 12) := box6980_9_gram4_rightRows.map Grid.ofRows
private theorem box6980_9_gram4_right_eq : splitChild? row6980Orientation.signs box6980_9_gram4_run8 0 0 3 4 (68453218315523) true = box6980_9_gram4_right := by decide +kernel

private theorem box6980_9_gram5_run : box6980_9_gram4_left.bind (run row6980Orientation.signs 0 0x0) = box6980_9_gram4_left :=
  run_from_zero row6980Orientation.signs 0 box6980_9_gram4_left

private def box6980_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram4_left 0 0 3 5 (-90442579714525) false).map Grid.toRows)
private def box6980_9_gram5_left : Option (Grid 12) := box6980_9_gram5_leftRows.map Grid.ofRows
private theorem box6980_9_gram5_left_eq : splitChild? row6980Orientation.signs box6980_9_gram4_left 0 0 3 5 (-90442579714525) false = box6980_9_gram5_left := by decide +kernel

private def box6980_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram4_left 0 0 3 5 (-90442579714525) true).map Grid.toRows)
private def box6980_9_gram5_right : Option (Grid 12) := box6980_9_gram5_rightRows.map Grid.ofRows
private theorem box6980_9_gram5_right_eq : splitChild? row6980Orientation.signs box6980_9_gram4_left 0 0 3 5 (-90442579714525) true = box6980_9_gram5_right := by decide +kernel

private def box6980_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram5_left.bind (run row6980Orientation.signs 8 0x53815361518661858175867376516521217087306185867370637651725165212170706361537651725180318175718351838753))).map Grid.toRows)
private def box6980_9_gram6_run0 : Option (Grid 12) := box6980_9_gram6_run0Rows.map Grid.ofRows
private theorem box6980_9_gram6_run0_eq : (box6980_9_gram5_left.bind (run row6980Orientation.signs 8 0x53815361518661858175867376516521217087306185867370637651725165212170706361537651725180318175718351838753)) = box6980_9_gram6_run0 := by decide +kernel

private def box6980_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram6_run0.bind (run row6980Orientation.signs 8 0x538153615186618581758673765165212170873061858673706376517251652121707063))).map Grid.toRows)
private def box6980_9_gram6_run8 : Option (Grid 12) := box6980_9_gram6_run8Rows.map Grid.ofRows
private theorem box6980_9_gram6_run8_eq : (box6980_9_gram6_run0.bind (run row6980Orientation.signs 8 0x538153615186618581758673765165212170873061858673706376517251652121707063)) = box6980_9_gram6_run8 := by decide +kernel

private def box6980_9_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram6_run8.bind (run row6980Orientation.signs 8 0x5381536151866185817586737651652121708730))).map Grid.toRows)
private def box6980_9_gram6_run16 : Option (Grid 12) := box6980_9_gram6_run16Rows.map Grid.ofRows
private theorem box6980_9_gram6_run16_eq : (box6980_9_gram6_run8.bind (run row6980Orientation.signs 8 0x5381536151866185817586737651652121708730)) = box6980_9_gram6_run16 := by decide +kernel

private def box6980_9_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram6_run16.bind (run row6980Orientation.signs 2 0x53815361))).map Grid.toRows)
private def box6980_9_gram6_run24 : Option (Grid 12) := box6980_9_gram6_run24Rows.map Grid.ofRows
private theorem box6980_9_gram6_run24_eq : (box6980_9_gram6_run16.bind (run row6980Orientation.signs 2 0x53815361)) = box6980_9_gram6_run24 := by decide +kernel

private theorem box6980_9_gram6_run : box6980_9_gram5_left.bind (run row6980Orientation.signs 26 0x53815361518661858175867376516521217087306185867370637651725165212170706361537651725180318175718351838753) = box6980_9_gram6_run24 :=
  run_from_eq row6980Orientation.signs 8 18 0x53815361518661858175867376516521217087306185867370637651725165212170706361537651725180318175718351838753 box6980_9_gram6_run0_eq (run_from_eq row6980Orientation.signs 8 10 0x538153615186618581758673765165212170873061858673706376517251652121707063 box6980_9_gram6_run8_eq (run_from_eq row6980Orientation.signs 8 2 0x5381536151866185817586737651652121708730 box6980_9_gram6_run16_eq (box6980_9_gram6_run24_eq)))

def box6980_9_gram6 : Tree 12 := .close 26 0x53815361518661858175867376516521217087306185867370637651725165212170706361537651725180318175718351838753
private theorem box6980_9_gram6_checked : box6980_9_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram6_run (by decide +kernel)

private def box6980_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram5_right.bind (run row6980Orientation.signs 8 0x31855371718581755183537151838753715353715183))).map Grid.toRows)
private def box6980_9_gram7_run0 : Option (Grid 12) := box6980_9_gram7_run0Rows.map Grid.ofRows
private theorem box6980_9_gram7_run0_eq : (box6980_9_gram5_right.bind (run row6980Orientation.signs 8 0x31855371718581755183537151838753715353715183)) = box6980_9_gram7_run0 := by decide +kernel

private def box6980_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram7_run0.bind (run row6980Orientation.signs 3 0x318553717185))).map Grid.toRows)
private def box6980_9_gram7_run8 : Option (Grid 12) := box6980_9_gram7_run8Rows.map Grid.ofRows
private theorem box6980_9_gram7_run8_eq : (box6980_9_gram7_run0.bind (run row6980Orientation.signs 3 0x318553717185)) = box6980_9_gram7_run8 := by decide +kernel

private theorem box6980_9_gram7_run : box6980_9_gram5_right.bind (run row6980Orientation.signs 11 0x31855371718581755183537151838753715353715183) = box6980_9_gram7_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x31855371718581755183537151838753715353715183 box6980_9_gram7_run0_eq (box6980_9_gram7_run8_eq)

def box6980_9_gram7 : Tree 12 := .close 11 0x31855371718581755183537151838753715353715183
private theorem box6980_9_gram7_checked : box6980_9_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box6980_9_gram7_run (by decide +kernel)

def box6980_9_gram5 : Tree 12 := .split 0 0x0 3 5 (-90442579714525) box6980_9_gram6 box6980_9_gram7
private theorem box6980_9_gram5_checked : box6980_9_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram5_run box6980_9_gram5_left_eq box6980_9_gram5_right_eq box6980_9_gram6_checked box6980_9_gram7_checked

private def box6980_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram4_right.bind (run row6980Orientation.signs 8 0x90439052935143519251953192315031403154989385915491835183815395434351549853745183534192419531543154214230421054989384918484314031))).map Grid.toRows)
private def box6980_9_gram8_run0 : Option (Grid 12) := box6980_9_gram8_run0Rows.map Grid.ofRows
private theorem box6980_9_gram8_run0_eq : (box6980_9_gram4_right.bind (run row6980Orientation.signs 8 0x90439052935143519251953192315031403154989385915491835183815395434351549853745183534192419531543154214230421054989384918484314031)) = box6980_9_gram8_run0 := by decide +kernel

private def box6980_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram8_run0.bind (run row6980Orientation.signs 8 0x904390529351435192519531923150314031549893859154918351838153954343515498537451835341924195315431))).map Grid.toRows)
private def box6980_9_gram8_run8 : Option (Grid 12) := box6980_9_gram8_run8Rows.map Grid.ofRows
private theorem box6980_9_gram8_run8_eq : (box6980_9_gram8_run0.bind (run row6980Orientation.signs 8 0x904390529351435192519531923150314031549893859154918351838153954343515498537451835341924195315431)) = box6980_9_gram8_run8 := by decide +kernel

private def box6980_9_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram8_run8.bind (run row6980Orientation.signs 8 0x9043905293514351925195319231503140315498938591549183518381539543))).map Grid.toRows)
private def box6980_9_gram8_run16 : Option (Grid 12) := box6980_9_gram8_run16Rows.map Grid.ofRows
private theorem box6980_9_gram8_run16_eq : (box6980_9_gram8_run8.bind (run row6980Orientation.signs 8 0x9043905293514351925195319231503140315498938591549183518381539543)) = box6980_9_gram8_run16 := by decide +kernel

private def box6980_9_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram8_run16.bind (run row6980Orientation.signs 8 0x90439052935143519251953192315031))).map Grid.toRows)
private def box6980_9_gram8_run24 : Option (Grid 12) := box6980_9_gram8_run24Rows.map Grid.ofRows
private theorem box6980_9_gram8_run24_eq : (box6980_9_gram8_run16.bind (run row6980Orientation.signs 8 0x90439052935143519251953192315031)) = box6980_9_gram8_run24 := by decide +kernel

private theorem box6980_9_gram8_run : box6980_9_gram4_right.bind (run row6980Orientation.signs 32 0x90439052935143519251953192315031403154989385915491835183815395434351549853745183534192419531543154214230421054989384918484314031) = box6980_9_gram8_run24 :=
  run_from_eq row6980Orientation.signs 8 24 0x90439052935143519251953192315031403154989385915491835183815395434351549853745183534192419531543154214230421054989384918484314031 box6980_9_gram8_run0_eq (run_from_eq row6980Orientation.signs 8 16 0x904390529351435192519531923150314031549893859154918351838153954343515498537451835341924195315431 box6980_9_gram8_run8_eq (run_from_eq row6980Orientation.signs 8 8 0x9043905293514351925195319231503140315498938591549183518381539543 box6980_9_gram8_run16_eq (box6980_9_gram8_run24_eq)))

def box6980_9_gram8 : Tree 12 := .close 32 0x90439052935143519251953192315031403154989385915491835183815395434351549853745183534192419531543154214230421054989384918484314031
private theorem box6980_9_gram8_checked : box6980_9_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box6980_9_gram8_run (by decide +kernel)

def box6980_9_gram4 : Tree 12 := .split 9 0x817551835371518353715183537151835371 3 4 (68453218315523) box6980_9_gram5 box6980_9_gram8
private theorem box6980_9_gram4_checked : box6980_9_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram4_run box6980_9_gram4_left_eq box6980_9_gram4_right_eq box6980_9_gram5_checked box6980_9_gram8_checked

def box6980_9_gram2 : Tree 12 := .split 0 0x0 3 5 (-126210472078430) box6980_9_gram3 box6980_9_gram4
private theorem box6980_9_gram2_checked : box6980_9_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram2_run box6980_9_gram2_left_eq box6980_9_gram2_right_eq box6980_9_gram3_checked box6980_9_gram4_checked

private def box6980_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_9_gram9_run0 : Option (Grid 12) := box6980_9_gram9_run0Rows.map Grid.ofRows
private theorem box6980_9_gram9_run0_eq : (box6980_9_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_9_gram9_run0 := by decide +kernel

private theorem box6980_9_gram9_run : box6980_9_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_9_gram9_run0 :=
  box6980_9_gram9_run0_eq

def box6980_9_gram9 : Tree 12 := .close 1 0x3041
private theorem box6980_9_gram9_checked : box6980_9_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_9_gram9_run (by decide +kernel)

def box6980_9_gram1 : Tree 12 := .split 9 0x213032102130326121303210326121303210 3 4 (113589029769133) box6980_9_gram2 box6980_9_gram9
theorem box6980_9_gram1_checked : box6980_9_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram1_run box6980_9_gram1_left_eq box6980_9_gram1_right_eq box6980_9_gram2_checked box6980_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
