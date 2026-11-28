module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box13.Bounds

/-! # Gram checks for row 26076 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26076_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram6_left.bind (run row26076Orientation.signs 1 0x9130))).map Grid.toRows)
private def box26076_13_gram7_run0 : Option (Grid 12) := box26076_13_gram7_run0Rows.map Grid.ofRows
private theorem box26076_13_gram7_run0_eq : (box26076_13_gram6_left.bind (run row26076Orientation.signs 1 0x9130)) = box26076_13_gram7_run0 := by decide +kernel

private theorem box26076_13_gram7_run : box26076_13_gram6_left.bind (run row26076Orientation.signs 1 0x9130) = box26076_13_gram7_run0 :=
  box26076_13_gram7_run0_eq

private def box26076_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_13_gram7_run0 0 0 0 7 (194837789141485) false).map Grid.toRows)
private def box26076_13_gram7_left : Option (Grid 12) := box26076_13_gram7_leftRows.map Grid.ofRows
private theorem box26076_13_gram7_left_eq : splitChild? row26076Orientation.signs box26076_13_gram7_run0 0 0 0 7 (194837789141485) false = box26076_13_gram7_left := by decide +kernel

private def box26076_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_13_gram7_run0 0 0 0 7 (194837789141485) true).map Grid.toRows)
private def box26076_13_gram7_right : Option (Grid 12) := box26076_13_gram7_rightRows.map Grid.ofRows
private theorem box26076_13_gram7_right_eq : splitChild? row26076Orientation.signs box26076_13_gram7_run0 0 0 0 7 (194837789141485) true = box26076_13_gram7_right := by decide +kernel

private def box26076_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram7_left.bind (run row26076Orientation.signs 32 0x76216120619760926072762161209280218061976097927660728271762161206197607281327621612032106197a072607276216120a2976194647260727490a974978376924281408182718490928032802180983081309173807382717130))).map Grid.toRows)
private def box26076_13_gram8_run0 : Option (Grid 12) := box26076_13_gram8_run0Rows.map Grid.ofRows
private theorem box26076_13_gram8_run0_eq : (box26076_13_gram7_left.bind (run row26076Orientation.signs 32 0x76216120619760926072762161209280218061976097927660728271762161206197607281327621612032106197a072607276216120a2976194647260727490a974978376924281408182718490928032802180983081309173807382717130)) = box26076_13_gram8_run0 := by decide +kernel

private def box26076_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram8_run0.bind (run row26076Orientation.signs 16 0x7621612061976092607276216120928021806197609792766072827176216120))).map Grid.toRows)
private def box26076_13_gram8_run32 : Option (Grid 12) := box26076_13_gram8_run32Rows.map Grid.ofRows
private theorem box26076_13_gram8_run32_eq : (box26076_13_gram8_run0.bind (run row26076Orientation.signs 16 0x7621612061976092607276216120928021806197609792766072827176216120)) = box26076_13_gram8_run32 := by decide +kernel

private theorem box26076_13_gram8_run : box26076_13_gram7_left.bind (run row26076Orientation.signs 48 0x76216120619760926072762161209280218061976097927660728271762161206197607281327621612032106197a072607276216120a2976194647260727490a974978376924281408182718490928032802180983081309173807382717130) = box26076_13_gram8_run32 :=
  run_from_eq row26076Orientation.signs 32 16 0x76216120619760926072762161209280218061976097927660728271762161206197607281327621612032106197a072607276216120a2976194647260727490a974978376924281408182718490928032802180983081309173807382717130 box26076_13_gram8_run0_eq (box26076_13_gram8_run32_eq)

private def box26076_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_13_gram8_run32 0 0 0 9 (44474261025825) false).map Grid.toRows)
private def box26076_13_gram8_left : Option (Grid 12) := box26076_13_gram8_leftRows.map Grid.ofRows
private theorem box26076_13_gram8_left_eq : splitChild? row26076Orientation.signs box26076_13_gram8_run32 0 0 0 9 (44474261025825) false = box26076_13_gram8_left := by decide +kernel

private def box26076_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_13_gram8_run32 0 0 0 9 (44474261025825) true).map Grid.toRows)
private def box26076_13_gram8_right : Option (Grid 12) := box26076_13_gram8_rightRows.map Grid.ofRows
private theorem box26076_13_gram8_right_eq : splitChild? row26076Orientation.signs box26076_13_gram8_run32 0 0 0 9 (44474261025825) true = box26076_13_gram8_right := by decide +kernel

private def box26076_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram8_left.bind (run row26076Orientation.signs 3 0x769097609730))).map Grid.toRows)
private def box26076_13_gram9_run0 : Option (Grid 12) := box26076_13_gram9_run0Rows.map Grid.ofRows
private theorem box26076_13_gram9_run0_eq : (box26076_13_gram8_left.bind (run row26076Orientation.signs 3 0x769097609730)) = box26076_13_gram9_run0 := by decide +kernel

private theorem box26076_13_gram9_run : box26076_13_gram8_left.bind (run row26076Orientation.signs 3 0x769097609730) = box26076_13_gram9_run0 :=
  box26076_13_gram9_run0_eq

def box26076_13_gram9 : Tree 12 := .close 3 0x769097609730
private theorem box26076_13_gram9_checked : box26076_13_gram9.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box26076_13_gram9_run (by decide +kernel)

private def box26076_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram8_right.bind (run row26076Orientation.signs 32 0x6197a09760727621a9406197a0977621a940a097a94061206197a09760727621a9406197a09795417621a94061206197a097607254a1408176218490a94061206197a097a194978360724081849098309130))).map Grid.toRows)
private def box26076_13_gram10_run0 : Option (Grid 12) := box26076_13_gram10_run0Rows.map Grid.ofRows
private theorem box26076_13_gram10_run0_eq : (box26076_13_gram8_right.bind (run row26076Orientation.signs 32 0x6197a09760727621a9406197a0977621a940a097a94061206197a09760727621a9406197a09795417621a94061206197a097607254a1408176218490a94061206197a097a194978360724081849098309130)) = box26076_13_gram10_run0 := by decide +kernel

private def box26076_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram10_run0.bind (run row26076Orientation.signs 9 0x6197a09760727621a9406197a0977621a940))).map Grid.toRows)
private def box26076_13_gram10_run32 : Option (Grid 12) := box26076_13_gram10_run32Rows.map Grid.ofRows
private theorem box26076_13_gram10_run32_eq : (box26076_13_gram10_run0.bind (run row26076Orientation.signs 9 0x6197a09760727621a9406197a0977621a940)) = box26076_13_gram10_run32 := by decide +kernel

private theorem box26076_13_gram10_run : box26076_13_gram8_right.bind (run row26076Orientation.signs 41 0x6197a09760727621a9406197a0977621a940a097a94061206197a09760727621a9406197a09795417621a94061206197a097607254a1408176218490a94061206197a097a194978360724081849098309130) = box26076_13_gram10_run32 :=
  run_from_eq row26076Orientation.signs 32 9 0x6197a09760727621a9406197a0977621a940a097a94061206197a09760727621a9406197a09795417621a94061206197a097607254a1408176218490a94061206197a097a194978360724081849098309130 box26076_13_gram10_run0_eq (box26076_13_gram10_run32_eq)

private def box26076_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_13_gram10_run32 0 0 0 7 (187407254887508) false).map Grid.toRows)
private def box26076_13_gram10_left : Option (Grid 12) := box26076_13_gram10_leftRows.map Grid.ofRows
private theorem box26076_13_gram10_left_eq : splitChild? row26076Orientation.signs box26076_13_gram10_run32 0 0 0 7 (187407254887508) false = box26076_13_gram10_left := by decide +kernel

private def box26076_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_13_gram10_run32 0 0 0 7 (187407254887508) true).map Grid.toRows)
private def box26076_13_gram10_right : Option (Grid 12) := box26076_13_gram10_rightRows.map Grid.ofRows
private theorem box26076_13_gram10_right_eq : splitChild? row26076Orientation.signs box26076_13_gram10_run32 0 0 0 7 (187407254887508) true = box26076_13_gram10_right := by decide +kernel

private def box26076_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram10_left.bind (run row26076Orientation.signs 32 0xb182b15282715271b26152612180617075a995b865b86197b296b986b9769276b1a58193978398739173ba636372607286218521632176903280218061709760a94098308130521050a9b398a6976197a0976097a187b986b976807360728132827152718621762132706170a940a84097307130))).map Grid.toRows)
private def box26076_13_gram11_run0 : Option (Grid 12) := box26076_13_gram11_run0Rows.map Grid.ofRows
private theorem box26076_13_gram11_run0_eq : (box26076_13_gram10_left.bind (run row26076Orientation.signs 32 0xb182b15282715271b26152612180617075a995b865b86197b296b986b9769276b1a58193978398739173ba636372607286218521632176903280218061709760a94098308130521050a9b398a6976197a0976097a187b986b976807360728132827152718621762132706170a940a84097307130)) = box26076_13_gram11_run0 := by decide +kernel

private def box26076_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram11_run0.bind (run row26076Orientation.signs 26 0xb182b15282715271b26152612180617075a995b865b86197b296b986b9769276b1a58193978398739173ba636372607286218521))).map Grid.toRows)
private def box26076_13_gram11_run32 : Option (Grid 12) := box26076_13_gram11_run32Rows.map Grid.ofRows
private theorem box26076_13_gram11_run32_eq : (box26076_13_gram11_run0.bind (run row26076Orientation.signs 26 0xb182b15282715271b26152612180617075a995b865b86197b296b986b9769276b1a58193978398739173ba636372607286218521)) = box26076_13_gram11_run32 := by decide +kernel

private theorem box26076_13_gram11_run : box26076_13_gram10_left.bind (run row26076Orientation.signs 58 0xb182b15282715271b26152612180617075a995b865b86197b296b986b9769276b1a58193978398739173ba636372607286218521632176903280218061709760a94098308130521050a9b398a6976197a0976097a187b986b976807360728132827152718621762132706170a940a84097307130) = box26076_13_gram11_run32 :=
  run_from_eq row26076Orientation.signs 32 26 0xb182b15282715271b26152612180617075a995b865b86197b296b986b9769276b1a58193978398739173ba636372607286218521632176903280218061709760a94098308130521050a9b398a6976197a0976097a187b986b976807360728132827152718621762132706170a940a84097307130 box26076_13_gram11_run0_eq (box26076_13_gram11_run32_eq)

def box26076_13_gram11 : Tree 12 := .close 58 0xb182b15282715271b26152612180617075a995b865b86197b296b986b9769276b1a58193978398739173ba636372607286218521632176903280218061709760a94098308130521050a9b398a6976197a0976097a187b986b976807360728132827152718621762132706170a940a84097307130
private theorem box26076_13_gram11_checked : box26076_13_gram11.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box26076_13_gram11_run (by decide +kernel)

private def box26076_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram10_right.bind (run row26076Orientation.signs 8 0x70937092976092766072762161707130))).map Grid.toRows)
private def box26076_13_gram12_run0 : Option (Grid 12) := box26076_13_gram12_run0Rows.map Grid.ofRows
private theorem box26076_13_gram12_run0_eq : (box26076_13_gram10_right.bind (run row26076Orientation.signs 8 0x70937092976092766072762161707130)) = box26076_13_gram12_run0 := by decide +kernel

private theorem box26076_13_gram12_run : box26076_13_gram10_right.bind (run row26076Orientation.signs 8 0x70937092976092766072762161707130) = box26076_13_gram12_run0 :=
  box26076_13_gram12_run0_eq

def box26076_13_gram12 : Tree 12 := .close 8 0x70937092976092766072762161707130
private theorem box26076_13_gram12_checked : box26076_13_gram12.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box26076_13_gram12_run (by decide +kernel)

def box26076_13_gram10 : Tree 12 := .split 41 0x6197a09760727621a9406197a0977621a940a097a94061206197a09760727621a9406197a09795417621a94061206197a097607254a1408176218490a94061206197a097a194978360724081849098309130 0 7 (187407254887508) box26076_13_gram11 box26076_13_gram12
private theorem box26076_13_gram10_checked : box26076_13_gram10.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box26076_13_gram10_run box26076_13_gram10_left_eq box26076_13_gram10_right_eq box26076_13_gram11_checked box26076_13_gram12_checked

def box26076_13_gram8 : Tree 12 := .split 48 0x76216120619760926072762161209280218061976097927660728271762161206197607281327621612032106197a072607276216120a2976194647260727490a974978376924281408182718490928032802180983081309173807382717130 0 9 (44474261025825) box26076_13_gram9 box26076_13_gram10
private theorem box26076_13_gram8_checked : box26076_13_gram8.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box26076_13_gram8_run box26076_13_gram8_left_eq box26076_13_gram8_right_eq box26076_13_gram9_checked box26076_13_gram10_checked

private def box26076_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram7_right.bind (run row26076Orientation.signs 13 0x4280927697837692408182718490928021809830817380737130))).map Grid.toRows)
private def box26076_13_gram13_run0 : Option (Grid 12) := box26076_13_gram13_run0Rows.map Grid.ofRows
private theorem box26076_13_gram13_run0_eq : (box26076_13_gram7_right.bind (run row26076Orientation.signs 13 0x4280927697837692408182718490928021809830817380737130)) = box26076_13_gram13_run0 := by decide +kernel

private theorem box26076_13_gram13_run : box26076_13_gram7_right.bind (run row26076Orientation.signs 13 0x4280927697837692408182718490928021809830817380737130) = box26076_13_gram13_run0 :=
  box26076_13_gram13_run0_eq

private def box26076_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_13_gram13_run0 0 0 0 9 (44474261025825) false).map Grid.toRows)
private def box26076_13_gram13_left : Option (Grid 12) := box26076_13_gram13_leftRows.map Grid.ofRows
private theorem box26076_13_gram13_left_eq : splitChild? row26076Orientation.signs box26076_13_gram13_run0 0 0 0 9 (44474261025825) false = box26076_13_gram13_left := by decide +kernel

private def box26076_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_13_gram13_run0 0 0 0 9 (44474261025825) true).map Grid.toRows)
private def box26076_13_gram13_right : Option (Grid 12) := box26076_13_gram13_rightRows.map Grid.ofRows
private theorem box26076_13_gram13_right_eq : splitChild? row26076Orientation.signs box26076_13_gram13_run0 0 0 0 9 (44474261025825) true = box26076_13_gram13_right := by decide +kernel

private def box26076_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram13_left.bind (run row26076Orientation.signs 25 0x4096609264726072428176218490749061209276619460948193978376926492647260724281408184907490928098309130))).map Grid.toRows)
private def box26076_13_gram14_run0 : Option (Grid 12) := box26076_13_gram14_run0Rows.map Grid.ofRows
private theorem box26076_13_gram14_run0_eq : (box26076_13_gram13_left.bind (run row26076Orientation.signs 25 0x4096609264726072428176218490749061209276619460948193978376926492647260724281408184907490928098309130)) = box26076_13_gram14_run0 := by decide +kernel

private theorem box26076_13_gram14_run : box26076_13_gram13_left.bind (run row26076Orientation.signs 25 0x4096609264726072428176218490749061209276619460948193978376926492647260724281408184907490928098309130) = box26076_13_gram14_run0 :=
  box26076_13_gram14_run0_eq

def box26076_13_gram14 : Tree 12 := .close 25 0x4096609264726072428176218490749061209276619460948193978376926492647260724281408184907490928098309130
private theorem box26076_13_gram14_checked : box26076_13_gram14.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box26076_13_gram14_run (by decide +kernel)

private def box26076_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram13_right.bind (run row26076Orientation.signs 32 0x629092606097607276909760609260727621612061976097927660727621612061926072619792767621612061949783649264726072428184907490928098309130))).map Grid.toRows)
private def box26076_13_gram15_run0 : Option (Grid 12) := box26076_13_gram15_run0Rows.map Grid.ofRows
private theorem box26076_13_gram15_run0_eq : (box26076_13_gram13_right.bind (run row26076Orientation.signs 32 0x629092606097607276909760609260727621612061976097927660727621612061926072619792767621612061949783649264726072428184907490928098309130)) = box26076_13_gram15_run0 := by decide +kernel

private def box26076_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_13_gram15_run0.bind (run row26076Orientation.signs 1 0x6290))).map Grid.toRows)
private def box26076_13_gram15_run32 : Option (Grid 12) := box26076_13_gram15_run32Rows.map Grid.ofRows
private theorem box26076_13_gram15_run32_eq : (box26076_13_gram15_run0.bind (run row26076Orientation.signs 1 0x6290)) = box26076_13_gram15_run32 := by decide +kernel

private theorem box26076_13_gram15_run : box26076_13_gram13_right.bind (run row26076Orientation.signs 33 0x629092606097607276909760609260727621612061976097927660727621612061926072619792767621612061949783649264726072428184907490928098309130) = box26076_13_gram15_run32 :=
  run_from_eq row26076Orientation.signs 32 1 0x629092606097607276909760609260727621612061976097927660727621612061926072619792767621612061949783649264726072428184907490928098309130 box26076_13_gram15_run0_eq (box26076_13_gram15_run32_eq)

def box26076_13_gram15 : Tree 12 := .close 33 0x629092606097607276909760609260727621612061976097927660727621612061926072619792767621612061949783649264726072428184907490928098309130
private theorem box26076_13_gram15_checked : box26076_13_gram15.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box26076_13_gram15_run (by decide +kernel)

def box26076_13_gram13 : Tree 12 := .split 13 0x4280927697837692408182718490928021809830817380737130 0 9 (44474261025825) box26076_13_gram14 box26076_13_gram15
private theorem box26076_13_gram13_checked : box26076_13_gram13.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box26076_13_gram13_run box26076_13_gram13_left_eq box26076_13_gram13_right_eq box26076_13_gram14_checked box26076_13_gram15_checked

def box26076_13_gram7 : Tree 12 := .split 1 0x9130 0 7 (194837789141485) box26076_13_gram8 box26076_13_gram13
theorem box26076_13_gram7_checked : box26076_13_gram7.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box26076_13_gram7_run box26076_13_gram7_left_eq box26076_13_gram7_right_eq box26076_13_gram8_checked box26076_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
