module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

/-! # Gram checks for row 6980 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram27_right.bind (run row6980Orientation.signs 7 0x5486b06264818431403165216430))).map Grid.toRows)
private def box6980_13_gram65_run0 : Option (Grid 12) := box6980_13_gram65_run0Rows.map Grid.ofRows
private theorem box6980_13_gram65_run0_eq : (box6980_13_gram27_right.bind (run row6980Orientation.signs 7 0x5486b06264818431403165216430)) = box6980_13_gram65_run0 := by decide +kernel

private theorem box6980_13_gram65_run : box6980_13_gram27_right.bind (run row6980Orientation.signs 7 0x5486b06264818431403165216430) = box6980_13_gram65_run0 :=
  box6980_13_gram65_run0_eq

private def box6980_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram65_run0 0 0 3 5 (-101708796626916) false).map Grid.toRows)
private def box6980_13_gram65_left : Option (Grid 12) := box6980_13_gram65_leftRows.map Grid.ofRows
private theorem box6980_13_gram65_left_eq : splitChild? row6980Orientation.signs box6980_13_gram65_run0 0 0 3 5 (-101708796626916) false = box6980_13_gram65_left := by decide +kernel

private def box6980_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram65_run0 0 0 3 5 (-101708796626916) true).map Grid.toRows)
private def box6980_13_gram65_right : Option (Grid 12) := box6980_13_gram65_rightRows.map Grid.ofRows
private theorem box6980_13_gram65_right_eq : splitChild? row6980Orientation.signs box6980_13_gram65_run0 0 0 3 5 (-101708796626916) true = box6980_13_gram65_right := by decide +kernel

private def box6980_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram65_left.bind (run row6980Orientation.signs 8 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431b4707430b5869386b186b0869685816560838673516370638753765361536531))).map Grid.toRows)
private def box6980_13_gram66_run0 : Option (Grid 12) := box6980_13_gram66_run0Rows.map Grid.ofRows
private theorem box6980_13_gram66_run0_eq : (box6980_13_gram65_left.bind (run row6980Orientation.signs 8 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431b4707430b5869386b186b0869685816560838673516370638753765361536531)) = box6980_13_gram66_run0 := by decide +kernel

private def box6980_13_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram66_run0.bind (run row6980Orientation.signs 8 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431b4707430b5869386b186b08696858165))).map Grid.toRows)
private def box6980_13_gram66_run8 : Option (Grid 12) := box6980_13_gram66_run8Rows.map Grid.ofRows
private theorem box6980_13_gram66_run8_eq : (box6980_13_gram66_run0.bind (run row6980Orientation.signs 8 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431b4707430b5869386b186b08696858165)) = box6980_13_gram66_run8 := by decide +kernel

private def box6980_13_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram66_run8.bind (run row6980Orientation.signs 8 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431))).map Grid.toRows)
private def box6980_13_gram66_run16 : Option (Grid 12) := box6980_13_gram66_run16Rows.map Grid.ofRows
private theorem box6980_13_gram66_run16_eq : (box6980_13_gram66_run8.bind (run row6980Orientation.signs 8 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431)) = box6980_13_gram66_run16 := by decide +kernel

private def box6980_13_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram66_run16.bind (run row6980Orientation.signs 8 0x91b696856185b165b1949584918495646583918386736473875376538153))).map Grid.toRows)
private def box6980_13_gram66_run24 : Option (Grid 12) := box6980_13_gram66_run24Rows.map Grid.ofRows
private theorem box6980_13_gram66_run24_eq : (box6980_13_gram66_run16.bind (run row6980Orientation.signs 8 0x91b696856185b165b1949584918495646583918386736473875376538153)) = box6980_13_gram66_run24 := by decide +kernel

private def box6980_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram66_run24.bind (run row6980Orientation.signs 7 0x91b696856185b165b19495849184))).map Grid.toRows)
private def box6980_13_gram66_run32 : Option (Grid 12) := box6980_13_gram66_run32Rows.map Grid.ofRows
private theorem box6980_13_gram66_run32_eq : (box6980_13_gram66_run24.bind (run row6980Orientation.signs 7 0x91b696856185b165b19495849184)) = box6980_13_gram66_run32 := by decide +kernel

private theorem box6980_13_gram66_run : box6980_13_gram65_left.bind (run row6980Orientation.signs 39 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431b4707430b5869386b186b0869685816560838673516370638753765361536531) = box6980_13_gram66_run32 :=
  run_from_eq row6980Orientation.signs 8 31 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431b4707430b5869386b186b0869685816560838673516370638753765361536531 box6980_13_gram66_run0_eq (run_from_eq row6980Orientation.signs 8 23 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431b4707430b5869386b186b08696858165 box6980_13_gram66_run8_eq (run_from_eq row6980Orientation.signs 8 15 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431 box6980_13_gram66_run16_eq (run_from_eq row6980Orientation.signs 8 7 0x91b696856185b165b1949584918495646583918386736473875376538153 box6980_13_gram66_run24_eq (box6980_13_gram66_run32_eq))))

def box6980_13_gram66 : Tree 12 := .close 39 0x91b696856185b165b19495849184956465839183867364738753765381536153b562547153616451653184315431b4707430b5869386b186b0869685816560838673516370638753765361536531
private theorem box6980_13_gram66_checked : box6980_13_gram66.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram66_run (by decide +kernel)

private def box6980_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram65_right.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384a574a17472518431827021707430608386735473706387537653815361535431))).map Grid.toRows)
private def box6980_13_gram67_run0 : Option (Grid 12) := box6980_13_gram67_run0Rows.map Grid.ofRows
private theorem box6980_13_gram67_run0_eq : (box6980_13_gram65_right.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384a574a17472518431827021707430608386735473706387537653815361535431)) = box6980_13_gram67_run0 := by decide +kernel

private def box6980_13_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram67_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384a574a174725184318270217074306083))).map Grid.toRows)
private def box6980_13_gram67_run8 : Option (Grid 12) := box6980_13_gram67_run8Rows.map Grid.ofRows
private theorem box6980_13_gram67_run8_eq : (box6980_13_gram67_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384a574a174725184318270217074306083)) = box6980_13_gram67_run8 := by decide +kernel

private def box6980_13_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram67_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384))).map Grid.toRows)
private def box6980_13_gram67_run16 : Option (Grid 12) := box6980_13_gram67_run16Rows.map Grid.ofRows
private theorem box6980_13_gram67_run16_eq : (box6980_13_gram67_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384)) = box6980_13_gram67_run16 := by decide +kernel

private def box6980_13_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram67_run16.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a6516451))).map Grid.toRows)
private def box6980_13_gram67_run24 : Option (Grid 12) := box6980_13_gram67_run24Rows.map Grid.ofRows
private theorem box6980_13_gram67_run24_eq : (box6980_13_gram67_run16.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a6516451)) = box6980_13_gram67_run24 := by decide +kernel

private def box6980_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram67_run24.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab47697859385))).map Grid.toRows)
private def box6980_13_gram67_run32 : Option (Grid 12) := box6980_13_gram67_run32Rows.map Grid.ofRows
private theorem box6980_13_gram67_run32_eq : (box6980_13_gram67_run24.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab47697859385)) = box6980_13_gram67_run32 := by decide +kernel

private def box6980_13_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram67_run32.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385))).map Grid.toRows)
private def box6980_13_gram67_run40 : Option (Grid 12) := box6980_13_gram67_run40Rows.map Grid.ofRows
private theorem box6980_13_gram67_run40_eq : (box6980_13_gram67_run32.bind (run row6980Orientation.signs 8 0x21b6b265b1949143b561b598b4769385)) = box6980_13_gram67_run40 := by decide +kernel

private theorem box6980_13_gram67_run : box6980_13_gram65_right.bind (run row6980Orientation.signs 48 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384a574a17472518431827021707430608386735473706387537653815361535431) = box6980_13_gram67_run40 :=
  run_from_eq row6980Orientation.signs 8 40 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384a574a17472518431827021707430608386735473706387537653815361535431 box6980_13_gram67_run0_eq (run_from_eq row6980Orientation.signs 8 32 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384a574a174725184318270217074306083 box6980_13_gram67_run8_eq (run_from_eq row6980Orientation.signs 8 24 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384 box6980_13_gram67_run16_eq (run_from_eq row6980Orientation.signs 8 16 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a6516451 box6980_13_gram67_run24_eq (run_from_eq row6980Orientation.signs 8 8 0x21b6b265b1949143b561b598b4769385b19495439143917264bab47697859385 box6980_13_gram67_run32_eq (box6980_13_gram67_run40_eq)))))

def box6980_13_gram67 : Tree 12 := .close 48 0x21b6b265b1949143b561b598b4769385b19495439143917264bab476978593859285954364ba549893859543a65164516521b470217093859543b062b2869384a574a17472518431827021707430608386735473706387537653815361535431
private theorem box6980_13_gram67_checked : box6980_13_gram67.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram67_run (by decide +kernel)

def box6980_13_gram65 : Tree 12 := .split 7 0x5486b06264818431403165216430 3 5 (-101708796626916) box6980_13_gram66 box6980_13_gram67
theorem box6980_13_gram65_checked : box6980_13_gram65.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram65_run box6980_13_gram65_left_eq box6980_13_gram65_right_eq box6980_13_gram66_checked box6980_13_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
