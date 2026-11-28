module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

/-! # Gram checks for row 27785 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram12_left.bind (run row27785Orientation.signs 21 0xb193a04390439541a095b38443909143904340519541503153414390a15454a391439043504354314031))).map Grid.toRows)
private def box27785_9_gram13_run0 : Option (Grid 12) := box27785_9_gram13_run0Rows.map Grid.ofRows
private theorem box27785_9_gram13_run0_eq : (box27785_9_gram12_left.bind (run row27785Orientation.signs 21 0xb193a04390439541a095b38443909143904340519541503153414390a15454a391439043504354314031)) = box27785_9_gram13_run0 := by decide +kernel

private theorem box27785_9_gram13_run : box27785_9_gram12_left.bind (run row27785Orientation.signs 21 0xb193a04390439541a095b38443909143904340519541503153414390a15454a391439043504354314031) = box27785_9_gram13_run0 :=
  box27785_9_gram13_run0_eq

private def box27785_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram13_run0 0 0 4 8 (-86964434156857) false).map Grid.toRows)
private def box27785_9_gram13_left : Option (Grid 12) := box27785_9_gram13_leftRows.map Grid.ofRows
private theorem box27785_9_gram13_left_eq : splitChild? row27785Orientation.signs box27785_9_gram13_run0 0 0 4 8 (-86964434156857) false = box27785_9_gram13_left := by decide +kernel

private def box27785_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram13_run0 0 0 4 8 (-86964434156857) true).map Grid.toRows)
private def box27785_9_gram13_right : Option (Grid 12) := box27785_9_gram13_rightRows.map Grid.ofRows
private theorem box27785_9_gram13_right_eq : splitChild? row27785Orientation.signs box27785_9_gram13_run0 0 0 4 8 (-86964434156857) true = box27785_9_gram13_right := by decide +kernel

private def box27785_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram13_left.bind (run row27785Orientation.signs 1 0x85a4))).map Grid.toRows)
private def box27785_9_gram14_run0 : Option (Grid 12) := box27785_9_gram14_run0Rows.map Grid.ofRows
private theorem box27785_9_gram14_run0_eq : (box27785_9_gram13_left.bind (run row27785Orientation.signs 1 0x85a4)) = box27785_9_gram14_run0 := by decide +kernel

private theorem box27785_9_gram14_run : box27785_9_gram13_left.bind (run row27785Orientation.signs 1 0x85a4) = box27785_9_gram14_run0 :=
  box27785_9_gram14_run0_eq

private def box27785_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram14_run0 0 0 3 4 (69778332317677) false).map Grid.toRows)
private def box27785_9_gram14_left : Option (Grid 12) := box27785_9_gram14_leftRows.map Grid.ofRows
private theorem box27785_9_gram14_left_eq : splitChild? row27785Orientation.signs box27785_9_gram14_run0 0 0 3 4 (69778332317677) false = box27785_9_gram14_left := by decide +kernel

private def box27785_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram14_run0 0 0 3 4 (69778332317677) true).map Grid.toRows)
private def box27785_9_gram14_right : Option (Grid 12) := box27785_9_gram14_rightRows.map Grid.ofRows
private theorem box27785_9_gram14_right_eq : splitChild? row27785Orientation.signs box27785_9_gram14_run0 0 0 3 4 (69778332317677) true = box27785_9_gram14_right := by decide +kernel

private def box27785_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram14_left.bind (run row27785Orientation.signs 7 0xa084a05440935483854380435431))).map Grid.toRows)
private def box27785_9_gram15_run0 : Option (Grid 12) := box27785_9_gram15_run0Rows.map Grid.ofRows
private theorem box27785_9_gram15_run0_eq : (box27785_9_gram14_left.bind (run row27785Orientation.signs 7 0xa084a05440935483854380435431)) = box27785_9_gram15_run0 := by decide +kernel

private theorem box27785_9_gram15_run : box27785_9_gram14_left.bind (run row27785Orientation.signs 7 0xa084a05440935483854380435431) = box27785_9_gram15_run0 :=
  box27785_9_gram15_run0_eq

def box27785_9_gram15 : Tree 12 := .close 7 0xa084a05440935483854380435431
private theorem box27785_9_gram15_checked : box27785_9_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram15_run (by decide +kernel)

private def box27785_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram14_right.bind (run row27785Orientation.signs 9 0xa09585a454a39541a940b384a38491434031))).map Grid.toRows)
private def box27785_9_gram16_run0 : Option (Grid 12) := box27785_9_gram16_run0Rows.map Grid.ofRows
private theorem box27785_9_gram16_run0_eq : (box27785_9_gram14_right.bind (run row27785Orientation.signs 9 0xa09585a454a39541a940b384a38491434031)) = box27785_9_gram16_run0 := by decide +kernel

private theorem box27785_9_gram16_run : box27785_9_gram14_right.bind (run row27785Orientation.signs 9 0xa09585a454a39541a940b384a38491434031) = box27785_9_gram16_run0 :=
  box27785_9_gram16_run0_eq

private def box27785_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram16_run0 0 0 4 8 (-97572272039348) false).map Grid.toRows)
private def box27785_9_gram16_left : Option (Grid 12) := box27785_9_gram16_leftRows.map Grid.ofRows
private theorem box27785_9_gram16_left_eq : splitChild? row27785Orientation.signs box27785_9_gram16_run0 0 0 4 8 (-97572272039348) false = box27785_9_gram16_left := by decide +kernel

private def box27785_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram16_run0 0 0 4 8 (-97572272039348) true).map Grid.toRows)
private def box27785_9_gram16_right : Option (Grid 12) := box27785_9_gram16_rightRows.map Grid.ofRows
private theorem box27785_9_gram16_right_eq : splitChild? row27785Orientation.signs box27785_9_gram16_run0 0 0 4 8 (-97572272039348) true = box27785_9_gram16_right := by decide +kernel

private def box27785_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram16_left.bind (run row27785Orientation.signs 28 0xb576762121808270b7a86175b5838053854380435043534185a475a471a480a470a4a15454a3ba93a04361a5a68585a4a784b384a384a940))).map Grid.toRows)
private def box27785_9_gram17_run0 : Option (Grid 12) := box27785_9_gram17_run0Rows.map Grid.ofRows
private theorem box27785_9_gram17_run0_eq : (box27785_9_gram16_left.bind (run row27785Orientation.signs 28 0xb576762121808270b7a86175b5838053854380435043534185a475a471a480a470a4a15454a3ba93a04361a5a68585a4a784b384a384a940)) = box27785_9_gram17_run0 := by decide +kernel

private theorem box27785_9_gram17_run : box27785_9_gram16_left.bind (run row27785Orientation.signs 28 0xb576762121808270b7a86175b5838053854380435043534185a475a471a480a470a4a15454a3ba93a04361a5a68585a4a784b384a384a940) = box27785_9_gram17_run0 :=
  box27785_9_gram17_run0_eq

def box27785_9_gram17 : Tree 12 := .close 28 0xb576762121808270b7a86175b5838053854380435043534185a475a471a480a470a4a15454a3ba93a04361a5a68585a4a784b384a384a940
private theorem box27785_9_gram17_checked : box27785_9_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram17_run (by decide +kernel)

private def box27785_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram16_right.bind (run row27785Orientation.signs 26 0xb57675a4b5939583548398435341762121808270984054a861a5a68585a471a480a470a4a784a184a084a1545483854381438043))).map Grid.toRows)
private def box27785_9_gram18_run0 : Option (Grid 12) := box27785_9_gram18_run0Rows.map Grid.ofRows
private theorem box27785_9_gram18_run0_eq : (box27785_9_gram16_right.bind (run row27785Orientation.signs 26 0xb57675a4b5939583548398435341762121808270984054a861a5a68585a471a480a470a4a784a184a084a1545483854381438043)) = box27785_9_gram18_run0 := by decide +kernel

private theorem box27785_9_gram18_run : box27785_9_gram16_right.bind (run row27785Orientation.signs 26 0xb57675a4b5939583548398435341762121808270984054a861a5a68585a471a480a470a4a784a184a084a1545483854381438043) = box27785_9_gram18_run0 :=
  box27785_9_gram18_run0_eq

def box27785_9_gram18 : Tree 12 := .close 26 0xb57675a4b5939583548398435341762121808270984054a861a5a68585a471a480a470a4a784a184a084a1545483854381438043
private theorem box27785_9_gram18_checked : box27785_9_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram18_run (by decide +kernel)

def box27785_9_gram16 : Tree 12 := .split 9 0xa09585a454a39541a940b384a38491434031 4 8 (-97572272039348) box27785_9_gram17 box27785_9_gram18
private theorem box27785_9_gram16_checked : box27785_9_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram16_run box27785_9_gram16_left_eq box27785_9_gram16_right_eq box27785_9_gram17_checked box27785_9_gram18_checked

def box27785_9_gram14 : Tree 12 := .split 1 0x85a4 3 4 (69778332317677) box27785_9_gram15 box27785_9_gram16
private theorem box27785_9_gram14_checked : box27785_9_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram14_run box27785_9_gram14_left_eq box27785_9_gram14_right_eq box27785_9_gram15_checked box27785_9_gram16_checked

private def box27785_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram13_right.bind (run row27785Orientation.signs 32 0x827121808271218082712180827121808271218082712180827121808193827121808270984071a470a4a1848193809398539840a09585a4a784b184a0848043a940))).map Grid.toRows)
private def box27785_9_gram19_run0 : Option (Grid 12) := box27785_9_gram19_run0Rows.map Grid.ofRows
private theorem box27785_9_gram19_run0_eq : (box27785_9_gram13_right.bind (run row27785Orientation.signs 32 0x827121808271218082712180827121808271218082712180827121808193827121808270984071a470a4a1848193809398539840a09585a4a784b184a0848043a940)) = box27785_9_gram19_run0 := by decide +kernel

private def box27785_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram19_run0.bind (run row27785Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27785_9_gram19_run32 : Option (Grid 12) := box27785_9_gram19_run32Rows.map Grid.ofRows
private theorem box27785_9_gram19_run32_eq : (box27785_9_gram19_run0.bind (run row27785Orientation.signs 1 0x8271)) = box27785_9_gram19_run32 := by decide +kernel

private theorem box27785_9_gram19_run : box27785_9_gram13_right.bind (run row27785Orientation.signs 33 0x827121808271218082712180827121808271218082712180827121808193827121808270984071a470a4a1848193809398539840a09585a4a784b184a0848043a940) = box27785_9_gram19_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0x827121808271218082712180827121808271218082712180827121808193827121808270984071a470a4a1848193809398539840a09585a4a784b184a0848043a940 box27785_9_gram19_run0_eq (box27785_9_gram19_run32_eq)

private def box27785_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram19_run32 0 0 3 4 (69778332317677) false).map Grid.toRows)
private def box27785_9_gram19_left : Option (Grid 12) := box27785_9_gram19_leftRows.map Grid.ofRows
private theorem box27785_9_gram19_left_eq : splitChild? row27785Orientation.signs box27785_9_gram19_run32 0 0 3 4 (69778332317677) false = box27785_9_gram19_left := by decide +kernel

private def box27785_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram19_run32 0 0 3 4 (69778332317677) true).map Grid.toRows)
private def box27785_9_gram19_right : Option (Grid 12) := box27785_9_gram19_rightRows.map Grid.ofRows
private theorem box27785_9_gram19_right_eq : splitChild? row27785Orientation.signs box27785_9_gram19_run32 0 0 3 4 (69778332317677) true = box27785_9_gram19_right := by decide +kernel

private def box27785_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram19_left.bind (run row27785Orientation.signs 7 0xa084a05440935483854380435431))).map Grid.toRows)
private def box27785_9_gram20_run0 : Option (Grid 12) := box27785_9_gram20_run0Rows.map Grid.ofRows
private theorem box27785_9_gram20_run0_eq : (box27785_9_gram19_left.bind (run row27785Orientation.signs 7 0xa084a05440935483854380435431)) = box27785_9_gram20_run0 := by decide +kernel

private theorem box27785_9_gram20_run : box27785_9_gram19_left.bind (run row27785Orientation.signs 7 0xa084a05440935483854380435431) = box27785_9_gram20_run0 :=
  box27785_9_gram20_run0_eq

def box27785_9_gram20 : Tree 12 := .close 7 0xa084a05440935483854380435431
private theorem box27785_9_gram20_checked : box27785_9_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram20_run (by decide +kernel)

private def box27785_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram19_right.bind (run row27785Orientation.signs 32 0x53b995b8b398b576b3757584b59398538543b562b281827152717351954153417621218052b6b276617585a475a471a47584a15454a3b593b193b281827195417621218061a5b384a384a184819398438543914380438271534140312180))).map Grid.toRows)
private def box27785_9_gram21_run0 : Option (Grid 12) := box27785_9_gram21_run0Rows.map Grid.ofRows
private theorem box27785_9_gram21_run0_eq : (box27785_9_gram19_right.bind (run row27785Orientation.signs 32 0x53b995b8b398b576b3757584b59398538543b562b281827152717351954153417621218052b6b276617585a475a471a47584a15454a3b593b193b281827195417621218061a5b384a384a184819398438543914380438271534140312180)) = box27785_9_gram21_run0 := by decide +kernel

private def box27785_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram21_run0.bind (run row27785Orientation.signs 15 0x53b995b8b398b576b3757584b59398538543b562b2818271527173519541))).map Grid.toRows)
private def box27785_9_gram21_run32 : Option (Grid 12) := box27785_9_gram21_run32Rows.map Grid.ofRows
private theorem box27785_9_gram21_run32_eq : (box27785_9_gram21_run0.bind (run row27785Orientation.signs 15 0x53b995b8b398b576b3757584b59398538543b562b2818271527173519541)) = box27785_9_gram21_run32 := by decide +kernel

private theorem box27785_9_gram21_run : box27785_9_gram19_right.bind (run row27785Orientation.signs 47 0x53b995b8b398b576b3757584b59398538543b562b281827152717351954153417621218052b6b276617585a475a471a47584a15454a3b593b193b281827195417621218061a5b384a384a184819398438543914380438271534140312180) = box27785_9_gram21_run32 :=
  run_from_eq row27785Orientation.signs 32 15 0x53b995b8b398b576b3757584b59398538543b562b281827152717351954153417621218052b6b276617585a475a471a47584a15454a3b593b193b281827195417621218061a5b384a384a184819398438543914380438271534140312180 box27785_9_gram21_run0_eq (box27785_9_gram21_run32_eq)

def box27785_9_gram21 : Tree 12 := .close 47 0x53b995b8b398b576b3757584b59398538543b562b281827152717351954153417621218052b6b276617585a475a471a47584a15454a3b593b193b281827195417621218061a5b384a384a184819398438543914380438271534140312180
private theorem box27785_9_gram21_checked : box27785_9_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram21_run (by decide +kernel)

def box27785_9_gram19 : Tree 12 := .split 33 0x827121808271218082712180827121808271218082712180827121808193827121808270984071a470a4a1848193809398539840a09585a4a784b184a0848043a940 3 4 (69778332317677) box27785_9_gram20 box27785_9_gram21
private theorem box27785_9_gram19_checked : box27785_9_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram19_run box27785_9_gram19_left_eq box27785_9_gram19_right_eq box27785_9_gram20_checked box27785_9_gram21_checked

def box27785_9_gram13 : Tree 12 := .split 21 0xb193a04390439541a095b38443909143904340519541503153414390a15454a391439043504354314031 4 8 (-86964434156857) box27785_9_gram14 box27785_9_gram19
theorem box27785_9_gram13_checked : box27785_9_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram13_run box27785_9_gram13_left_eq box27785_9_gram13_right_eq box27785_9_gram14_checked box27785_9_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
