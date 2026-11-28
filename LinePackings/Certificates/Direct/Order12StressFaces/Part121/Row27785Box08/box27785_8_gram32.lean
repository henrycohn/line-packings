module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

/-! # Gram checks for row 27785 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram22_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_8_gram32_run0 : Option (Grid 12) := box27785_8_gram32_run0Rows.map Grid.ofRows
private theorem box27785_8_gram32_run0_eq : (box27785_8_gram22_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_8_gram32_run0 := by decide +kernel

private theorem box27785_8_gram32_run : box27785_8_gram22_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_8_gram32_run0 :=
  box27785_8_gram32_run0_eq

private def box27785_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram32_run0 0 0 3 4 (105876798038587) false).map Grid.toRows)
private def box27785_8_gram32_left : Option (Grid 12) := box27785_8_gram32_leftRows.map Grid.ofRows
private theorem box27785_8_gram32_left_eq : splitChild? row27785Orientation.signs box27785_8_gram32_run0 0 0 3 4 (105876798038587) false = box27785_8_gram32_left := by decide +kernel

private def box27785_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram32_run0 0 0 3 4 (105876798038587) true).map Grid.toRows)
private def box27785_8_gram32_right : Option (Grid 12) := box27785_8_gram32_rightRows.map Grid.ofRows
private theorem box27785_8_gram32_right_eq : splitChild? row27785Orientation.signs box27785_8_gram32_run0 0 0 3 4 (105876798038587) true = box27785_8_gram32_right := by decide +kernel

private def box27785_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram32_left.bind (run row27785Orientation.signs 10 0xa0419840a184b193a19391438143804354314031))).map Grid.toRows)
private def box27785_8_gram33_run0 : Option (Grid 12) := box27785_8_gram33_run0Rows.map Grid.ofRows
private theorem box27785_8_gram33_run0_eq : (box27785_8_gram32_left.bind (run row27785Orientation.signs 10 0xa0419840a184b193a19391438143804354314031)) = box27785_8_gram33_run0 := by decide +kernel

private theorem box27785_8_gram33_run : box27785_8_gram32_left.bind (run row27785Orientation.signs 10 0xa0419840a184b193a19391438143804354314031) = box27785_8_gram33_run0 :=
  box27785_8_gram33_run0_eq

private def box27785_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram33_run0 0 0 4 8 (-75788276450884) false).map Grid.toRows)
private def box27785_8_gram33_left : Option (Grid 12) := box27785_8_gram33_leftRows.map Grid.ofRows
private theorem box27785_8_gram33_left_eq : splitChild? row27785Orientation.signs box27785_8_gram33_run0 0 0 4 8 (-75788276450884) false = box27785_8_gram33_left := by decide +kernel

private def box27785_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram33_run0 0 0 4 8 (-75788276450884) true).map Grid.toRows)
private def box27785_8_gram33_right : Option (Grid 12) := box27785_8_gram33_rightRows.map Grid.ofRows
private theorem box27785_8_gram33_right_eq : splitChild? row27785Orientation.signs box27785_8_gram33_run0 0 0 4 8 (-75788276450884) true = box27785_8_gram33_right := by decide +kernel

private def box27785_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram33_left.bind (run row27785Orientation.signs 17 0x827121808270a28775a473a471a470a4a784b384a384b184a184a084819398438043))).map Grid.toRows)
private def box27785_8_gram34_run0 : Option (Grid 12) := box27785_8_gram34_run0Rows.map Grid.ofRows
private theorem box27785_8_gram34_run0_eq : (box27785_8_gram33_left.bind (run row27785Orientation.signs 17 0x827121808270a28775a473a471a470a4a784b384a384b184a184a084819398438043)) = box27785_8_gram34_run0 := by decide +kernel

private theorem box27785_8_gram34_run : box27785_8_gram33_left.bind (run row27785Orientation.signs 17 0x827121808270a28775a473a471a470a4a784b384a384b184a184a084819398438043) = box27785_8_gram34_run0 :=
  box27785_8_gram34_run0_eq

private def box27785_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram34_run0 0 0 3 4 (96026499519465) false).map Grid.toRows)
private def box27785_8_gram34_left : Option (Grid 12) := box27785_8_gram34_leftRows.map Grid.ofRows
private theorem box27785_8_gram34_left_eq : splitChild? row27785Orientation.signs box27785_8_gram34_run0 0 0 3 4 (96026499519465) false = box27785_8_gram34_left := by decide +kernel

private def box27785_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram34_run0 0 0 3 4 (96026499519465) true).map Grid.toRows)
private def box27785_8_gram34_right : Option (Grid 12) := box27785_8_gram34_rightRows.map Grid.ofRows
private theorem box27785_8_gram34_right_eq : splitChild? row27785Orientation.signs box27785_8_gram34_run0 0 0 3 4 (96026499519465) true = box27785_8_gram34_right := by decide +kernel

private def box27785_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram34_left.bind (run row27785Orientation.signs 17 0x21b6617575a454a376b2b781b28182712180b19861a5819398439143804354314031))).map Grid.toRows)
private def box27785_8_gram35_run0 : Option (Grid 12) := box27785_8_gram35_run0Rows.map Grid.ofRows
private theorem box27785_8_gram35_run0_eq : (box27785_8_gram34_left.bind (run row27785Orientation.signs 17 0x21b6617575a454a376b2b781b28182712180b19861a5819398439143804354314031)) = box27785_8_gram35_run0 := by decide +kernel

private theorem box27785_8_gram35_run : box27785_8_gram34_left.bind (run row27785Orientation.signs 17 0x21b6617575a454a376b2b781b28182712180b19861a5819398439143804354314031) = box27785_8_gram35_run0 :=
  box27785_8_gram35_run0_eq

def box27785_8_gram35 : Tree 12 := .close 17 0x21b6617575a454a376b2b781b28182712180b19861a5819398439143804354314031
private theorem box27785_8_gram35_checked : box27785_8_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram35_run (by decide +kernel)

private def box27785_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram34_right.bind (run row27785Orientation.signs 32 0x21b6b2756175b56276527532b571762152b6617552a376b2b56261527532b281b5715341b7a852b675a4ba8454a352a3b193a273b281b5718271ba90b49021803270ba40b39870a4b384a3847384b084b1938193b08398439143a043904380434031))).map Grid.toRows)
private def box27785_8_gram36_run0 : Option (Grid 12) := box27785_8_gram36_run0Rows.map Grid.ofRows
private theorem box27785_8_gram36_run0_eq : (box27785_8_gram34_right.bind (run row27785Orientation.signs 32 0x21b6b2756175b56276527532b571762152b6617552a376b2b56261527532b281b5715341b7a852b675a4ba8454a352a3b193a273b281b5718271ba90b49021803270ba40b39870a4b384a3847384b084b1938193b08398439143a043904380434031)) = box27785_8_gram36_run0 := by decide +kernel

private def box27785_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram36_run0.bind (run row27785Orientation.signs 17 0x21b6b2756175b56276527532b571762152b6617552a376b2b56261527532b281b571))).map Grid.toRows)
private def box27785_8_gram36_run32 : Option (Grid 12) := box27785_8_gram36_run32Rows.map Grid.ofRows
private theorem box27785_8_gram36_run32_eq : (box27785_8_gram36_run0.bind (run row27785Orientation.signs 17 0x21b6b2756175b56276527532b571762152b6617552a376b2b56261527532b281b571)) = box27785_8_gram36_run32 := by decide +kernel

private theorem box27785_8_gram36_run : box27785_8_gram34_right.bind (run row27785Orientation.signs 49 0x21b6b2756175b56276527532b571762152b6617552a376b2b56261527532b281b5715341b7a852b675a4ba8454a352a3b193a273b281b5718271ba90b49021803270ba40b39870a4b384a3847384b084b1938193b08398439143a043904380434031) = box27785_8_gram36_run32 :=
  run_from_eq row27785Orientation.signs 32 17 0x21b6b2756175b56276527532b571762152b6617552a376b2b56261527532b281b5715341b7a852b675a4ba8454a352a3b193a273b281b5718271ba90b49021803270ba40b39870a4b384a3847384b084b1938193b08398439143a043904380434031 box27785_8_gram36_run0_eq (box27785_8_gram36_run32_eq)

def box27785_8_gram36 : Tree 12 := .close 49 0x21b6b2756175b56276527532b571762152b6617552a376b2b56261527532b281b5715341b7a852b675a4ba8454a352a3b193a273b281b5718271ba90b49021803270ba40b39870a4b384a3847384b084b1938193b08398439143a043904380434031
private theorem box27785_8_gram36_checked : box27785_8_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram36_run (by decide +kernel)

def box27785_8_gram34 : Tree 12 := .split 17 0x827121808270a28775a473a471a470a4a784b384a384b184a184a084819398438043 3 4 (96026499519465) box27785_8_gram35 box27785_8_gram36
private theorem box27785_8_gram34_checked : box27785_8_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram34_run box27785_8_gram34_left_eq box27785_8_gram34_right_eq box27785_8_gram35_checked box27785_8_gram36_checked

private def box27785_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram33_right.bind (run row27785Orientation.signs 32 0x50b6b576b07660b4b09470b2b072607276b1b781b4816481b571b2616451862176217521b49052b6b1766175b0626052b5717621752152b6b27661756072b281b571827152717621218075a470a450a454a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043))).map Grid.toRows)
private def box27785_8_gram37_run0 : Option (Grid 12) := box27785_8_gram37_run0Rows.map Grid.ofRows
private theorem box27785_8_gram37_run0_eq : (box27785_8_gram33_right.bind (run row27785Orientation.signs 32 0x50b6b576b07660b4b09470b2b072607276b1b781b4816481b571b2616451862176217521b49052b6b1766175b0626052b5717621752152b6b27661756072b281b571827152717621218075a470a450a454a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043)) = box27785_8_gram37_run0 := by decide +kernel

private def box27785_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram37_run0.bind (run row27785Orientation.signs 27 0x50b6b576b07660b4b09470b2b072607276b1b781b4816481b571b2616451862176217521b49052b6b1766175b0626052b57176217521))).map Grid.toRows)
private def box27785_8_gram37_run32 : Option (Grid 12) := box27785_8_gram37_run32Rows.map Grid.ofRows
private theorem box27785_8_gram37_run32_eq : (box27785_8_gram37_run0.bind (run row27785Orientation.signs 27 0x50b6b576b07660b4b09470b2b072607276b1b781b4816481b571b2616451862176217521b49052b6b1766175b0626052b57176217521)) = box27785_8_gram37_run32 := by decide +kernel

private theorem box27785_8_gram37_run : box27785_8_gram33_right.bind (run row27785Orientation.signs 59 0x50b6b576b07660b4b09470b2b072607276b1b781b4816481b571b2616451862176217521b49052b6b1766175b0626052b5717621752152b6b27661756072b281b571827152717621218075a470a450a454a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043) = box27785_8_gram37_run32 :=
  run_from_eq row27785Orientation.signs 32 27 0x50b6b576b07660b4b09470b2b072607276b1b781b4816481b571b2616451862176217521b49052b6b1766175b0626052b5717621752152b6b27661756072b281b571827152717621218075a470a450a454a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043 box27785_8_gram37_run0_eq (box27785_8_gram37_run32_eq)

def box27785_8_gram37 : Tree 12 := .close 59 0x50b6b576b07660b4b09470b2b072607276b1b781b4816481b571b2616451862176217521b49052b6b1766175b0626052b5717621752152b6b27661756072b281b571827152717621218075a470a450a454a3b7818271a0512180827061a571a470a450a4a784a384b184a184a0848193b08398438043
private theorem box27785_8_gram37_checked : box27785_8_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram37_run (by decide +kernel)

def box27785_8_gram33 : Tree 12 := .split 10 0xa0419840a184b193a19391438143804354314031 4 8 (-75788276450884) box27785_8_gram34 box27785_8_gram37
private theorem box27785_8_gram33_checked : box27785_8_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram33_run box27785_8_gram33_left_eq box27785_8_gram33_right_eq box27785_8_gram34_checked box27785_8_gram37_checked

private def box27785_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram32_right.bind (run row27785Orientation.signs 11 0xa19797b4b490b08454a3b0839143a043904380434031))).map Grid.toRows)
private def box27785_8_gram38_run0 : Option (Grid 12) := box27785_8_gram38_run0Rows.map Grid.ofRows
private theorem box27785_8_gram38_run0_eq : (box27785_8_gram32_right.bind (run row27785Orientation.signs 11 0xa19797b4b490b08454a3b0839143a043904380434031)) = box27785_8_gram38_run0 := by decide +kernel

private theorem box27785_8_gram38_run : box27785_8_gram32_right.bind (run row27785Orientation.signs 11 0xa19797b4b490b08454a3b0839143a043904380434031) = box27785_8_gram38_run0 :=
  box27785_8_gram38_run0_eq

private def box27785_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram38_run0 0 0 4 8 (-75788276450884) false).map Grid.toRows)
private def box27785_8_gram38_left : Option (Grid 12) := box27785_8_gram38_leftRows.map Grid.ofRows
private theorem box27785_8_gram38_left_eq : splitChild? row27785Orientation.signs box27785_8_gram38_run0 0 0 4 8 (-75788276450884) false = box27785_8_gram38_left := by decide +kernel

private def box27785_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram38_run0 0 0 4 8 (-75788276450884) true).map Grid.toRows)
private def box27785_8_gram38_right : Option (Grid 12) := box27785_8_gram38_rightRows.map Grid.ofRows
private theorem box27785_8_gram38_right_eq : splitChild? row27785Orientation.signs box27785_8_gram38_run0 0 0 4 8 (-75788276450884) true = box27785_8_gram38_right := by decide +kernel

private def box27785_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram38_left.bind (run row27785Orientation.signs 16 0xa273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a1848043))).map Grid.toRows)
private def box27785_8_gram39_run0 : Option (Grid 12) := box27785_8_gram39_run0Rows.map Grid.ofRows
private theorem box27785_8_gram39_run0_eq : (box27785_8_gram38_left.bind (run row27785Orientation.signs 16 0xa273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a1848043)) = box27785_8_gram39_run0 := by decide +kernel

private theorem box27785_8_gram39_run : box27785_8_gram38_left.bind (run row27785Orientation.signs 16 0xa273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a1848043) = box27785_8_gram39_run0 :=
  box27785_8_gram39_run0_eq

private def box27785_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram39_run0 0 0 3 4 (115727096557709) false).map Grid.toRows)
private def box27785_8_gram39_left : Option (Grid 12) := box27785_8_gram39_leftRows.map Grid.ofRows
private theorem box27785_8_gram39_left_eq : splitChild? row27785Orientation.signs box27785_8_gram39_run0 0 0 3 4 (115727096557709) false = box27785_8_gram39_left := by decide +kernel

private def box27785_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram39_run0 0 0 3 4 (115727096557709) true).map Grid.toRows)
private def box27785_8_gram39_right : Option (Grid 12) := box27785_8_gram39_rightRows.map Grid.ofRows
private theorem box27785_8_gram39_right_eq : splitChild? row27785Orientation.signs box27785_8_gram39_run0 0 0 3 4 (115727096557709) true = box27785_8_gram39_right := by decide +kernel

private def box27785_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram39_left.bind (run row27785Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a064b773a454a3a273a043a3b8b7a8ba846072b4903270ba4070a47384b084b1939143b043a0439043804354314031))).map Grid.toRows)
private def box27785_8_gram40_run0 : Option (Grid 12) := box27785_8_gram40_run0Rows.map Grid.ofRows
private theorem box27785_8_gram40_run0_eq : (box27785_8_gram39_left.bind (run row27785Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a064b773a454a3a273a043a3b8b7a8ba846072b4903270ba4070a47384b084b1939143b043a0439043804354314031)) = box27785_8_gram40_run0 := by decide +kernel

private def box27785_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram40_run0.bind (run row27785Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27785_8_gram40_run32 : Option (Grid 12) := box27785_8_gram40_run32Rows.map Grid.ofRows
private theorem box27785_8_gram40_run32_eq : (box27785_8_gram40_run0.bind (run row27785Orientation.signs 1 0xa273)) = box27785_8_gram40_run32 := by decide +kernel

private theorem box27785_8_gram40_run : box27785_8_gram39_left.bind (run row27785Orientation.signs 33 0xa27332a0a27332a0a27332a0a27332a0a27332a064b773a454a3a273a043a3b8b7a8ba846072b4903270ba4070a47384b084b1939143b043a0439043804354314031) = box27785_8_gram40_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0xa27332a0a27332a0a27332a0a27332a0a27332a064b773a454a3a273a043a3b8b7a8ba846072b4903270ba4070a47384b084b1939143b043a0439043804354314031 box27785_8_gram40_run0_eq (box27785_8_gram40_run32_eq)

private def box27785_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram40_run32 0 0 4 8 (-81144000656163) false).map Grid.toRows)
private def box27785_8_gram40_left : Option (Grid 12) := box27785_8_gram40_leftRows.map Grid.ofRows
private theorem box27785_8_gram40_left_eq : splitChild? row27785Orientation.signs box27785_8_gram40_run32 0 0 4 8 (-81144000656163) false = box27785_8_gram40_left := by decide +kernel

private def box27785_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram40_run32 0 0 4 8 (-81144000656163) true).map Grid.toRows)
private def box27785_8_gram40_right : Option (Grid 12) := box27785_8_gram40_rightRows.map Grid.ofRows
private theorem box27785_8_gram40_right_eq : splitChild? row27785Orientation.signs box27785_8_gram40_run32 0 0 4 8 (-81144000656163) true = box27785_8_gram40_right := by decide +kernel

private def box27785_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram40_left.bind (run row27785Orientation.signs 32 0x706276b1617560b475a37532534132a0762064b752b660b470a454a352a3a273a04360726481b571b27132a0b4902130b7a861a575a473a471a470a4ba84a784a3847384a184b0848143804332a0))).map Grid.toRows)
private def box27785_8_gram41_run0 : Option (Grid 12) := box27785_8_gram41_run0Rows.map Grid.ofRows
private theorem box27785_8_gram41_run0_eq : (box27785_8_gram40_left.bind (run row27785Orientation.signs 32 0x706276b1617560b475a37532534132a0762064b752b660b470a454a352a3a273a04360726481b571b27132a0b4902130b7a861a575a473a471a470a4ba84a784a3847384a184b0848143804332a0)) = box27785_8_gram41_run0 := by decide +kernel

private def box27785_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram41_run0.bind (run row27785Orientation.signs 7 0x706276b1617560b475a375325341))).map Grid.toRows)
private def box27785_8_gram41_run32 : Option (Grid 12) := box27785_8_gram41_run32Rows.map Grid.ofRows
private theorem box27785_8_gram41_run32_eq : (box27785_8_gram41_run0.bind (run row27785Orientation.signs 7 0x706276b1617560b475a375325341)) = box27785_8_gram41_run32 := by decide +kernel

private theorem box27785_8_gram41_run : box27785_8_gram40_left.bind (run row27785Orientation.signs 39 0x706276b1617560b475a37532534132a0762064b752b660b470a454a352a3a273a04360726481b571b27132a0b4902130b7a861a575a473a471a470a4ba84a784a3847384a184b0848143804332a0) = box27785_8_gram41_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0x706276b1617560b475a37532534132a0762064b752b660b470a454a352a3a273a04360726481b571b27132a0b4902130b7a861a575a473a471a470a4ba84a784a3847384a184b0848143804332a0 box27785_8_gram41_run0_eq (box27785_8_gram41_run32_eq)

def box27785_8_gram41 : Tree 12 := .close 39 0x706276b1617560b475a37532534132a0762064b752b660b470a454a352a3a273a04360726481b571b27132a0b4902130b7a861a575a473a471a470a4ba84a784a3847384a184b0848143804332a0
private theorem box27785_8_gram41_checked : box27785_8_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram41_run (by decide +kernel)

private def box27785_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram40_right.bind (run row27785Orientation.signs 18 0x706276b1617575a37620b7a861a560b475a471a470a4a784a384a184b084a08481438043))).map Grid.toRows)
private def box27785_8_gram42_run0 : Option (Grid 12) := box27785_8_gram42_run0Rows.map Grid.ofRows
private theorem box27785_8_gram42_run0_eq : (box27785_8_gram40_right.bind (run row27785Orientation.signs 18 0x706276b1617575a37620b7a861a560b475a471a470a4a784a384a184b084a08481438043)) = box27785_8_gram42_run0 := by decide +kernel

private theorem box27785_8_gram42_run : box27785_8_gram40_right.bind (run row27785Orientation.signs 18 0x706276b1617575a37620b7a861a560b475a471a470a4a784a384a184b084a08481438043) = box27785_8_gram42_run0 :=
  box27785_8_gram42_run0_eq

def box27785_8_gram42 : Tree 12 := .close 18 0x706276b1617575a37620b7a861a560b475a471a470a4a784a384a184b084a08481438043
private theorem box27785_8_gram42_checked : box27785_8_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram42_run (by decide +kernel)

def box27785_8_gram40 : Tree 12 := .split 33 0xa27332a0a27332a0a27332a0a27332a0a27332a064b773a454a3a273a043a3b8b7a8ba846072b4903270ba4070a47384b084b1939143b043a0439043804354314031 4 8 (-81144000656163) box27785_8_gram41 box27785_8_gram42
private theorem box27785_8_gram40_checked : box27785_8_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram40_run box27785_8_gram40_left_eq box27785_8_gram40_right_eq box27785_8_gram41_checked box27785_8_gram42_checked

private def box27785_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram39_right.bind (run row27785Orientation.signs 32 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b276b39452a3b193b273a273a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba8475a3b193a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031))).map Grid.toRows)
private def box27785_8_gram43_run0 : Option (Grid 12) := box27785_8_gram43_run0Rows.map Grid.ofRows
private theorem box27785_8_gram43_run0_eq : (box27785_8_gram39_right.bind (run row27785Orientation.signs 32 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b276b39452a3b193b273a273a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba8475a3b193a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031)) = box27785_8_gram43_run0 := by decide +kernel

private def box27785_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram43_run0.bind (run row27785Orientation.signs 32 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b276b39452a3b193b273a273a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193))).map Grid.toRows)
private def box27785_8_gram43_run32 : Option (Grid 12) := box27785_8_gram43_run32Rows.map Grid.ofRows
private theorem box27785_8_gram43_run32_eq : (box27785_8_gram43_run0.bind (run row27785Orientation.signs 32 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b276b39452a3b193b273a273a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193)) = box27785_8_gram43_run32 := by decide +kernel

private def box27785_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram43_run32.bind (run row27785Orientation.signs 14 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532))).map Grid.toRows)
private def box27785_8_gram43_run64 : Option (Grid 12) := box27785_8_gram43_run64Rows.map Grid.ofRows
private theorem box27785_8_gram43_run64_eq : (box27785_8_gram43_run32.bind (run row27785Orientation.signs 14 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532)) = box27785_8_gram43_run64 := by decide +kernel

private theorem box27785_8_gram43_run : box27785_8_gram39_right.bind (run row27785Orientation.signs 78 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b276b39452a3b193b273a273a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba8475a3b193a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031) = box27785_8_gram43_run64 :=
  run_from_eq row27785Orientation.signs 32 46 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b276b39452a3b193b273a273a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba8475a3b193a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031 box27785_8_gram43_run0_eq (run_from_eq row27785Orientation.signs 32 14 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b276b39452a3b193b273a273a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193 box27785_8_gram43_run32_eq (box27785_8_gram43_run64_eq))

def box27785_8_gram43 : Tree 12 := .close 78 0xb21021b7b175b26571a475a352a3b193a193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b276b39452a3b193b273a273a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba8475a3b193a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031
private theorem box27785_8_gram43_checked : box27785_8_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram43_run (by decide +kernel)

def box27785_8_gram39 : Tree 12 := .split 16 0xa273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a1848043 3 4 (115727096557709) box27785_8_gram40 box27785_8_gram43
private theorem box27785_8_gram39_checked : box27785_8_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram39_run box27785_8_gram39_left_eq box27785_8_gram39_right_eq box27785_8_gram40_checked box27785_8_gram43_checked

private def box27785_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram38_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184))).map Grid.toRows)
private def box27785_8_gram44_run0 : Option (Grid 12) := box27785_8_gram44_run0Rows.map Grid.ofRows
private theorem box27785_8_gram44_run0_eq : (box27785_8_gram38_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184)) = box27785_8_gram44_run0 := by decide +kernel

private theorem box27785_8_gram44_run : box27785_8_gram38_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184) = box27785_8_gram44_run0 :=
  box27785_8_gram44_run0_eq

private def box27785_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram44_run0 0 0 3 4 (115727096557709) false).map Grid.toRows)
private def box27785_8_gram44_left : Option (Grid 12) := box27785_8_gram44_leftRows.map Grid.ofRows
private theorem box27785_8_gram44_left_eq : splitChild? row27785Orientation.signs box27785_8_gram44_run0 0 0 3 4 (115727096557709) false = box27785_8_gram44_left := by decide +kernel

private def box27785_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram44_run0 0 0 3 4 (115727096557709) true).map Grid.toRows)
private def box27785_8_gram44_right : Option (Grid 12) := box27785_8_gram44_rightRows.map Grid.ofRows
private theorem box27785_8_gram44_right_eq : splitChild? row27785Orientation.signs box27785_8_gram44_run0 0 0 3 4 (115727096557709) true = box27785_8_gram44_right := by decide +kernel

private def box27785_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram44_left.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b571b2715341752132a02180b7a852b671a4738475a354a352a3b193a193a273b571b271827121803270ba40b7a8b398b19873a471a4ba84b384a384b184a184b08475a3a193819398438271b4902180ba40a9409840a34071a470a47384a184b084a08491438143a043904380434031))).map Grid.toRows)
private def box27785_8_gram45_run0 : Option (Grid 12) := box27785_8_gram45_run0Rows.map Grid.ofRows
private theorem box27785_8_gram45_run0_eq : (box27785_8_gram44_left.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b571b2715341752132a02180b7a852b671a4738475a354a352a3b193a193a273b571b271827121803270ba40b7a8b398b19873a471a4ba84b384a384b184a184b08475a3a193819398438271b4902180ba40a9409840a34071a470a47384a184b084a08491438143a043904380434031)) = box27785_8_gram45_run0 := by decide +kernel

private def box27785_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram45_run0.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b571b2715341752132a02180b7a852b671a4738475a354a352a3b193a193a273b571b271827121803270ba40b7a8b398))).map Grid.toRows)
private def box27785_8_gram45_run32 : Option (Grid 12) := box27785_8_gram45_run32Rows.map Grid.ofRows
private theorem box27785_8_gram45_run32_eq : (box27785_8_gram45_run0.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b571b2715341752132a02180b7a852b671a4738475a354a352a3b193a193a273b571b271827121803270ba40b7a8b398)) = box27785_8_gram45_run32 := by decide +kernel

private theorem box27785_8_gram45_run : box27785_8_gram44_left.bind (run row27785Orientation.signs 64 0xb275b26575a352a3a273a253b5627532b571b2715341752132a02180b7a852b671a4738475a354a352a3b193a193a273b571b271827121803270ba40b7a8b398b19873a471a4ba84b384a384b184a184b08475a3a193819398438271b4902180ba40a9409840a34071a470a47384a184b084a08491438143a043904380434031) = box27785_8_gram45_run32 :=
  run_from_eq row27785Orientation.signs 32 32 0xb275b26575a352a3a273a253b5627532b571b2715341752132a02180b7a852b671a4738475a354a352a3b193a193a273b571b271827121803270ba40b7a8b398b19873a471a4ba84b384a384b184a184b08475a3a193819398438271b4902180ba40a9409840a34071a470a47384a184b084a08491438143a043904380434031 box27785_8_gram45_run0_eq (box27785_8_gram45_run32_eq)

def box27785_8_gram45 : Tree 12 := .close 64 0xb275b26575a352a3a273a253b5627532b571b2715341752132a02180b7a852b671a4738475a354a352a3b193a193a273b571b271827121803270ba40b7a8b398b19873a471a4ba84b384a384b184a184b08475a3a193819398438271b4902180ba40a9409840a34071a470a47384a184b084a08491438143a043904380434031
private theorem box27785_8_gram45_checked : box27785_8_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram45_run (by decide +kernel)

private def box27785_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram44_right.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532b571b27132a02130a3b8b7a852b671a4b3947094ba8452a3a193a273b571b271974132a0b490a9402130b7a875a3b193a273b043a04332a0a3b897b471a4b394ba84a27332a0b490a193a273b043a04332a0a940a3b8b394ba84a273a3419031ba90b490327070a4b3847384a184b084a08491438143b043a043904380434031))).map Grid.toRows)
private def box27785_8_gram46_run0 : Option (Grid 12) := box27785_8_gram46_run0Rows.map Grid.ofRows
private theorem box27785_8_gram46_run0_eq : (box27785_8_gram44_right.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532b571b27132a02130a3b8b7a852b671a4b3947094ba8452a3a193a273b571b271974132a0b490a9402130b7a875a3b193a273b043a04332a0a3b897b471a4b394ba84a27332a0b490a193a273b043a04332a0a940a3b8b394ba84a273a3419031ba90b490327070a4b3847384a184b084a08491438143b043a043904380434031)) = box27785_8_gram46_run0 := by decide +kernel

private def box27785_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram46_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532b571b27132a02130a3b8b7a852b671a4b3947094ba8452a3a193a273b571b271974132a0b490a9402130b7a875a3b193a273b043a04332a0a3b897b471a4b394))).map Grid.toRows)
private def box27785_8_gram46_run32 : Option (Grid 12) := box27785_8_gram46_run32Rows.map Grid.ofRows
private theorem box27785_8_gram46_run32_eq : (box27785_8_gram46_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532b571b27132a02130a3b8b7a852b671a4b3947094ba8452a3a193a273b571b271974132a0b490a9402130b7a875a3b193a273b043a04332a0a3b897b471a4b394)) = box27785_8_gram46_run32 := by decide +kernel

private def box27785_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram46_run32.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532))).map Grid.toRows)
private def box27785_8_gram46_run64 : Option (Grid 12) := box27785_8_gram46_run64Rows.map Grid.ofRows
private theorem box27785_8_gram46_run64_eq : (box27785_8_gram46_run32.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532)) = box27785_8_gram46_run64 := by decide +kernel

private def box27785_8_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram46_run64.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b072))).map Grid.toRows)
private def box27785_8_gram46_run96 : Option (Grid 12) := box27785_8_gram46_run96Rows.map Grid.ofRows
private theorem box27785_8_gram46_run96_eq : (box27785_8_gram46_run64.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b072)) = box27785_8_gram46_run96 := by decide +kernel

private def box27785_8_gram46_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram46_run96.bind (run row27785Orientation.signs 14 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043))).map Grid.toRows)
private def box27785_8_gram46_run128 : Option (Grid 12) := box27785_8_gram46_run128Rows.map Grid.ofRows
private theorem box27785_8_gram46_run128_eq : (box27785_8_gram46_run96.bind (run row27785Orientation.signs 14 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043)) = box27785_8_gram46_run128 := by decide +kernel

private theorem box27785_8_gram46_run : box27785_8_gram44_right.bind (run row27785Orientation.signs 142 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532b571b27132a02130a3b8b7a852b671a4b3947094ba8452a3a193a273b571b271974132a0b490a9402130b7a875a3b193a273b043a04332a0a3b897b471a4b394ba84a27332a0b490a193a273b043a04332a0a940a3b8b394ba84a273a3419031ba90b490327070a4b3847384a184b084a08491438143b043a043904380434031) = box27785_8_gram46_run128 :=
  run_from_eq row27785Orientation.signs 32 110 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532b571b27132a02130a3b8b7a852b671a4b3947094ba8452a3a193a273b571b271974132a0b490a9402130b7a875a3b193a273b043a04332a0a3b897b471a4b394ba84a27332a0b490a193a273b043a04332a0a940a3b8b394ba84a273a3419031ba90b490327070a4b3847384a184b084a08491438143b043a043904380434031 box27785_8_gram46_run0_eq (run_from_eq row27785Orientation.signs 32 78 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532b571b27132a02130a3b8b7a852b671a4b3947094ba8452a3a193a273b571b271974132a0b490a9402130b7a875a3b193a273b043a04332a0a3b897b471a4b394 box27785_8_gram46_run32_eq (run_from_eq row27785Orientation.signs 32 46 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532 box27785_8_gram46_run64_eq (run_from_eq row27785Orientation.signs 32 14 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b072 box27785_8_gram46_run96_eq (box27785_8_gram46_run128_eq))))

private def box27785_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram46_run128 0 0 4 8 (-70432552245605) false).map Grid.toRows)
private def box27785_8_gram46_left : Option (Grid 12) := box27785_8_gram46_leftRows.map Grid.ofRows
private theorem box27785_8_gram46_left_eq : splitChild? row27785Orientation.signs box27785_8_gram46_run128 0 0 4 8 (-70432552245605) false = box27785_8_gram46_left := by decide +kernel

private def box27785_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram46_run128 0 0 4 8 (-70432552245605) true).map Grid.toRows)
private def box27785_8_gram46_right : Option (Grid 12) := box27785_8_gram46_rightRows.map Grid.ofRows
private theorem box27785_8_gram46_right_eq : splitChild? row27785Orientation.signs box27785_8_gram46_run128 0 0 4 8 (-70432552245605) true = box27785_8_gram46_right := by decide +kernel

private def box27785_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram46_left.bind (run row27785Orientation.signs 32 0xb26552a3a273a25353a2b5627352b571b2403240a3b8b7a842b752b6b26571a4b394ba84b7847384a184b08475a352a3b193a193a273a25380437532b57142a032a0b490b240))).map Grid.toRows)
private def box27785_8_gram47_run0 : Option (Grid 12) := box27785_8_gram47_run0Rows.map Grid.ofRows
private theorem box27785_8_gram47_run0_eq : (box27785_8_gram46_left.bind (run row27785Orientation.signs 32 0xb26552a3a273a25353a2b5627352b571b2403240a3b8b7a842b752b6b26571a4b394ba84b7847384a184b08475a352a3b193a193a273a25380437532b57142a032a0b490b240)) = box27785_8_gram47_run0 := by decide +kernel

private def box27785_8_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram47_run0.bind (run row27785Orientation.signs 3 0xb26552a3a273))).map Grid.toRows)
private def box27785_8_gram47_run32 : Option (Grid 12) := box27785_8_gram47_run32Rows.map Grid.ofRows
private theorem box27785_8_gram47_run32_eq : (box27785_8_gram47_run0.bind (run row27785Orientation.signs 3 0xb26552a3a273)) = box27785_8_gram47_run32 := by decide +kernel

private theorem box27785_8_gram47_run : box27785_8_gram46_left.bind (run row27785Orientation.signs 35 0xb26552a3a273a25353a2b5627352b571b2403240a3b8b7a842b752b6b26571a4b394ba84b7847384a184b08475a352a3b193a193a273a25380437532b57142a032a0b490b240) = box27785_8_gram47_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0xb26552a3a273a25353a2b5627352b571b2403240a3b8b7a842b752b6b26571a4b394ba84b7847384a184b08475a352a3b193a193a273a25380437532b57142a032a0b490b240 box27785_8_gram47_run0_eq (box27785_8_gram47_run32_eq)

def box27785_8_gram47 : Tree 12 := .close 35 0xb26552a3a273a25353a2b5627352b571b2403240a3b8b7a842b752b6b26571a4b394ba84b7847384a184b08475a352a3b193a193a273a25380437532b57142a032a0b490b240
private theorem box27785_8_gram47_checked : box27785_8_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram47_run (by decide +kernel)

private def box27785_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram46_right.bind (run row27785Orientation.signs 14 0xb562b571b24042b7b26571a4a184b08475a352a3b193a27381438043))).map Grid.toRows)
private def box27785_8_gram48_run0 : Option (Grid 12) := box27785_8_gram48_run0Rows.map Grid.ofRows
private theorem box27785_8_gram48_run0_eq : (box27785_8_gram46_right.bind (run row27785Orientation.signs 14 0xb562b571b24042b7b26571a4a184b08475a352a3b193a27381438043)) = box27785_8_gram48_run0 := by decide +kernel

private theorem box27785_8_gram48_run : box27785_8_gram46_right.bind (run row27785Orientation.signs 14 0xb562b571b24042b7b26571a4a184b08475a352a3b193a27381438043) = box27785_8_gram48_run0 :=
  box27785_8_gram48_run0_eq

def box27785_8_gram48 : Tree 12 := .close 14 0xb562b571b24042b7b26571a4a184b08475a352a3b193a27381438043
private theorem box27785_8_gram48_checked : box27785_8_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram48_run (by decide +kernel)

def box27785_8_gram46 : Tree 12 := .split 142 0xa3b8b7a842b752b6b265b394ba8475a352a3b193a273a253b043a043b0727532b571b27142a032a0b490a3b8b7a852b6b265b3947094ba8475a352a3b193a273a253b043a043b0727532b571b2719741b4902130a3b852b6b265b0727532b571b27152b6b26571a470a4b3947532b571b27132a0b490213052b652a3a193a273b0437532b571b27132a0a940213052b675a352a3b193a273a0437532b571b27132a02130a3b8b7a852b671a4b3947094ba8452a3a193a273b571b271974132a0b490a9402130b7a875a3b193a273b043a04332a0a3b897b471a4b394ba84a27332a0b490a193a273b043a04332a0a940a3b8b394ba84a273a3419031ba90b490327070a4b3847384a184b084a08491438143b043a043904380434031 4 8 (-70432552245605) box27785_8_gram47 box27785_8_gram48
private theorem box27785_8_gram46_checked : box27785_8_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram46_run box27785_8_gram46_left_eq box27785_8_gram46_right_eq box27785_8_gram47_checked box27785_8_gram48_checked

def box27785_8_gram44 : Tree 12 := .split 5 0xa041a28775a4a784a184 3 4 (115727096557709) box27785_8_gram45 box27785_8_gram46
private theorem box27785_8_gram44_checked : box27785_8_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram44_run box27785_8_gram44_left_eq box27785_8_gram44_right_eq box27785_8_gram45_checked box27785_8_gram46_checked

def box27785_8_gram38 : Tree 12 := .split 11 0xa19797b4b490b08454a3b0839143a043904380434031 4 8 (-75788276450884) box27785_8_gram39 box27785_8_gram44
private theorem box27785_8_gram38_checked : box27785_8_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram38_run box27785_8_gram38_left_eq box27785_8_gram38_right_eq box27785_8_gram39_checked box27785_8_gram44_checked

def box27785_8_gram32 : Tree 12 := .split 1 0xa784 3 4 (105876798038587) box27785_8_gram33 box27785_8_gram38
theorem box27785_8_gram32_checked : box27785_8_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram32_run box27785_8_gram32_left_eq box27785_8_gram32_right_eq box27785_8_gram33_checked box27785_8_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
