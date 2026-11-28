module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram932_run : box27686_6_gram931_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram931_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram931_left

private def box27686_6_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram931_left 0 0 1 7 (-34860806256535) false).map Grid.toRows)
private def box27686_6_gram932_left : Option (Grid 12) := box27686_6_gram932_leftRows.map Grid.ofRows
private theorem box27686_6_gram932_left_eq : splitChild? row27686Orientation.signs box27686_6_gram931_left 0 0 1 7 (-34860806256535) false = box27686_6_gram932_left := by decide +kernel

private def box27686_6_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram931_left 0 0 1 7 (-34860806256535) true).map Grid.toRows)
private def box27686_6_gram932_right : Option (Grid 12) := box27686_6_gram932_rightRows.map Grid.ofRows
private theorem box27686_6_gram932_right_eq : splitChild? row27686Orientation.signs box27686_6_gram931_left 0 0 1 7 (-34860806256535) true = box27686_6_gram932_right := by decide +kernel

private def box27686_6_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram932_left.bind (run row27686Orientation.signs 16 0x409884a7a48787a14081847187418490984084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_6_gram933_run0 : Option (Grid 12) := box27686_6_gram933_run0Rows.map Grid.ofRows
private theorem box27686_6_gram933_run0_eq : (box27686_6_gram932_left.bind (run row27686Orientation.signs 16 0x409884a7a48787a14081847187418490984084a78173807387a1a47187317031)) = box27686_6_gram933_run0 := by decide +kernel

private theorem box27686_6_gram933_run : box27686_6_gram932_left.bind (run row27686Orientation.signs 16 0x409884a7a48787a14081847187418490984084a78173807387a1a47187317031) = box27686_6_gram933_run0 :=
  box27686_6_gram933_run0_eq

def box27686_6_gram933 : Tree 12 := .close 16 0x409884a7a48787a14081847187418490984084a78173807387a1a47187317031
private theorem box27686_6_gram933_checked : box27686_6_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram932_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram933_run (by decide +kernel)

private def box27686_6_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram932_right.bind (run row27686Orientation.signs 10 0x9230a081a273a0738073914387a1a37143717031))).map Grid.toRows)
private def box27686_6_gram934_run0 : Option (Grid 12) := box27686_6_gram934_run0Rows.map Grid.ofRows
private theorem box27686_6_gram934_run0_eq : (box27686_6_gram932_right.bind (run row27686Orientation.signs 10 0x9230a081a273a0738073914387a1a37143717031)) = box27686_6_gram934_run0 := by decide +kernel

private theorem box27686_6_gram934_run : box27686_6_gram932_right.bind (run row27686Orientation.signs 10 0x9230a081a273a0738073914387a1a37143717031) = box27686_6_gram934_run0 :=
  box27686_6_gram934_run0_eq

private def box27686_6_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram934_run0 0 0 3 7 (120545471188851) false).map Grid.toRows)
private def box27686_6_gram934_left : Option (Grid 12) := box27686_6_gram934_leftRows.map Grid.ofRows
private theorem box27686_6_gram934_left_eq : splitChild? row27686Orientation.signs box27686_6_gram934_run0 0 0 3 7 (120545471188851) false = box27686_6_gram934_left := by decide +kernel

private def box27686_6_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram934_run0 0 0 3 7 (120545471188851) true).map Grid.toRows)
private def box27686_6_gram934_right : Option (Grid 12) := box27686_6_gram934_rightRows.map Grid.ofRows
private theorem box27686_6_gram934_right_eq : splitChild? row27686Orientation.signs box27686_6_gram934_run0 0 0 3 7 (120545471188851) true = box27686_6_gram934_right := by decide +kernel

private def box27686_6_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram934_left.bind (run row27686Orientation.signs 6 0x983063202173327060727031))).map Grid.toRows)
private def box27686_6_gram935_run0 : Option (Grid 12) := box27686_6_gram935_run0Rows.map Grid.ofRows
private theorem box27686_6_gram935_run0_eq : (box27686_6_gram934_left.bind (run row27686Orientation.signs 6 0x983063202173327060727031)) = box27686_6_gram935_run0 := by decide +kernel

private theorem box27686_6_gram935_run : box27686_6_gram934_left.bind (run row27686Orientation.signs 6 0x983063202173327060727031) = box27686_6_gram935_run0 :=
  box27686_6_gram935_run0_eq

private def box27686_6_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram935_run0 0 0 1 10 (75657216299184) false).map Grid.toRows)
private def box27686_6_gram935_left : Option (Grid 12) := box27686_6_gram935_leftRows.map Grid.ofRows
private theorem box27686_6_gram935_left_eq : splitChild? row27686Orientation.signs box27686_6_gram935_run0 0 0 1 10 (75657216299184) false = box27686_6_gram935_left := by decide +kernel

private def box27686_6_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram935_run0 0 0 1 10 (75657216299184) true).map Grid.toRows)
private def box27686_6_gram935_right : Option (Grid 12) := box27686_6_gram935_rightRows.map Grid.ofRows
private theorem box27686_6_gram935_right_eq : splitChild? row27686Orientation.signs box27686_6_gram935_run0 0 0 1 10 (75657216299184) true = box27686_6_gram935_right := by decide +kernel

private def box27686_6_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram935_left.bind (run row27686Orientation.signs 32 0x6072b1977653b7816320b1976072b781b183408164519831903192a0849043903270b39861a5a68597838173765387a185a184a1a08170814081a9719831b193b783978391838173807387a184a19830b3a8a983857384738173807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_6_gram936_run0 : Option (Grid 12) := box27686_6_gram936_run0Rows.map Grid.ofRows
private theorem box27686_6_gram936_run0_eq : (box27686_6_gram935_left.bind (run row27686Orientation.signs 32 0x6072b1977653b7816320b1976072b781b183408164519831903192a0849043903270b39861a5a68597838173765387a185a184a1a08170814081a9719831b193b783978391838173807387a184a19830b3a8a983857384738173807387a175a154a1a471a371a271)) = box27686_6_gram936_run0 := by decide +kernel

private def box27686_6_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram936_run0.bind (run row27686Orientation.signs 20 0x6072b1977653b7816320b1976072b781b183408164519831903192a0849043903270b39861a5a685))).map Grid.toRows)
private def box27686_6_gram936_run32 : Option (Grid 12) := box27686_6_gram936_run32Rows.map Grid.ofRows
private theorem box27686_6_gram936_run32_eq : (box27686_6_gram936_run0.bind (run row27686Orientation.signs 20 0x6072b1977653b7816320b1976072b781b183408164519831903192a0849043903270b39861a5a685)) = box27686_6_gram936_run32 := by decide +kernel

private theorem box27686_6_gram936_run : box27686_6_gram935_left.bind (run row27686Orientation.signs 52 0x6072b1977653b7816320b1976072b781b183408164519831903192a0849043903270b39861a5a68597838173765387a185a184a1a08170814081a9719831b193b783978391838173807387a184a19830b3a8a983857384738173807387a175a154a1a471a371a271) = box27686_6_gram936_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x6072b1977653b7816320b1976072b781b183408164519831903192a0849043903270b39861a5a68597838173765387a185a184a1a08170814081a9719831b193b783978391838173807387a184a19830b3a8a983857384738173807387a175a154a1a471a371a271 box27686_6_gram936_run0_eq (box27686_6_gram936_run32_eq)

private def box27686_6_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram936_run32 0 0 1 7 (-25844535706589) false).map Grid.toRows)
private def box27686_6_gram936_left : Option (Grid 12) := box27686_6_gram936_leftRows.map Grid.ofRows
private theorem box27686_6_gram936_left_eq : splitChild? row27686Orientation.signs box27686_6_gram936_run32 0 0 1 7 (-25844535706589) false = box27686_6_gram936_left := by decide +kernel

private def box27686_6_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram936_run32 0 0 1 7 (-25844535706589) true).map Grid.toRows)
private def box27686_6_gram936_right : Option (Grid 12) := box27686_6_gram936_rightRows.map Grid.ofRows
private theorem box27686_6_gram936_right_eq : splitChild? row27686Orientation.signs box27686_6_gram936_run32 0 0 1 7 (-25844535706589) true = box27686_6_gram936_right := by decide +kernel

private def box27686_6_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram936_left.bind (run row27686Orientation.signs 10 0x8174817387a184908174807387a184a1a4717031))).map Grid.toRows)
private def box27686_6_gram937_run0 : Option (Grid 12) := box27686_6_gram937_run0Rows.map Grid.ofRows
private theorem box27686_6_gram937_run0_eq : (box27686_6_gram936_left.bind (run row27686Orientation.signs 10 0x8174817387a184908174807387a184a1a4717031)) = box27686_6_gram937_run0 := by decide +kernel

private theorem box27686_6_gram937_run : box27686_6_gram936_left.bind (run row27686Orientation.signs 10 0x8174817387a184908174807387a184a1a4717031) = box27686_6_gram937_run0 :=
  box27686_6_gram937_run0_eq

def box27686_6_gram937 : Tree 12 := .close 10 0x8174817387a184908174807387a184a1a4717031
private theorem box27686_6_gram937_checked : box27686_6_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram936_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram937_run (by decide +kernel)

private def box27686_6_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram936_right.bind (run row27686Orientation.signs 32 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b682735273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a27176519731703186406320))).map Grid.toRows)
private def box27686_6_gram938_run0 : Option (Grid 12) := box27686_6_gram938_run0Rows.map Grid.ofRows
private theorem box27686_6_gram938_run0_eq : (box27686_6_gram936_right.bind (run row27686Orientation.signs 32 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b682735273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a27176519731703186406320)) = box27686_6_gram938_run0 := by decide +kernel

private def box27686_6_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram938_run0.bind (run row27686Orientation.signs 30 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b682735273645396726072b7814081857154716371537192a0))).map Grid.toRows)
private def box27686_6_gram938_run32 : Option (Grid 12) := box27686_6_gram938_run32Rows.map Grid.ofRows
private theorem box27686_6_gram938_run32_eq : (box27686_6_gram938_run0.bind (run row27686Orientation.signs 30 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b682735273645396726072b7814081857154716371537192a0)) = box27686_6_gram938_run32 := by decide +kernel

private theorem box27686_6_gram938_run : box27686_6_gram936_right.bind (run row27686Orientation.signs 62 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b682735273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a27176519731703186406320) = box27686_6_gram938_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b682735273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a27176519731703186406320 box27686_6_gram938_run0_eq (box27686_6_gram938_run32_eq)

def box27686_6_gram938 : Tree 12 := .close 62 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b682735273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a27176519731703186406320
private theorem box27686_6_gram938_checked : box27686_6_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram936_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram938_run (by decide +kernel)

def box27686_6_gram936 : Tree 12 := .split 52 0x6072b1977653b7816320b1976072b781b183408164519831903192a0849043903270b39861a5a68597838173765387a185a184a1a08170814081a9719831b193b783978391838173807387a184a19830b3a8a983857384738173807387a175a154a1a471a371a271 1 7 (-25844535706589) box27686_6_gram937 box27686_6_gram938
private theorem box27686_6_gram936_checked : box27686_6_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram935_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram936_run box27686_6_gram936_left_eq box27686_6_gram936_right_eq box27686_6_gram937_checked box27686_6_gram938_checked

private def box27686_6_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram935_right.bind (run row27686Orientation.signs 13 0x40518490847350a1a081405181738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_6_gram939_run0 : Option (Grid 12) := box27686_6_gram939_run0Rows.map Grid.ofRows
private theorem box27686_6_gram939_run0_eq : (box27686_6_gram935_right.bind (run row27686Orientation.signs 13 0x40518490847350a1a081405181738073507387a175a154a1a471)) = box27686_6_gram939_run0 := by decide +kernel

private theorem box27686_6_gram939_run : box27686_6_gram935_right.bind (run row27686Orientation.signs 13 0x40518490847350a1a081405181738073507387a175a154a1a471) = box27686_6_gram939_run0 :=
  box27686_6_gram939_run0_eq

private def box27686_6_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram939_run0 0 0 1 7 (-25844535706589) false).map Grid.toRows)
private def box27686_6_gram939_left : Option (Grid 12) := box27686_6_gram939_leftRows.map Grid.ofRows
private theorem box27686_6_gram939_left_eq : splitChild? row27686Orientation.signs box27686_6_gram939_run0 0 0 1 7 (-25844535706589) false = box27686_6_gram939_left := by decide +kernel

private def box27686_6_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram939_run0 0 0 1 7 (-25844535706589) true).map Grid.toRows)
private def box27686_6_gram939_right : Option (Grid 12) := box27686_6_gram939_rightRows.map Grid.ofRows
private theorem box27686_6_gram939_right_eq : splitChild? row27686Orientation.signs box27686_6_gram939_run0 0 0 1 7 (-25844535706589) true = box27686_6_gram939_right := by decide +kernel

private def box27686_6_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram939_left.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685a974978380739843967287a185718471437197418741854192a084908640983043a764a5a685a974a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a2717651973187317031))).map Grid.toRows)
private def box27686_6_gram940_run0 : Option (Grid 12) := box27686_6_gram940_run0Rows.map Grid.ofRows
private theorem box27686_6_gram940_run0_eq : (box27686_6_gram939_left.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685a974978380739843967287a185718471437197418741854192a084908640983043a764a5a685a974a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a2717651973187317031)) = box27686_6_gram940_run0 := by decide +kernel

private def box27686_6_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram940_run0.bind (run row27686Orientation.signs 20 0x7062768086b960a996b8a685a974978380739843967287a185718471437197418741854192a08490))).map Grid.toRows)
private def box27686_6_gram940_run32 : Option (Grid 12) := box27686_6_gram940_run32Rows.map Grid.ofRows
private theorem box27686_6_gram940_run32_eq : (box27686_6_gram940_run0.bind (run row27686Orientation.signs 20 0x7062768086b960a996b8a685a974978380739843967287a185718471437197418741854192a08490)) = box27686_6_gram940_run32 := by decide +kernel

private theorem box27686_6_gram940_run : box27686_6_gram939_left.bind (run row27686Orientation.signs 52 0x7062768086b960a996b8a685a974978380739843967287a185718471437197418741854192a084908640983043a764a5a685a974a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a2717651973187317031) = box27686_6_gram940_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x7062768086b960a996b8a685a974978380739843967287a185718471437197418741854192a084908640983043a764a5a685a974a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a2717651973187317031 box27686_6_gram940_run0_eq (box27686_6_gram940_run32_eq)

def box27686_6_gram940 : Tree 12 := .close 52 0x7062768086b960a996b8a685a974978380739843967287a185718471437197418741854192a084908640983043a764a5a685a974a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a2717651973187317031
private theorem box27686_6_gram940_checked : box27686_6_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram939_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram940_run (by decide +kernel)

private def box27686_6_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram939_right.bind (run row27686Orientation.signs 32 0x96b8a271405143908640632021a764536472607250a1a271405192a021a797837653a07287a184a150a1a971a271954198319731984063202173807354715371405150313270a983918342738173a0739143a072607287a175a184a1a4715471a37163715371437176517031))).map Grid.toRows)
private def box27686_6_gram941_run0 : Option (Grid 12) := box27686_6_gram941_run0Rows.map Grid.ofRows
private theorem box27686_6_gram941_run0_eq : (box27686_6_gram939_right.bind (run row27686Orientation.signs 32 0x96b8a271405143908640632021a764536472607250a1a271405192a021a797837653a07287a184a150a1a971a271954198319731984063202173807354715371405150313270a983918342738173a0739143a072607287a175a184a1a4715471a37163715371437176517031)) = box27686_6_gram941_run0 := by decide +kernel

private def box27686_6_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram941_run0.bind (run row27686Orientation.signs 22 0x96b8a271405143908640632021a764536472607250a1a271405192a021a797837653a07287a184a150a1a971))).map Grid.toRows)
private def box27686_6_gram941_run32 : Option (Grid 12) := box27686_6_gram941_run32Rows.map Grid.ofRows
private theorem box27686_6_gram941_run32_eq : (box27686_6_gram941_run0.bind (run row27686Orientation.signs 22 0x96b8a271405143908640632021a764536472607250a1a271405192a021a797837653a07287a184a150a1a971)) = box27686_6_gram941_run32 := by decide +kernel

private theorem box27686_6_gram941_run : box27686_6_gram939_right.bind (run row27686Orientation.signs 54 0x96b8a271405143908640632021a764536472607250a1a271405192a021a797837653a07287a184a150a1a971a271954198319731984063202173807354715371405150313270a983918342738173a0739143a072607287a175a184a1a4715471a37163715371437176517031) = box27686_6_gram941_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x96b8a271405143908640632021a764536472607250a1a271405192a021a797837653a07287a184a150a1a971a271954198319731984063202173807354715371405150313270a983918342738173a0739143a072607287a175a184a1a4715471a37163715371437176517031 box27686_6_gram941_run0_eq (box27686_6_gram941_run32_eq)

private def box27686_6_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram941_run32 0 0 3 7 (114507225644285) false).map Grid.toRows)
private def box27686_6_gram941_left : Option (Grid 12) := box27686_6_gram941_leftRows.map Grid.ofRows
private theorem box27686_6_gram941_left_eq : splitChild? row27686Orientation.signs box27686_6_gram941_run32 0 0 3 7 (114507225644285) false = box27686_6_gram941_left := by decide +kernel

private def box27686_6_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram941_run32 0 0 3 7 (114507225644285) true).map Grid.toRows)
private def box27686_6_gram941_right : Option (Grid 12) := box27686_6_gram941_rightRows.map Grid.ofRows
private theorem box27686_6_gram941_right_eq : splitChild? row27686Orientation.signs box27686_6_gram941_run32 0 0 3 7 (114507225644285) true = box27686_6_gram941_right := by decide +kernel

private def box27686_6_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram941_left.bind (run row27686Orientation.signs 32 0x9672976292a0768086b960a996b8a685a97497838573807397539672a072607287a18571a2719541983192a021a08640a974a983978391838173a0738073975376536453a0726072a37153717031))).map Grid.toRows)
private def box27686_6_gram942_run0 : Option (Grid 12) := box27686_6_gram942_run0Rows.map Grid.ofRows
private theorem box27686_6_gram942_run0_eq : (box27686_6_gram941_left.bind (run row27686Orientation.signs 32 0x9672976292a0768086b960a996b8a685a97497838573807397539672a072607287a18571a2719541983192a021a08640a974a983978391838173a0738073975376536453a0726072a37153717031)) = box27686_6_gram942_run0 := by decide +kernel

private def box27686_6_gram942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram942_run0.bind (run row27686Orientation.signs 7 0x9672976292a0768086b960a996b8))).map Grid.toRows)
private def box27686_6_gram942_run32 : Option (Grid 12) := box27686_6_gram942_run32Rows.map Grid.ofRows
private theorem box27686_6_gram942_run32_eq : (box27686_6_gram942_run0.bind (run row27686Orientation.signs 7 0x9672976292a0768086b960a996b8)) = box27686_6_gram942_run32 := by decide +kernel

private theorem box27686_6_gram942_run : box27686_6_gram941_left.bind (run row27686Orientation.signs 39 0x9672976292a0768086b960a996b8a685a97497838573807397539672a072607287a18571a2719541983192a021a08640a974a983978391838173a0738073975376536453a0726072a37153717031) = box27686_6_gram942_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x9672976292a0768086b960a996b8a685a97497838573807397539672a072607287a18571a2719541983192a021a08640a974a983978391838173a0738073975376536453a0726072a37153717031 box27686_6_gram942_run0_eq (box27686_6_gram942_run32_eq)

def box27686_6_gram942 : Tree 12 := .close 39 0x9672976292a0768086b960a996b8a685a97497838573807397539672a072607287a18571a2719541983192a021a08640a974a983978391838173a0738073975376536453a0726072a37153717031
private theorem box27686_6_gram942_checked : box27686_6_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram941_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram942_run (by decide +kernel)

private def box27686_6_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram941_right.bind (run row27686Orientation.signs 26 0x86b996b898b6867576929672857198319731923192a08640213086b932a7a98391838173a07380739672a072a971a37197317031))).map Grid.toRows)
private def box27686_6_gram943_run0 : Option (Grid 12) := box27686_6_gram943_run0Rows.map Grid.ofRows
private theorem box27686_6_gram943_run0_eq : (box27686_6_gram941_right.bind (run row27686Orientation.signs 26 0x86b996b898b6867576929672857198319731923192a08640213086b932a7a98391838173a07380739672a072a971a37197317031)) = box27686_6_gram943_run0 := by decide +kernel

private theorem box27686_6_gram943_run : box27686_6_gram941_right.bind (run row27686Orientation.signs 26 0x86b996b898b6867576929672857198319731923192a08640213086b932a7a98391838173a07380739672a072a971a37197317031) = box27686_6_gram943_run0 :=
  box27686_6_gram943_run0_eq

def box27686_6_gram943 : Tree 12 := .close 26 0x86b996b898b6867576929672857198319731923192a08640213086b932a7a98391838173a07380739672a072a971a37197317031
private theorem box27686_6_gram943_checked : box27686_6_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram941_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram943_run (by decide +kernel)

def box27686_6_gram941 : Tree 12 := .split 54 0x96b8a271405143908640632021a764536472607250a1a271405192a021a797837653a07287a184a150a1a971a271954198319731984063202173807354715371405150313270a983918342738173a0739143a072607287a175a184a1a4715471a37163715371437176517031 3 7 (114507225644285) box27686_6_gram942 box27686_6_gram943
private theorem box27686_6_gram941_checked : box27686_6_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram939_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram941_run box27686_6_gram941_left_eq box27686_6_gram941_right_eq box27686_6_gram942_checked box27686_6_gram943_checked

def box27686_6_gram939 : Tree 12 := .split 13 0x40518490847350a1a081405181738073507387a175a154a1a471 1 7 (-25844535706589) box27686_6_gram940 box27686_6_gram941
private theorem box27686_6_gram939_checked : box27686_6_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram935_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram939_run box27686_6_gram939_left_eq box27686_6_gram939_right_eq box27686_6_gram940_checked box27686_6_gram941_checked

def box27686_6_gram935 : Tree 12 := .split 6 0x983063202173327060727031 1 10 (75657216299184) box27686_6_gram936 box27686_6_gram939
private theorem box27686_6_gram935_checked : box27686_6_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram934_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram935_run box27686_6_gram935_left_eq box27686_6_gram935_right_eq box27686_6_gram936_checked box27686_6_gram939_checked

private def box27686_6_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram934_right.bind (run row27686Orientation.signs 32 0xb781b197b1832173b7819731903192a0a980327063208510b398b1979783b183918381738073607287a1b781a0817081a971a2719831b18021803270b398b098b197b7839783918382738173807387a1b78170819831a980b0a882a7918381738073504398716371973187317031))).map Grid.toRows)
private def box27686_6_gram944_run0 : Option (Grid 12) := box27686_6_gram944_run0Rows.map Grid.ofRows
private theorem box27686_6_gram944_run0_eq : (box27686_6_gram934_right.bind (run row27686Orientation.signs 32 0xb781b197b1832173b7819731903192a0a980327063208510b398b1979783b183918381738073607287a1b781a0817081a971a2719831b18021803270b398b098b197b7839783918382738173807387a1b78170819831a980b0a882a7918381738073504398716371973187317031)) = box27686_6_gram944_run0 := by decide +kernel

private def box27686_6_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram944_run0.bind (run row27686Orientation.signs 23 0xb781b197b1832173b7819731903192a0a980327063208510b398b1979783b183918381738073607287a1b781a081))).map Grid.toRows)
private def box27686_6_gram944_run32 : Option (Grid 12) := box27686_6_gram944_run32Rows.map Grid.ofRows
private theorem box27686_6_gram944_run32_eq : (box27686_6_gram944_run0.bind (run row27686Orientation.signs 23 0xb781b197b1832173b7819731903192a0a980327063208510b398b1979783b183918381738073607287a1b781a081)) = box27686_6_gram944_run32 := by decide +kernel

private theorem box27686_6_gram944_run : box27686_6_gram934_right.bind (run row27686Orientation.signs 55 0xb781b197b1832173b7819731903192a0a980327063208510b398b1979783b183918381738073607287a1b781a0817081a971a2719831b18021803270b398b098b197b7839783918382738173807387a1b78170819831a980b0a882a7918381738073504398716371973187317031) = box27686_6_gram944_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb781b197b1832173b7819731903192a0a980327063208510b398b1979783b183918381738073607287a1b781a0817081a971a2719831b18021803270b398b098b197b7839783918382738173807387a1b78170819831a980b0a882a7918381738073504398716371973187317031 box27686_6_gram944_run0_eq (box27686_6_gram944_run32_eq)

private def box27686_6_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram944_run32 0 0 1 10 (75657216299184) false).map Grid.toRows)
private def box27686_6_gram944_left : Option (Grid 12) := box27686_6_gram944_leftRows.map Grid.ofRows
private theorem box27686_6_gram944_left_eq : splitChild? row27686Orientation.signs box27686_6_gram944_run32 0 0 1 10 (75657216299184) false = box27686_6_gram944_left := by decide +kernel

private def box27686_6_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram944_run32 0 0 1 10 (75657216299184) true).map Grid.toRows)
private def box27686_6_gram944_right : Option (Grid 12) := box27686_6_gram944_rightRows.map Grid.ofRows
private theorem box27686_6_gram944_right_eq : splitChild? row27686Orientation.signs box27686_6_gram944_run32 0 0 1 10 (75657216299184) true = box27686_6_gram944_right := by decide +kernel

private def box27686_6_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram944_left.bind (run row27686Orientation.signs 18 0x80b990b8b072b781b2818271983180312180b297b19797839183718382738173807387a1))).map Grid.toRows)
private def box27686_6_gram945_run0 : Option (Grid 12) := box27686_6_gram945_run0Rows.map Grid.ofRows
private theorem box27686_6_gram945_run0_eq : (box27686_6_gram944_left.bind (run row27686Orientation.signs 18 0x80b990b8b072b781b2818271983180312180b297b19797839183718382738173807387a1)) = box27686_6_gram945_run0 := by decide +kernel

private theorem box27686_6_gram945_run : box27686_6_gram944_left.bind (run row27686Orientation.signs 18 0x80b990b8b072b781b2818271983180312180b297b19797839183718382738173807387a1) = box27686_6_gram945_run0 :=
  box27686_6_gram945_run0_eq

def box27686_6_gram945 : Tree 12 := .close 18 0x80b990b8b072b781b2818271983180312180b297b19797839183718382738173807387a1
private theorem box27686_6_gram945_checked : box27686_6_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram944_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram945_run (by decide +kernel)

private def box27686_6_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram944_right.bind (run row27686Orientation.signs 32 0x60a996b860b898b6a6858673769296726372b072607285a1b781b281a081a9716371b27182719831973192a0a9803270864086b976b9b19797839183817380736453b79276929672607287a1b781a08170814081a971a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490))).map Grid.toRows)
private def box27686_6_gram946_run0 : Option (Grid 12) := box27686_6_gram946_run0Rows.map Grid.ofRows
private theorem box27686_6_gram946_run0_eq : (box27686_6_gram944_right.bind (run row27686Orientation.signs 32 0x60a996b860b898b6a6858673769296726372b072607285a1b781b281a081a9716371b27182719831973192a0a9803270864086b976b9b19797839183817380736453b79276929672607287a1b781a08170814081a971a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490)) = box27686_6_gram946_run0 := by decide +kernel

private def box27686_6_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram946_run0.bind (run row27686Orientation.signs 32 0x60a996b860b898b6a6858673769296726372b072607285a1b781b281a081a9716371b27182719831973192a0a9803270864086b976b9b19797839183817380736453b792769296726072))).map Grid.toRows)
private def box27686_6_gram946_run32 : Option (Grid 12) := box27686_6_gram946_run32Rows.map Grid.ofRows
private theorem box27686_6_gram946_run32_eq : (box27686_6_gram946_run0.bind (run row27686Orientation.signs 32 0x60a996b860b898b6a6858673769296726372b072607285a1b781b281a081a9716371b27182719831973192a0a9803270864086b976b9b19797839183817380736453b792769296726072)) = box27686_6_gram946_run32 := by decide +kernel

private def box27686_6_gram946_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram946_run32.bind (run row27686Orientation.signs 5 0x60a996b860b898b6a685))).map Grid.toRows)
private def box27686_6_gram946_run64 : Option (Grid 12) := box27686_6_gram946_run64Rows.map Grid.ofRows
private theorem box27686_6_gram946_run64_eq : (box27686_6_gram946_run32.bind (run row27686Orientation.signs 5 0x60a996b860b898b6a685)) = box27686_6_gram946_run64 := by decide +kernel

private theorem box27686_6_gram946_run : box27686_6_gram944_right.bind (run row27686Orientation.signs 69 0x60a996b860b898b6a6858673769296726372b072607285a1b781b281a081a9716371b27182719831973192a0a9803270864086b976b9b19797839183817380736453b79276929672607287a1b781a08170814081a971a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490) = box27686_6_gram946_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x60a996b860b898b6a6858673769296726372b072607285a1b781b281a081a9716371b27182719831973192a0a9803270864086b976b9b19797839183817380736453b79276929672607287a1b781a08170814081a971a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490 box27686_6_gram946_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x60a996b860b898b6a6858673769296726372b072607285a1b781b281a081a9716371b27182719831973192a0a9803270864086b976b9b19797839183817380736453b792769296726072 box27686_6_gram946_run32_eq (box27686_6_gram946_run64_eq))

def box27686_6_gram946 : Tree 12 := .close 69 0x60a996b860b898b6a6858673769296726372b072607285a1b781b281a081a9716371b27182719831973192a0a9803270864086b976b9b19797839183817380736453b79276929672607287a1b781a08170814081a971a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490
private theorem box27686_6_gram946_checked : box27686_6_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram944_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram946_run (by decide +kernel)

def box27686_6_gram944 : Tree 12 := .split 55 0xb781b197b1832173b7819731903192a0a980327063208510b398b1979783b183918381738073607287a1b781a0817081a971a2719831b18021803270b398b098b197b7839783918382738173807387a1b78170819831a980b0a882a7918381738073504398716371973187317031 1 10 (75657216299184) box27686_6_gram945 box27686_6_gram946
private theorem box27686_6_gram944_checked : box27686_6_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram934_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram944_run box27686_6_gram944_left_eq box27686_6_gram944_right_eq box27686_6_gram945_checked box27686_6_gram946_checked

def box27686_6_gram934 : Tree 12 := .split 10 0x9230a081a273a0738073914387a1a37143717031 3 7 (120545471188851) box27686_6_gram935 box27686_6_gram944
private theorem box27686_6_gram934_checked : box27686_6_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram932_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram934_run box27686_6_gram934_left_eq box27686_6_gram934_right_eq box27686_6_gram935_checked box27686_6_gram944_checked

def box27686_6_gram932 : Tree 12 := .split 0 0x0 1 7 (-34860806256535) box27686_6_gram933 box27686_6_gram934
theorem box27686_6_gram932_checked : box27686_6_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram931_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram932_run box27686_6_gram932_left_eq box27686_6_gram932_right_eq box27686_6_gram933_checked box27686_6_gram934_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
