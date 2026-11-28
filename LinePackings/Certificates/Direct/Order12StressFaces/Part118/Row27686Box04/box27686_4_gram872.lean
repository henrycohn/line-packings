module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram871_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1))).map Grid.toRows)
private def box27686_4_gram872_run0 : Option (Grid 12) := box27686_4_gram872_run0Rows.map Grid.ofRows
private theorem box27686_4_gram872_run0_eq : (box27686_4_gram871_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1)) = box27686_4_gram872_run0 := by decide +kernel

private theorem box27686_4_gram872_run : box27686_4_gram871_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1) = box27686_4_gram872_run0 :=
  box27686_4_gram872_run0_eq

private def box27686_4_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram872_run0 0 0 1 7 (-34236928158324) false).map Grid.toRows)
private def box27686_4_gram872_left : Option (Grid 12) := box27686_4_gram872_leftRows.map Grid.ofRows
private theorem box27686_4_gram872_left_eq : splitChild? row27686Orientation.signs box27686_4_gram872_run0 0 0 1 7 (-34236928158324) false = box27686_4_gram872_left := by decide +kernel

private def box27686_4_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram872_run0 0 0 1 7 (-34236928158324) true).map Grid.toRows)
private def box27686_4_gram872_right : Option (Grid 12) := box27686_4_gram872_rightRows.map Grid.ofRows
private theorem box27686_4_gram872_right_eq : splitChild? row27686Orientation.signs box27686_4_gram872_run0 0 0 1 7 (-34236928158324) true = box27686_4_gram872_right := by decide +kernel

private def box27686_4_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram872_left.bind (run row27686Orientation.signs 12 0x8094408184718490984084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_4_gram873_run0 : Option (Grid 12) := box27686_4_gram873_run0Rows.map Grid.ofRows
private theorem box27686_4_gram873_run0_eq : (box27686_4_gram872_left.bind (run row27686Orientation.signs 12 0x8094408184718490984084a78173807387a1a47187317031)) = box27686_4_gram873_run0 := by decide +kernel

private theorem box27686_4_gram873_run : box27686_4_gram872_left.bind (run row27686Orientation.signs 12 0x8094408184718490984084a78173807387a1a47187317031) = box27686_4_gram873_run0 :=
  box27686_4_gram873_run0_eq

def box27686_4_gram873 : Tree 12 := .close 12 0x8094408184718490984084a78173807387a1a47187317031
private theorem box27686_4_gram873_checked : box27686_4_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram872_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram873_run (by decide +kernel)

private def box27686_4_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram872_right.bind (run row27686Orientation.signs 8 0x9230a081765181738073914375a14371))).map Grid.toRows)
private def box27686_4_gram874_run0 : Option (Grid 12) := box27686_4_gram874_run0Rows.map Grid.ofRows
private theorem box27686_4_gram874_run0_eq : (box27686_4_gram872_right.bind (run row27686Orientation.signs 8 0x9230a081765181738073914375a14371)) = box27686_4_gram874_run0 := by decide +kernel

private theorem box27686_4_gram874_run : box27686_4_gram872_right.bind (run row27686Orientation.signs 8 0x9230a081765181738073914375a14371) = box27686_4_gram874_run0 :=
  box27686_4_gram874_run0_eq

private def box27686_4_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram874_run0 0 0 3 7 (119986965263617) false).map Grid.toRows)
private def box27686_4_gram874_left : Option (Grid 12) := box27686_4_gram874_leftRows.map Grid.ofRows
private theorem box27686_4_gram874_left_eq : splitChild? row27686Orientation.signs box27686_4_gram874_run0 0 0 3 7 (119986965263617) false = box27686_4_gram874_left := by decide +kernel

private def box27686_4_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram874_run0 0 0 3 7 (119986965263617) true).map Grid.toRows)
private def box27686_4_gram874_right : Option (Grid 12) := box27686_4_gram874_rightRows.map Grid.ofRows
private theorem box27686_4_gram874_right_eq : splitChild? row27686Orientation.signs box27686_4_gram874_run0 0 0 3 7 (119986965263617) true = box27686_4_gram874_right := by decide +kernel

private def box27686_4_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram874_left.bind (run row27686Orientation.signs 4 0x2173327098307031))).map Grid.toRows)
private def box27686_4_gram875_run0 : Option (Grid 12) := box27686_4_gram875_run0Rows.map Grid.ofRows
private theorem box27686_4_gram875_run0_eq : (box27686_4_gram874_left.bind (run row27686Orientation.signs 4 0x2173327098307031)) = box27686_4_gram875_run0 := by decide +kernel

private theorem box27686_4_gram875_run : box27686_4_gram874_left.bind (run row27686Orientation.signs 4 0x2173327098307031) = box27686_4_gram875_run0 :=
  box27686_4_gram875_run0_eq

private def box27686_4_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram875_run0 0 0 1 10 (74802887105747) false).map Grid.toRows)
private def box27686_4_gram875_left : Option (Grid 12) := box27686_4_gram875_leftRows.map Grid.ofRows
private theorem box27686_4_gram875_left_eq : splitChild? row27686Orientation.signs box27686_4_gram875_run0 0 0 1 10 (74802887105747) false = box27686_4_gram875_left := by decide +kernel

private def box27686_4_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram875_run0 0 0 1 10 (74802887105747) true).map Grid.toRows)
private def box27686_4_gram875_right : Option (Grid 12) := box27686_4_gram875_rightRows.map Grid.ofRows
private theorem box27686_4_gram875_right_eq : splitChild? row27686Orientation.signs box27686_4_gram875_run0 0 0 1 10 (74802887105747) true = box27686_4_gram875_right := by decide +kernel

private def box27686_4_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram875_left.bind (run row27686Orientation.signs 32 0xb197b781b197b781b18392a0849043903270b39861a5a685a974978387a185a1a08170814081983190318640b193b783918381738073607287a184a1708140817651645184909830b3a8a983857384738173807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_4_gram876_run0 : Option (Grid 12) := box27686_4_gram876_run0Rows.map Grid.ofRows
private theorem box27686_4_gram876_run0_eq : (box27686_4_gram875_left.bind (run row27686Orientation.signs 32 0xb197b781b197b781b18392a0849043903270b39861a5a685a974978387a185a1a08170814081983190318640b193b783918381738073607287a184a1708140817651645184909830b3a8a983857384738173807387a175a154a1a471a371a271)) = box27686_4_gram876_run0 := by decide +kernel

private def box27686_4_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram876_run0.bind (run row27686Orientation.signs 16 0xb197b781b197b781b18392a0849043903270b39861a5a685a974978387a185a1))).map Grid.toRows)
private def box27686_4_gram876_run32 : Option (Grid 12) := box27686_4_gram876_run32Rows.map Grid.ofRows
private theorem box27686_4_gram876_run32_eq : (box27686_4_gram876_run0.bind (run row27686Orientation.signs 16 0xb197b781b197b781b18392a0849043903270b39861a5a685a974978387a185a1)) = box27686_4_gram876_run32 := by decide +kernel

private theorem box27686_4_gram876_run : box27686_4_gram875_left.bind (run row27686Orientation.signs 48 0xb197b781b197b781b18392a0849043903270b39861a5a685a974978387a185a1a08170814081983190318640b193b783918381738073607287a184a1708140817651645184909830b3a8a983857384738173807387a175a154a1a471a371a271) = box27686_4_gram876_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb197b781b197b781b18392a0849043903270b39861a5a685a974978387a185a1a08170814081983190318640b193b783918381738073607287a184a1708140817651645184909830b3a8a983857384738173807387a175a154a1a471a371a271 box27686_4_gram876_run0_eq (box27686_4_gram876_run32_eq)

private def box27686_4_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram876_run32 0 0 1 7 (-24995229041105) false).map Grid.toRows)
private def box27686_4_gram876_left : Option (Grid 12) := box27686_4_gram876_leftRows.map Grid.ofRows
private theorem box27686_4_gram876_left_eq : splitChild? row27686Orientation.signs box27686_4_gram876_run32 0 0 1 7 (-24995229041105) false = box27686_4_gram876_left := by decide +kernel

private def box27686_4_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram876_run32 0 0 1 7 (-24995229041105) true).map Grid.toRows)
private def box27686_4_gram876_right : Option (Grid 12) := box27686_4_gram876_rightRows.map Grid.ofRows
private theorem box27686_4_gram876_right_eq : splitChild? row27686Orientation.signs box27686_4_gram876_run32 0 0 1 7 (-24995229041105) true = box27686_4_gram876_right := by decide +kernel

private def box27686_4_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram876_left.bind (run row27686Orientation.signs 6 0xa871873181a4817484a1a471))).map Grid.toRows)
private def box27686_4_gram877_run0 : Option (Grid 12) := box27686_4_gram877_run0Rows.map Grid.ofRows
private theorem box27686_4_gram877_run0_eq : (box27686_4_gram876_left.bind (run row27686Orientation.signs 6 0xa871873181a4817484a1a471)) = box27686_4_gram877_run0 := by decide +kernel

private theorem box27686_4_gram877_run : box27686_4_gram876_left.bind (run row27686Orientation.signs 6 0xa871873181a4817484a1a471) = box27686_4_gram877_run0 :=
  box27686_4_gram877_run0_eq

def box27686_4_gram877 : Tree 12 := .close 6 0xa871873181a4817484a1a471
private theorem box27686_4_gram877_checked : box27686_4_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram876_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram877_run (by decide +kernel)

private def box27686_4_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram876_right.bind (run row27686Orientation.signs 32 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320))).map Grid.toRows)
private def box27686_4_gram878_run0 : Option (Grid 12) := box27686_4_gram878_run0Rows.map Grid.ofRows
private theorem box27686_4_gram878_run0_eq : (box27686_4_gram876_right.bind (run row27686Orientation.signs 32 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320)) = box27686_4_gram878_run0 := by decide +kernel

private def box27686_4_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram878_run0.bind (run row27686Orientation.signs 29 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b781408185715471637153718271))).map Grid.toRows)
private def box27686_4_gram878_run32 : Option (Grid 12) := box27686_4_gram878_run32Rows.map Grid.ofRows
private theorem box27686_4_gram878_run32_eq : (box27686_4_gram878_run0.bind (run row27686Orientation.signs 29 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b781408185715471637153718271)) = box27686_4_gram878_run32 := by decide +kernel

private theorem box27686_4_gram878_run : box27686_4_gram876_right.bind (run row27686Orientation.signs 61 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320) = box27686_4_gram878_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320 box27686_4_gram878_run0_eq (box27686_4_gram878_run32_eq)

def box27686_4_gram878 : Tree 12 := .close 61 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320
private theorem box27686_4_gram878_checked : box27686_4_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram876_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram878_run (by decide +kernel)

def box27686_4_gram876 : Tree 12 := .split 48 0xb197b781b197b781b18392a0849043903270b39861a5a685a974978387a185a1a08170814081983190318640b193b783918381738073607287a184a1708140817651645184909830b3a8a983857384738173807387a175a154a1a471a371a271 1 7 (-24995229041105) box27686_4_gram877 box27686_4_gram878
private theorem box27686_4_gram876_checked : box27686_4_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram875_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram876_run box27686_4_gram876_left_eq box27686_4_gram876_right_eq box27686_4_gram877_checked box27686_4_gram878_checked

private def box27686_4_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram875_right.bind (run row27686Orientation.signs 12 0x849063208473a081405181738073507375a154a150a1a471))).map Grid.toRows)
private def box27686_4_gram879_run0 : Option (Grid 12) := box27686_4_gram879_run0Rows.map Grid.ofRows
private theorem box27686_4_gram879_run0_eq : (box27686_4_gram875_right.bind (run row27686Orientation.signs 12 0x849063208473a081405181738073507375a154a150a1a471)) = box27686_4_gram879_run0 := by decide +kernel

private theorem box27686_4_gram879_run : box27686_4_gram875_right.bind (run row27686Orientation.signs 12 0x849063208473a081405181738073507375a154a150a1a471) = box27686_4_gram879_run0 :=
  box27686_4_gram879_run0_eq

private def box27686_4_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram879_run0 0 0 1 7 (-24995229041105) false).map Grid.toRows)
private def box27686_4_gram879_left : Option (Grid 12) := box27686_4_gram879_leftRows.map Grid.ofRows
private theorem box27686_4_gram879_left_eq : splitChild? row27686Orientation.signs box27686_4_gram879_run0 0 0 1 7 (-24995229041105) false = box27686_4_gram879_left := by decide +kernel

private def box27686_4_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram879_run0 0 0 1 7 (-24995229041105) true).map Grid.toRows)
private def box27686_4_gram879_right : Option (Grid 12) := box27686_4_gram879_rightRows.map Grid.ofRows
private theorem box27686_4_gram879_right_eq : splitChild? row27686Orientation.signs box27686_4_gram879_run0 0 0 1 7 (-24995229041105) true = box27686_4_gram879_right := by decide +kernel

private def box27686_4_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram879_left.bind (run row27686Orientation.signs 32 0x643164806180637086b976b960a996b8b79861a5b785a685b7839783807376539843b79296726472607287a142a140818571847153714371a2717651a94197418741854192a021a08490a94098408640632043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_4_gram880_run0 : Option (Grid 12) := box27686_4_gram880_run0Rows.map Grid.ofRows
private theorem box27686_4_gram880_run0_eq : (box27686_4_gram879_left.bind (run row27686Orientation.signs 32 0x643164806180637086b976b960a996b8b79861a5b785a685b7839783807376539843b79296726472607287a142a140818571847153714371a2717651a94197418741854192a021a08490a94098408640632043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031)) = box27686_4_gram880_run0 := by decide +kernel

private def box27686_4_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram880_run0.bind (run row27686Orientation.signs 32 0x643164806180637086b976b960a996b8b79861a5b785a685b7839783807376539843b79296726472607287a142a140818571847153714371a2717651a94197418741854192a021a0))).map Grid.toRows)
private def box27686_4_gram880_run32 : Option (Grid 12) := box27686_4_gram880_run32Rows.map Grid.ofRows
private theorem box27686_4_gram880_run32_eq : (box27686_4_gram880_run0.bind (run row27686Orientation.signs 32 0x643164806180637086b976b960a996b8b79861a5b785a685b7839783807376539843b79296726472607287a142a140818571847153714371a2717651a94197418741854192a021a0)) = box27686_4_gram880_run32 := by decide +kernel

private def box27686_4_gram880_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram880_run32.bind (run row27686Orientation.signs 4 0x6431648061806370))).map Grid.toRows)
private def box27686_4_gram880_run64 : Option (Grid 12) := box27686_4_gram880_run64Rows.map Grid.ofRows
private theorem box27686_4_gram880_run64_eq : (box27686_4_gram880_run32.bind (run row27686Orientation.signs 4 0x6431648061806370)) = box27686_4_gram880_run64 := by decide +kernel

private theorem box27686_4_gram880_run : box27686_4_gram879_left.bind (run row27686Orientation.signs 68 0x643164806180637086b976b960a996b8b79861a5b785a685b7839783807376539843b79296726472607287a142a140818571847153714371a2717651a94197418741854192a021a08490a94098408640632043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031) = box27686_4_gram880_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x643164806180637086b976b960a996b8b79861a5b785a685b7839783807376539843b79296726472607287a142a140818571847153714371a2717651a94197418741854192a021a08490a94098408640632043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031 box27686_4_gram880_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x643164806180637086b976b960a996b8b79861a5b785a685b7839783807376539843b79296726472607287a142a140818571847153714371a2717651a94197418741854192a021a0 box27686_4_gram880_run32_eq (box27686_4_gram880_run64_eq))

def box27686_4_gram880 : Tree 12 := .close 68 0x643164806180637086b976b960a996b8b79861a5b785a685b7839783807376539843b79296726472607287a142a140818571847153714371a2717651a94197418741854192a021a08490a94098408640632043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031
private theorem box27686_4_gram880_checked : box27686_4_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram879_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram880_run (by decide +kernel)

private def box27686_4_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram879_right.bind (run row27686Orientation.signs 32 0x632096b821a7978376929672405192a043909840864096b86453a072607250a1a9716371a271405195418640632021a761a5a68597832173807397536472a07287a184a142a150a1857154715371a2717651405195419831503121a032709840864021a7a98391838173a073807350736453a072607287a175a184a19871a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_4_gram881_run0 : Option (Grid 12) := box27686_4_gram881_run0Rows.map Grid.ofRows
private theorem box27686_4_gram881_run0_eq : (box27686_4_gram879_right.bind (run row27686Orientation.signs 32 0x632096b821a7978376929672405192a043909840864096b86453a072607250a1a9716371a271405195418640632021a761a5a68597832173807397536472a07287a184a142a150a1857154715371a2717651405195419831503121a032709840864021a7a98391838173a073807350736453a072607287a175a184a19871a4715471a371637153714371a271765197317031)) = box27686_4_gram881_run0 := by decide +kernel

private def box27686_4_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram881_run0.bind (run row27686Orientation.signs 32 0x632096b821a7978376929672405192a043909840864096b86453a072607250a1a9716371a271405195418640632021a761a5a68597832173807397536472a07287a184a142a150a1857154715371a2717651))).map Grid.toRows)
private def box27686_4_gram881_run32 : Option (Grid 12) := box27686_4_gram881_run32Rows.map Grid.ofRows
private theorem box27686_4_gram881_run32_eq : (box27686_4_gram881_run0.bind (run row27686Orientation.signs 32 0x632096b821a7978376929672405192a043909840864096b86453a072607250a1a9716371a271405195418640632021a761a5a68597832173807397536472a07287a184a142a150a1857154715371a2717651)) = box27686_4_gram881_run32 := by decide +kernel

private def box27686_4_gram881_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram881_run32.bind (run row27686Orientation.signs 9 0x632096b821a7978376929672405192a04390))).map Grid.toRows)
private def box27686_4_gram881_run64 : Option (Grid 12) := box27686_4_gram881_run64Rows.map Grid.ofRows
private theorem box27686_4_gram881_run64_eq : (box27686_4_gram881_run32.bind (run row27686Orientation.signs 9 0x632096b821a7978376929672405192a04390)) = box27686_4_gram881_run64 := by decide +kernel

private theorem box27686_4_gram881_run : box27686_4_gram879_right.bind (run row27686Orientation.signs 73 0x632096b821a7978376929672405192a043909840864096b86453a072607250a1a9716371a271405195418640632021a761a5a68597832173807397536472a07287a184a142a150a1857154715371a2717651405195419831503121a032709840864021a7a98391838173a073807350736453a072607287a175a184a19871a4715471a371637153714371a271765197317031) = box27686_4_gram881_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x632096b821a7978376929672405192a043909840864096b86453a072607250a1a9716371a271405195418640632021a761a5a68597832173807397536472a07287a184a142a150a1857154715371a2717651405195419831503121a032709840864021a7a98391838173a073807350736453a072607287a175a184a19871a4715471a371637153714371a271765197317031 box27686_4_gram881_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x632096b821a7978376929672405192a043909840864096b86453a072607250a1a9716371a271405195418640632021a761a5a68597832173807397536472a07287a184a142a150a1857154715371a2717651 box27686_4_gram881_run32_eq (box27686_4_gram881_run64_eq))

private def box27686_4_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram881_run64 0 0 3 7 (113935214717744) false).map Grid.toRows)
private def box27686_4_gram881_left : Option (Grid 12) := box27686_4_gram881_leftRows.map Grid.ofRows
private theorem box27686_4_gram881_left_eq : splitChild? row27686Orientation.signs box27686_4_gram881_run64 0 0 3 7 (113935214717744) false = box27686_4_gram881_left := by decide +kernel

private def box27686_4_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram881_run64 0 0 3 7 (113935214717744) true).map Grid.toRows)
private def box27686_4_gram881_right : Option (Grid 12) := box27686_4_gram881_rightRows.map Grid.ofRows
private theorem box27686_4_gram881_right_eq : splitChild? row27686Orientation.signs box27686_4_gram881_run64 0 0 3 7 (113935214717744) true = box27686_4_gram881_right := by decide +kernel

private def box27686_4_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram881_left.bind (run row27686Orientation.signs 32 0x6372763263717680637086b960a996b861a5a685a974978385738073975376929672607287a185719541983192a032708640a974a983978391838173a0738073975376536453a0726072a37153717031))).map Grid.toRows)
private def box27686_4_gram882_run0 : Option (Grid 12) := box27686_4_gram882_run0Rows.map Grid.ofRows
private theorem box27686_4_gram882_run0_eq : (box27686_4_gram881_left.bind (run row27686Orientation.signs 32 0x6372763263717680637086b960a996b861a5a685a974978385738073975376929672607287a185719541983192a032708640a974a983978391838173a0738073975376536453a0726072a37153717031)) = box27686_4_gram882_run0 := by decide +kernel

private def box27686_4_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram882_run0.bind (run row27686Orientation.signs 8 0x6372763263717680637086b960a996b8))).map Grid.toRows)
private def box27686_4_gram882_run32 : Option (Grid 12) := box27686_4_gram882_run32Rows.map Grid.ofRows
private theorem box27686_4_gram882_run32_eq : (box27686_4_gram882_run0.bind (run row27686Orientation.signs 8 0x6372763263717680637086b960a996b8)) = box27686_4_gram882_run32 := by decide +kernel

private theorem box27686_4_gram882_run : box27686_4_gram881_left.bind (run row27686Orientation.signs 40 0x6372763263717680637086b960a996b861a5a685a974978385738073975376929672607287a185719541983192a032708640a974a983978391838173a0738073975376536453a0726072a37153717031) = box27686_4_gram882_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x6372763263717680637086b960a996b861a5a685a974978385738073975376929672607287a185719541983192a032708640a974a983978391838173a0738073975376536453a0726072a37153717031 box27686_4_gram882_run0_eq (box27686_4_gram882_run32_eq)

def box27686_4_gram882 : Tree 12 := .close 40 0x6372763263717680637086b960a996b861a5a685a974978385738073975376929672607287a185719541983192a032708640a974a983978391838173a0738073975376536453a0726072a37153717031
private theorem box27686_4_gram882_checked : box27686_4_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram881_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram882_run (by decide +kernel)

private def box27686_4_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram881_right.bind (run row27686Orientation.signs 29 0x86b996b898b6867585737692967287a185719831923192a08640213086b932a791838173a073807397539672a072a971a3715371973170313270))).map Grid.toRows)
private def box27686_4_gram883_run0 : Option (Grid 12) := box27686_4_gram883_run0Rows.map Grid.ofRows
private theorem box27686_4_gram883_run0_eq : (box27686_4_gram881_right.bind (run row27686Orientation.signs 29 0x86b996b898b6867585737692967287a185719831923192a08640213086b932a791838173a073807397539672a072a971a3715371973170313270)) = box27686_4_gram883_run0 := by decide +kernel

private theorem box27686_4_gram883_run : box27686_4_gram881_right.bind (run row27686Orientation.signs 29 0x86b996b898b6867585737692967287a185719831923192a08640213086b932a791838173a073807397539672a072a971a3715371973170313270) = box27686_4_gram883_run0 :=
  box27686_4_gram883_run0_eq

def box27686_4_gram883 : Tree 12 := .close 29 0x86b996b898b6867585737692967287a185719831923192a08640213086b932a791838173a073807397539672a072a971a3715371973170313270
private theorem box27686_4_gram883_checked : box27686_4_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram881_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram883_run (by decide +kernel)

def box27686_4_gram881 : Tree 12 := .split 73 0x632096b821a7978376929672405192a043909840864096b86453a072607250a1a9716371a271405195418640632021a761a5a68597832173807397536472a07287a184a142a150a1857154715371a2717651405195419831503121a032709840864021a7a98391838173a073807350736453a072607287a175a184a19871a4715471a371637153714371a271765197317031 3 7 (113935214717744) box27686_4_gram882 box27686_4_gram883
private theorem box27686_4_gram881_checked : box27686_4_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram879_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram881_run box27686_4_gram881_left_eq box27686_4_gram881_right_eq box27686_4_gram882_checked box27686_4_gram883_checked

def box27686_4_gram879 : Tree 12 := .split 12 0x849063208473a081405181738073507375a154a150a1a471 1 7 (-24995229041105) box27686_4_gram880 box27686_4_gram881
private theorem box27686_4_gram879_checked : box27686_4_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram875_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram879_run box27686_4_gram879_left_eq box27686_4_gram879_right_eq box27686_4_gram880_checked box27686_4_gram881_checked

def box27686_4_gram875 : Tree 12 := .split 4 0x2173327098307031 1 10 (74802887105747) box27686_4_gram876 box27686_4_gram879
private theorem box27686_4_gram875_checked : box27686_4_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram874_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram875_run box27686_4_gram875_left_eq box27686_4_gram875_right_eq box27686_4_gram876_checked box27686_4_gram879_checked

private def box27686_4_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram874_right.bind (run row27686Orientation.signs 32 0x8473b781408192a04390b183847321734081a271439032706320b398b1978473217370814081a971857198319731903184904390a9803270b78397839183847381738073607287a1b781a0817081983190314031b0a882a79183817380735073987163714371973187317031))).map Grid.toRows)
private def box27686_4_gram884_run0 : Option (Grid 12) := box27686_4_gram884_run0Rows.map Grid.ofRows
private theorem box27686_4_gram884_run0_eq : (box27686_4_gram874_right.bind (run row27686Orientation.signs 32 0x8473b781408192a04390b183847321734081a271439032706320b398b1978473217370814081a971857198319731903184904390a9803270b78397839183847381738073607287a1b781a0817081983190314031b0a882a79183817380735073987163714371973187317031)) = box27686_4_gram884_run0 := by decide +kernel

private def box27686_4_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram884_run0.bind (run row27686Orientation.signs 22 0x8473b781408192a04390b183847321734081a271439032706320b398b1978473217370814081a97185719831))).map Grid.toRows)
private def box27686_4_gram884_run32 : Option (Grid 12) := box27686_4_gram884_run32Rows.map Grid.ofRows
private theorem box27686_4_gram884_run32_eq : (box27686_4_gram884_run0.bind (run row27686Orientation.signs 22 0x8473b781408192a04390b183847321734081a271439032706320b398b1978473217370814081a97185719831)) = box27686_4_gram884_run32 := by decide +kernel

private theorem box27686_4_gram884_run : box27686_4_gram874_right.bind (run row27686Orientation.signs 54 0x8473b781408192a04390b183847321734081a271439032706320b398b1978473217370814081a971857198319731903184904390a9803270b78397839183847381738073607287a1b781a0817081983190314031b0a882a79183817380735073987163714371973187317031) = box27686_4_gram884_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8473b781408192a04390b183847321734081a271439032706320b398b1978473217370814081a971857198319731903184904390a9803270b78397839183847381738073607287a1b781a0817081983190314031b0a882a79183817380735073987163714371973187317031 box27686_4_gram884_run0_eq (box27686_4_gram884_run32_eq)

private def box27686_4_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram884_run32 0 0 1 10 (74802887105747) false).map Grid.toRows)
private def box27686_4_gram884_left : Option (Grid 12) := box27686_4_gram884_leftRows.map Grid.ofRows
private theorem box27686_4_gram884_left_eq : splitChild? row27686Orientation.signs box27686_4_gram884_run32 0 0 1 10 (74802887105747) false = box27686_4_gram884_left := by decide +kernel

private def box27686_4_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram884_run32 0 0 1 10 (74802887105747) true).map Grid.toRows)
private def box27686_4_gram884_right : Option (Grid 12) := box27686_4_gram884_rightRows.map Grid.ofRows
private theorem box27686_4_gram884_right_eq : splitChild? row27686Orientation.signs box27686_4_gram884_run32 0 0 1 10 (74802887105747) true = box27686_4_gram884_right := by decide +kernel

private def box27686_4_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram884_left.bind (run row27686Orientation.signs 32 0x6051619096806180862086b960a996b8a685a9839672607285a150a1a381a081a9717651983197318031703192a0a9808640a38761a5a68591837183827381738073645387a185a175a184a154a1a481a0814081a971a471a2718490))).map Grid.toRows)
private def box27686_4_gram885_run0 : Option (Grid 12) := box27686_4_gram885_run0Rows.map Grid.ofRows
private theorem box27686_4_gram885_run0_eq : (box27686_4_gram884_left.bind (run row27686Orientation.signs 32 0x6051619096806180862086b960a996b8a685a9839672607285a150a1a381a081a9717651983197318031703192a0a9808640a38761a5a68591837183827381738073645387a185a175a184a154a1a481a0814081a971a471a2718490)) = box27686_4_gram885_run0 := by decide +kernel

private def box27686_4_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram885_run0.bind (run row27686Orientation.signs 14 0x6051619096806180862086b960a996b8a685a9839672607285a150a1))).map Grid.toRows)
private def box27686_4_gram885_run32 : Option (Grid 12) := box27686_4_gram885_run32Rows.map Grid.ofRows
private theorem box27686_4_gram885_run32_eq : (box27686_4_gram885_run0.bind (run row27686Orientation.signs 14 0x6051619096806180862086b960a996b8a685a9839672607285a150a1)) = box27686_4_gram885_run32 := by decide +kernel

private theorem box27686_4_gram885_run : box27686_4_gram884_left.bind (run row27686Orientation.signs 46 0x6051619096806180862086b960a996b8a685a9839672607285a150a1a381a081a9717651983197318031703192a0a9808640a38761a5a68591837183827381738073645387a185a175a184a154a1a481a0814081a971a471a2718490) = box27686_4_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x6051619096806180862086b960a996b8a685a9839672607285a150a1a381a081a9717651983197318031703192a0a9808640a38761a5a68591837183827381738073645387a185a175a184a154a1a481a0814081a971a471a2718490 box27686_4_gram885_run0_eq (box27686_4_gram885_run32_eq)

def box27686_4_gram885 : Tree 12 := .close 46 0x6051619096806180862086b960a996b8a685a9839672607285a150a1a381a081a9717651983197318031703192a0a9808640a38761a5a68591837183827381738073645387a185a175a184a154a1a481a0814081a971a471a2718490
private theorem box27686_4_gram885_checked : box27686_4_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram884_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram885_run (by decide +kernel)

private def box27686_4_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram884_right.bind (run row27686Orientation.signs 32 0x60b990b8b09896b776929672b0726072b781b28182717651983192a021a076b9b297b197b7929672b781a081a2719731903192a021a0a980b297b197978391838173807387a175a1a081a971a271))).map Grid.toRows)
private def box27686_4_gram886_run0 : Option (Grid 12) := box27686_4_gram886_run0Rows.map Grid.ofRows
private theorem box27686_4_gram886_run0_eq : (box27686_4_gram884_right.bind (run row27686Orientation.signs 32 0x60b990b8b09896b776929672b0726072b781b28182717651983192a021a076b9b297b197b7929672b781a081a2719731903192a021a0a980b297b197978391838173807387a175a1a081a971a271)) = box27686_4_gram886_run0 := by decide +kernel

private def box27686_4_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram886_run0.bind (run row27686Orientation.signs 7 0x60b990b8b09896b776929672b072))).map Grid.toRows)
private def box27686_4_gram886_run32 : Option (Grid 12) := box27686_4_gram886_run32Rows.map Grid.ofRows
private theorem box27686_4_gram886_run32_eq : (box27686_4_gram886_run0.bind (run row27686Orientation.signs 7 0x60b990b8b09896b776929672b072)) = box27686_4_gram886_run32 := by decide +kernel

private theorem box27686_4_gram886_run : box27686_4_gram884_right.bind (run row27686Orientation.signs 39 0x60b990b8b09896b776929672b0726072b781b28182717651983192a021a076b9b297b197b7929672b781a081a2719731903192a021a0a980b297b197978391838173807387a175a1a081a971a271) = box27686_4_gram886_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x60b990b8b09896b776929672b0726072b781b28182717651983192a021a076b9b297b197b7929672b781a081a2719731903192a021a0a980b297b197978391838173807387a175a1a081a971a271 box27686_4_gram886_run0_eq (box27686_4_gram886_run32_eq)

def box27686_4_gram886 : Tree 12 := .close 39 0x60b990b8b09896b776929672b0726072b781b28182717651983192a021a076b9b297b197b7929672b781a081a2719731903192a021a0a980b297b197978391838173807387a175a1a081a971a271
private theorem box27686_4_gram886_checked : box27686_4_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram884_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram886_run (by decide +kernel)

def box27686_4_gram884 : Tree 12 := .split 54 0x8473b781408192a04390b183847321734081a271439032706320b398b1978473217370814081a971857198319731903184904390a9803270b78397839183847381738073607287a1b781a0817081983190314031b0a882a79183817380735073987163714371973187317031 1 10 (74802887105747) box27686_4_gram885 box27686_4_gram886
private theorem box27686_4_gram884_checked : box27686_4_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram874_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram884_run box27686_4_gram884_left_eq box27686_4_gram884_right_eq box27686_4_gram885_checked box27686_4_gram886_checked

def box27686_4_gram874 : Tree 12 := .split 8 0x9230a081765181738073914375a14371 3 7 (119986965263617) box27686_4_gram875 box27686_4_gram884
private theorem box27686_4_gram874_checked : box27686_4_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram872_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram874_run box27686_4_gram874_left_eq box27686_4_gram874_right_eq box27686_4_gram875_checked box27686_4_gram884_checked

def box27686_4_gram872 : Tree 12 := .split 6 0xa287a08770838273807387a1 1 7 (-34236928158324) box27686_4_gram873 box27686_4_gram874
theorem box27686_4_gram872_checked : box27686_4_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram871_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram872_run box27686_4_gram872_left_eq box27686_4_gram872_right_eq box27686_4_gram873_checked box27686_4_gram874_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
