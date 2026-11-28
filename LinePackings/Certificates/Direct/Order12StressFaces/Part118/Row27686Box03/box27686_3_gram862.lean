module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram861_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1))).map Grid.toRows)
private def box27686_3_gram862_run0 : Option (Grid 12) := box27686_3_gram862_run0Rows.map Grid.ofRows
private theorem box27686_3_gram862_run0_eq : (box27686_3_gram861_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1)) = box27686_3_gram862_run0 := by decide +kernel

private theorem box27686_3_gram862_run : box27686_3_gram861_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1) = box27686_3_gram862_run0 :=
  box27686_3_gram862_run0_eq

private def box27686_3_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram862_run0 0 0 1 7 (-33923925882866) false).map Grid.toRows)
private def box27686_3_gram862_left : Option (Grid 12) := box27686_3_gram862_leftRows.map Grid.ofRows
private theorem box27686_3_gram862_left_eq : splitChild? row27686Orientation.signs box27686_3_gram862_run0 0 0 1 7 (-33923925882866) false = box27686_3_gram862_left := by decide +kernel

private def box27686_3_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram862_run0 0 0 1 7 (-33923925882866) true).map Grid.toRows)
private def box27686_3_gram862_right : Option (Grid 12) := box27686_3_gram862_rightRows.map Grid.ofRows
private theorem box27686_3_gram862_right_eq : splitChild? row27686Orientation.signs box27686_3_gram862_run0 0 0 1 7 (-33923925882866) true = box27686_3_gram862_right := by decide +kernel

private def box27686_3_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram862_left.bind (run row27686Orientation.signs 12 0x9084408184718490984084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_3_gram863_run0 : Option (Grid 12) := box27686_3_gram863_run0Rows.map Grid.ofRows
private theorem box27686_3_gram863_run0_eq : (box27686_3_gram862_left.bind (run row27686Orientation.signs 12 0x9084408184718490984084a78173807387a1a47187317031)) = box27686_3_gram863_run0 := by decide +kernel

private theorem box27686_3_gram863_run : box27686_3_gram862_left.bind (run row27686Orientation.signs 12 0x9084408184718490984084a78173807387a1a47187317031) = box27686_3_gram863_run0 :=
  box27686_3_gram863_run0_eq

def box27686_3_gram863 : Tree 12 := .close 12 0x9084408184718490984084a78173807387a1a47187317031
private theorem box27686_3_gram863_checked : box27686_3_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram862_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram863_run (by decide +kernel)

private def box27686_3_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram862_right.bind (run row27686Orientation.signs 7 0x9230a08176518073914375a14371))).map Grid.toRows)
private def box27686_3_gram864_run0 : Option (Grid 12) := box27686_3_gram864_run0Rows.map Grid.ofRows
private theorem box27686_3_gram864_run0_eq : (box27686_3_gram862_right.bind (run row27686Orientation.signs 7 0x9230a08176518073914375a14371)) = box27686_3_gram864_run0 := by decide +kernel

private theorem box27686_3_gram864_run : box27686_3_gram862_right.bind (run row27686Orientation.signs 7 0x9230a08176518073914375a14371) = box27686_3_gram864_run0 :=
  box27686_3_gram864_run0_eq

private def box27686_3_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram864_run0 0 0 3 7 (119708405723626) false).map Grid.toRows)
private def box27686_3_gram864_left : Option (Grid 12) := box27686_3_gram864_leftRows.map Grid.ofRows
private theorem box27686_3_gram864_left_eq : splitChild? row27686Orientation.signs box27686_3_gram864_run0 0 0 3 7 (119708405723626) false = box27686_3_gram864_left := by decide +kernel

private def box27686_3_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram864_run0 0 0 3 7 (119708405723626) true).map Grid.toRows)
private def box27686_3_gram864_right : Option (Grid 12) := box27686_3_gram864_rightRows.map Grid.ofRows
private theorem box27686_3_gram864_right_eq : splitChild? row27686Orientation.signs box27686_3_gram864_run0 0 0 3 7 (119708405723626) true = box27686_3_gram864_right := by decide +kernel

private def box27686_3_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram864_left.bind (run row27686Orientation.signs 4 0x2173327098307031))).map Grid.toRows)
private def box27686_3_gram865_run0 : Option (Grid 12) := box27686_3_gram865_run0Rows.map Grid.ofRows
private theorem box27686_3_gram865_run0_eq : (box27686_3_gram864_left.bind (run row27686Orientation.signs 4 0x2173327098307031)) = box27686_3_gram865_run0 := by decide +kernel

private theorem box27686_3_gram865_run : box27686_3_gram864_left.bind (run row27686Orientation.signs 4 0x2173327098307031) = box27686_3_gram865_run0 :=
  box27686_3_gram865_run0_eq

private def box27686_3_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram865_run0 0 0 1 10 (74376222546300) false).map Grid.toRows)
private def box27686_3_gram865_left : Option (Grid 12) := box27686_3_gram865_leftRows.map Grid.ofRows
private theorem box27686_3_gram865_left_eq : splitChild? row27686Orientation.signs box27686_3_gram865_run0 0 0 1 10 (74376222546300) false = box27686_3_gram865_left := by decide +kernel

private def box27686_3_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram865_run0 0 0 1 10 (74376222546300) true).map Grid.toRows)
private def box27686_3_gram865_right : Option (Grid 12) := box27686_3_gram865_rightRows.map Grid.ofRows
private theorem box27686_3_gram865_right_eq : splitChild? row27686Orientation.signs box27686_3_gram865_run0 0 0 1 10 (74376222546300) true = box27686_3_gram865_right := by decide +kernel

private def box27686_3_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram865_left.bind (run row27686Orientation.signs 32 0x607276536320b1976072b781b1977653b781b1838490439032706320b3989831903192a061a5a685a97497839183817387a185a1a08170814081983132708640b193b783918381738073607287a184a17081408153717651645184909830b3a8a983857384738173807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_3_gram866_run0 : Option (Grid 12) := box27686_3_gram866_run0Rows.map Grid.ofRows
private theorem box27686_3_gram866_run0_eq : (box27686_3_gram865_left.bind (run row27686Orientation.signs 32 0x607276536320b1976072b781b1977653b781b1838490439032706320b3989831903192a061a5a685a97497839183817387a185a1a08170814081983132708640b193b783918381738073607287a184a17081408153717651645184909830b3a8a983857384738173807387a175a154a1a471a371a271)) = box27686_3_gram866_run0 := by decide +kernel

private def box27686_3_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram866_run0.bind (run row27686Orientation.signs 27 0x607276536320b1976072b781b1977653b781b1838490439032706320b3989831903192a061a5a685a97497839183817387a185a1a081))).map Grid.toRows)
private def box27686_3_gram866_run32 : Option (Grid 12) := box27686_3_gram866_run32Rows.map Grid.ofRows
private theorem box27686_3_gram866_run32_eq : (box27686_3_gram866_run0.bind (run row27686Orientation.signs 27 0x607276536320b1976072b781b1977653b781b1838490439032706320b3989831903192a061a5a685a97497839183817387a185a1a081)) = box27686_3_gram866_run32 := by decide +kernel

private theorem box27686_3_gram866_run : box27686_3_gram865_left.bind (run row27686Orientation.signs 59 0x607276536320b1976072b781b1977653b781b1838490439032706320b3989831903192a061a5a685a97497839183817387a185a1a08170814081983132708640b193b783918381738073607287a184a17081408153717651645184909830b3a8a983857384738173807387a175a154a1a471a371a271) = box27686_3_gram866_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x607276536320b1976072b781b1977653b781b1838490439032706320b3989831903192a061a5a685a97497839183817387a185a1a08170814081983132708640b193b783918381738073607287a184a17081408153717651645184909830b3a8a983857384738173807387a175a154a1a471a371a271 box27686_3_gram866_run0_eq (box27686_3_gram866_run32_eq)

private def box27686_3_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram866_run32 0 0 1 7 (-24570407758657) false).map Grid.toRows)
private def box27686_3_gram866_left : Option (Grid 12) := box27686_3_gram866_leftRows.map Grid.ofRows
private theorem box27686_3_gram866_left_eq : splitChild? row27686Orientation.signs box27686_3_gram866_run32 0 0 1 7 (-24570407758657) false = box27686_3_gram866_left := by decide +kernel

private def box27686_3_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram866_run32 0 0 1 7 (-24570407758657) true).map Grid.toRows)
private def box27686_3_gram866_right : Option (Grid 12) := box27686_3_gram866_rightRows.map Grid.ofRows
private theorem box27686_3_gram866_right_eq : splitChild? row27686Orientation.signs box27686_3_gram866_run32 0 0 1 7 (-24570407758657) true = box27686_3_gram866_right := by decide +kernel

private def box27686_3_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram866_left.bind (run row27686Orientation.signs 5 0x873181a4817484a1a471))).map Grid.toRows)
private def box27686_3_gram867_run0 : Option (Grid 12) := box27686_3_gram867_run0Rows.map Grid.ofRows
private theorem box27686_3_gram867_run0_eq : (box27686_3_gram866_left.bind (run row27686Orientation.signs 5 0x873181a4817484a1a471)) = box27686_3_gram867_run0 := by decide +kernel

private theorem box27686_3_gram867_run : box27686_3_gram866_left.bind (run row27686Orientation.signs 5 0x873181a4817484a1a471) = box27686_3_gram867_run0 :=
  box27686_3_gram867_run0_eq

def box27686_3_gram867 : Tree 12 := .close 5 0x873181a4817484a1a471
private theorem box27686_3_gram867_checked : box27686_3_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram866_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram867_run (by decide +kernel)

private def box27686_3_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram866_right.bind (run row27686Orientation.signs 32 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b65273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a371637153714371a2717651973170316320))).map Grid.toRows)
private def box27686_3_gram868_run0 : Option (Grid 12) := box27686_3_gram868_run0Rows.map Grid.ofRows
private theorem box27686_3_gram868_run0_eq : (box27686_3_gram866_right.bind (run row27686Orientation.signs 32 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b65273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a371637153714371a2717651973170316320)) = box27686_3_gram868_run0 := by decide +kernel

private def box27686_3_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram868_run0.bind (run row27686Orientation.signs 23 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b65273645396726072b78140818571547163715371))).map Grid.toRows)
private def box27686_3_gram868_run32 : Option (Grid 12) := box27686_3_gram868_run32Rows.map Grid.ofRows
private theorem box27686_3_gram868_run32_eq : (box27686_3_gram868_run0.bind (run row27686Orientation.signs 23 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b65273645396726072b78140818571547163715371)) = box27686_3_gram868_run32 := by decide +kernel

private theorem box27686_3_gram868_run : box27686_3_gram866_right.bind (run row27686Orientation.signs 55 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b65273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a371637153714371a2717651973170316320) = box27686_3_gram868_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b65273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a371637153714371a2717651973170316320 box27686_3_gram868_run0_eq (box27686_3_gram868_run32_eq)

def box27686_3_gram868 : Tree 12 := .close 55 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b65273645396726072b7814081857154716371537192a086406320b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a371637153714371a2717651973170316320
private theorem box27686_3_gram868_checked : box27686_3_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram866_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram868_run (by decide +kernel)

def box27686_3_gram866 : Tree 12 := .split 59 0x607276536320b1976072b781b1977653b781b1838490439032706320b3989831903192a061a5a685a97497839183817387a185a1a08170814081983132708640b193b783918381738073607287a184a17081408153717651645184909830b3a8a983857384738173807387a175a154a1a471a371a271 1 7 (-24570407758657) box27686_3_gram867 box27686_3_gram868
private theorem box27686_3_gram866_checked : box27686_3_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram865_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram866_run box27686_3_gram866_left_eq box27686_3_gram866_right_eq box27686_3_gram867_checked box27686_3_gram868_checked

private def box27686_3_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram865_right.bind (run row27686Orientation.signs 11 0x6320847360724051849081738073507375a154a1a471))).map Grid.toRows)
private def box27686_3_gram869_run0 : Option (Grid 12) := box27686_3_gram869_run0Rows.map Grid.ofRows
private theorem box27686_3_gram869_run0_eq : (box27686_3_gram865_right.bind (run row27686Orientation.signs 11 0x6320847360724051849081738073507375a154a1a471)) = box27686_3_gram869_run0 := by decide +kernel

private theorem box27686_3_gram869_run : box27686_3_gram865_right.bind (run row27686Orientation.signs 11 0x6320847360724051849081738073507375a154a1a471) = box27686_3_gram869_run0 :=
  box27686_3_gram869_run0_eq

private def box27686_3_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram869_run0 0 0 1 7 (-24570407758657) false).map Grid.toRows)
private def box27686_3_gram869_left : Option (Grid 12) := box27686_3_gram869_leftRows.map Grid.ofRows
private theorem box27686_3_gram869_left_eq : splitChild? row27686Orientation.signs box27686_3_gram869_run0 0 0 1 7 (-24570407758657) false = box27686_3_gram869_left := by decide +kernel

private def box27686_3_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram869_run0 0 0 1 7 (-24570407758657) true).map Grid.toRows)
private def box27686_3_gram869_right : Option (Grid 12) := box27686_3_gram869_rightRows.map Grid.ofRows
private theorem box27686_3_gram869_right_eq : splitChild? row27686Orientation.signs box27686_3_gram869_run0 0 0 1 7 (-24570407758657) true = box27686_3_gram869_right := by decide +kernel

private def box27686_3_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram869_left.bind (run row27686Orientation.signs 32 0x643164806180632086b960a996b861a5a68598439672647242a14081857184714371a2717651a94197418741854192a021a084903270a940864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_3_gram870_run0 : Option (Grid 12) := box27686_3_gram870_run0Rows.map Grid.ofRows
private theorem box27686_3_gram870_run0_eq : (box27686_3_gram869_left.bind (run row27686Orientation.signs 32 0x643164806180632086b960a996b861a5a68598439672647242a14081857184714371a2717651a94197418741854192a021a084903270a940864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031)) = box27686_3_gram870_run0 := by decide +kernel

private def box27686_3_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram870_run0.bind (run row27686Orientation.signs 24 0x643164806180632086b960a996b861a5a68598439672647242a14081857184714371a2717651a94197418741854192a0))).map Grid.toRows)
private def box27686_3_gram870_run32 : Option (Grid 12) := box27686_3_gram870_run32Rows.map Grid.ofRows
private theorem box27686_3_gram870_run32_eq : (box27686_3_gram870_run0.bind (run row27686Orientation.signs 24 0x643164806180632086b960a996b861a5a68598439672647242a14081857184714371a2717651a94197418741854192a0)) = box27686_3_gram870_run32 := by decide +kernel

private theorem box27686_3_gram870_run : box27686_3_gram869_left.bind (run row27686Orientation.signs 56 0x643164806180632086b960a996b861a5a68598439672647242a14081857184714371a2717651a94197418741854192a021a084903270a940864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031) = box27686_3_gram870_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x643164806180632086b960a996b861a5a68598439672647242a14081857184714371a2717651a94197418741854192a021a084903270a940864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031 box27686_3_gram870_run0_eq (box27686_3_gram870_run32_eq)

def box27686_3_gram870 : Tree 12 := .close 56 0x643164806180632086b960a996b861a5a68598439672647242a14081857184714371a2717651a94197418741854192a021a084903270a940864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031
private theorem box27686_3_gram870_checked : box27686_3_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram869_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram870_run (by decide +kernel)

private def box27686_3_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram869_right.bind (run row27686Orientation.signs 32 0x96b8864021a7978364536072a271405143909840765387a184a150a1637140519541503192a0632021a764a561a5a6859183817321738073a072607287a150a1a971857154715371a271765121a032709840864021a7a9838173a0736453a07287a175a184a1a4715471a37163714371a27197317031))).map Grid.toRows)
private def box27686_3_gram871_run0 : Option (Grid 12) := box27686_3_gram871_run0Rows.map Grid.ofRows
private theorem box27686_3_gram871_run0_eq : (box27686_3_gram869_right.bind (run row27686Orientation.signs 32 0x96b8864021a7978364536072a271405143909840765387a184a150a1637140519541503192a0632021a764a561a5a6859183817321738073a072607287a150a1a971857154715371a271765121a032709840864021a7a9838173a0736453a07287a175a184a1a4715471a37163714371a27197317031)) = box27686_3_gram871_run0 := by decide +kernel

private def box27686_3_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram871_run0.bind (run row27686Orientation.signs 27 0x96b8864021a7978364536072a271405143909840765387a184a150a1637140519541503192a0632021a764a561a5a685918381732173))).map Grid.toRows)
private def box27686_3_gram871_run32 : Option (Grid 12) := box27686_3_gram871_run32Rows.map Grid.ofRows
private theorem box27686_3_gram871_run32_eq : (box27686_3_gram871_run0.bind (run row27686Orientation.signs 27 0x96b8864021a7978364536072a271405143909840765387a184a150a1637140519541503192a0632021a764a561a5a685918381732173)) = box27686_3_gram871_run32 := by decide +kernel

private theorem box27686_3_gram871_run : box27686_3_gram869_right.bind (run row27686Orientation.signs 59 0x96b8864021a7978364536072a271405143909840765387a184a150a1637140519541503192a0632021a764a561a5a6859183817321738073a072607287a150a1a971857154715371a271765121a032709840864021a7a9838173a0736453a07287a175a184a1a4715471a37163714371a27197317031) = box27686_3_gram871_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x96b8864021a7978364536072a271405143909840765387a184a150a1637140519541503192a0632021a764a561a5a6859183817321738073a072607287a150a1a971857154715371a271765121a032709840864021a7a9838173a0736453a07287a175a184a1a4715471a37163714371a27197317031 box27686_3_gram871_run0_eq (box27686_3_gram871_run32_eq)

private def box27686_3_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram871_run32 0 0 3 7 (113649952207287) false).map Grid.toRows)
private def box27686_3_gram871_left : Option (Grid 12) := box27686_3_gram871_leftRows.map Grid.ofRows
private theorem box27686_3_gram871_left_eq : splitChild? row27686Orientation.signs box27686_3_gram871_run32 0 0 3 7 (113649952207287) false = box27686_3_gram871_left := by decide +kernel

private def box27686_3_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram871_run32 0 0 3 7 (113649952207287) true).map Grid.toRows)
private def box27686_3_gram871_right : Option (Grid 12) := box27686_3_gram871_rightRows.map Grid.ofRows
private theorem box27686_3_gram871_right_eq : splitChild? row27686Orientation.signs box27686_3_gram871_run32 0 0 3 7 (113649952207287) true = box27686_3_gram871_right := by decide +kernel

private def box27686_3_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram871_left.bind (run row27686Orientation.signs 29 0x7062768086b960a996b8a974978396726072983192a08640a685a974a9839783918385738173a0738073975376536453a0726072a37153717031))).map Grid.toRows)
private def box27686_3_gram872_run0 : Option (Grid 12) := box27686_3_gram872_run0Rows.map Grid.ofRows
private theorem box27686_3_gram872_run0_eq : (box27686_3_gram871_left.bind (run row27686Orientation.signs 29 0x7062768086b960a996b8a974978396726072983192a08640a685a974a9839783918385738173a0738073975376536453a0726072a37153717031)) = box27686_3_gram872_run0 := by decide +kernel

private theorem box27686_3_gram872_run : box27686_3_gram871_left.bind (run row27686Orientation.signs 29 0x7062768086b960a996b8a974978396726072983192a08640a685a974a9839783918385738173a0738073975376536453a0726072a37153717031) = box27686_3_gram872_run0 :=
  box27686_3_gram872_run0_eq

def box27686_3_gram872 : Tree 12 := .close 29 0x7062768086b960a996b8a974978396726072983192a08640a685a974a9839783918385738173a0738073975376536453a0726072a37153717031
private theorem box27686_3_gram872_checked : box27686_3_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram871_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram872_run (by decide +kernel)

private def box27686_3_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram871_right.bind (run row27686Orientation.signs 31 0x86b996b898b6867585737692967287a185719831923192a08640213086b932a791838173a0738073975364539672a072a971a37163715371973170313270))).map Grid.toRows)
private def box27686_3_gram873_run0 : Option (Grid 12) := box27686_3_gram873_run0Rows.map Grid.ofRows
private theorem box27686_3_gram873_run0_eq : (box27686_3_gram871_right.bind (run row27686Orientation.signs 31 0x86b996b898b6867585737692967287a185719831923192a08640213086b932a791838173a0738073975364539672a072a971a37163715371973170313270)) = box27686_3_gram873_run0 := by decide +kernel

private theorem box27686_3_gram873_run : box27686_3_gram871_right.bind (run row27686Orientation.signs 31 0x86b996b898b6867585737692967287a185719831923192a08640213086b932a791838173a0738073975364539672a072a971a37163715371973170313270) = box27686_3_gram873_run0 :=
  box27686_3_gram873_run0_eq

def box27686_3_gram873 : Tree 12 := .close 31 0x86b996b898b6867585737692967287a185719831923192a08640213086b932a791838173a0738073975364539672a072a971a37163715371973170313270
private theorem box27686_3_gram873_checked : box27686_3_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram871_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram873_run (by decide +kernel)

def box27686_3_gram871 : Tree 12 := .split 59 0x96b8864021a7978364536072a271405143909840765387a184a150a1637140519541503192a0632021a764a561a5a6859183817321738073a072607287a150a1a971857154715371a271765121a032709840864021a7a9838173a0736453a07287a175a184a1a4715471a37163714371a27197317031 3 7 (113649952207287) box27686_3_gram872 box27686_3_gram873
private theorem box27686_3_gram871_checked : box27686_3_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram869_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram871_run box27686_3_gram871_left_eq box27686_3_gram871_right_eq box27686_3_gram872_checked box27686_3_gram873_checked

def box27686_3_gram869 : Tree 12 := .split 11 0x6320847360724051849081738073507375a154a1a471 1 7 (-24570407758657) box27686_3_gram870 box27686_3_gram871
private theorem box27686_3_gram869_checked : box27686_3_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram865_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram869_run box27686_3_gram869_left_eq box27686_3_gram869_right_eq box27686_3_gram870_checked box27686_3_gram871_checked

def box27686_3_gram865 : Tree 12 := .split 4 0x2173327098307031 1 10 (74376222546300) box27686_3_gram866 box27686_3_gram869
private theorem box27686_3_gram865_checked : box27686_3_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram864_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram865_run box27686_3_gram865_left_eq box27686_3_gram865_right_eq box27686_3_gram866_checked box27686_3_gram869_checked

private def box27686_3_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram864_right.bind (run row27686Orientation.signs 32 0xb78198319731903192a0a9806320b1979783b183918384738173217387a1b781a0817081a9718571a271983197314390a980b1803270b398b098b197b78397839183817321738073607287a1b781708198319731903140313270b0a882a7918381738073987163714371973187317031))).map Grid.toRows)
private def box27686_3_gram874_run0 : Option (Grid 12) := box27686_3_gram874_run0Rows.map Grid.ofRows
private theorem box27686_3_gram874_run0_eq : (box27686_3_gram864_right.bind (run row27686Orientation.signs 32 0xb78198319731903192a0a9806320b1979783b183918384738173217387a1b781a0817081a9718571a271983197314390a980b1803270b398b098b197b78397839183817321738073607287a1b781708198319731903140313270b0a882a7918381738073987163714371973187317031)) = box27686_3_gram874_run0 := by decide +kernel

private def box27686_3_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram874_run0.bind (run row27686Orientation.signs 24 0xb78198319731903192a0a9806320b1979783b183918384738173217387a1b781a0817081a9718571a271983197314390))).map Grid.toRows)
private def box27686_3_gram874_run32 : Option (Grid 12) := box27686_3_gram874_run32Rows.map Grid.ofRows
private theorem box27686_3_gram874_run32_eq : (box27686_3_gram874_run0.bind (run row27686Orientation.signs 24 0xb78198319731903192a0a9806320b1979783b183918384738173217387a1b781a0817081a9718571a271983197314390)) = box27686_3_gram874_run32 := by decide +kernel

private theorem box27686_3_gram874_run : box27686_3_gram864_right.bind (run row27686Orientation.signs 56 0xb78198319731903192a0a9806320b1979783b183918384738173217387a1b781a0817081a9718571a271983197314390a980b1803270b398b098b197b78397839183817321738073607287a1b781708198319731903140313270b0a882a7918381738073987163714371973187317031) = box27686_3_gram874_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb78198319731903192a0a9806320b1979783b183918384738173217387a1b781a0817081a9718571a271983197314390a980b1803270b398b098b197b78397839183817321738073607287a1b781708198319731903140313270b0a882a7918381738073987163714371973187317031 box27686_3_gram874_run0_eq (box27686_3_gram874_run32_eq)

private def box27686_3_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram874_run32 0 0 1 10 (74376222546300) false).map Grid.toRows)
private def box27686_3_gram874_left : Option (Grid 12) := box27686_3_gram874_leftRows.map Grid.ofRows
private theorem box27686_3_gram874_left_eq : splitChild? row27686Orientation.signs box27686_3_gram874_run32 0 0 1 10 (74376222546300) false = box27686_3_gram874_left := by decide +kernel

private def box27686_3_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram874_run32 0 0 1 10 (74376222546300) true).map Grid.toRows)
private def box27686_3_gram874_right : Option (Grid 12) := box27686_3_gram874_rightRows.map Grid.ofRows
private theorem box27686_3_gram874_right_eq : splitChild? row27686Orientation.signs box27686_3_gram874_run32 0 0 1 10 (74376222546300) true = box27686_3_gram874_right := by decide +kernel

private def box27686_3_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram874_left.bind (run row27686Orientation.signs 32 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a97198319731803192a08640b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490))).map Grid.toRows)
private def box27686_3_gram875_run0 : Option (Grid 12) := box27686_3_gram875_run0Rows.map Grid.ofRows
private theorem box27686_3_gram875_run0_eq : (box27686_3_gram874_left.bind (run row27686Orientation.signs 32 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a97198319731803192a08640b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490)) = box27686_3_gram875_run0 := by decide +kernel

private def box27686_3_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram875_run0.bind (run row27686Orientation.signs 16 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672))).map Grid.toRows)
private def box27686_3_gram875_run32 : Option (Grid 12) := box27686_3_gram875_run32Rows.map Grid.ofRows
private theorem box27686_3_gram875_run32_eq : (box27686_3_gram875_run0.bind (run row27686Orientation.signs 16 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672)) = box27686_3_gram875_run32 := by decide +kernel

private theorem box27686_3_gram875_run : box27686_3_gram874_left.bind (run row27686Orientation.signs 48 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a97198319731803192a08640b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490) = box27686_3_gram875_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a97198319731803192a08640b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490 box27686_3_gram875_run0_eq (box27686_3_gram875_run32_eq)

def box27686_3_gram875 : Tree 12 := .close 48 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a97198319731803192a08640b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490
private theorem box27686_3_gram875_checked : box27686_3_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram874_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram875_run (by decide +kernel)

private def box27686_3_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram874_right.bind (run row27686Orientation.signs 32 0x60b990b8b09896b776929672b0726072b781b281b27182717651983192a021a0a98076b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a175a154a1a0814081a971a471a2718490))).map Grid.toRows)
private def box27686_3_gram876_run0 : Option (Grid 12) := box27686_3_gram876_run0Rows.map Grid.ofRows
private theorem box27686_3_gram876_run0_eq : (box27686_3_gram874_right.bind (run row27686Orientation.signs 32 0x60b990b8b09896b776929672b0726072b781b281b27182717651983192a021a0a98076b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a175a154a1a0814081a971a471a2718490)) = box27686_3_gram876_run0 := by decide +kernel

private def box27686_3_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram876_run0.bind (run row27686Orientation.signs 26 0x60b990b8b09896b776929672b0726072b781b281b27182717651983192a021a0a98076b9b297b19761a5a6859783918381738073))).map Grid.toRows)
private def box27686_3_gram876_run32 : Option (Grid 12) := box27686_3_gram876_run32Rows.map Grid.ofRows
private theorem box27686_3_gram876_run32_eq : (box27686_3_gram876_run0.bind (run row27686Orientation.signs 26 0x60b990b8b09896b776929672b0726072b781b281b27182717651983192a021a0a98076b9b297b19761a5a6859783918381738073)) = box27686_3_gram876_run32 := by decide +kernel

private theorem box27686_3_gram876_run : box27686_3_gram874_right.bind (run row27686Orientation.signs 58 0x60b990b8b09896b776929672b0726072b781b281b27182717651983192a021a0a98076b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a175a154a1a0814081a971a471a2718490) = box27686_3_gram876_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x60b990b8b09896b776929672b0726072b781b281b27182717651983192a021a0a98076b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a175a154a1a0814081a971a471a2718490 box27686_3_gram876_run0_eq (box27686_3_gram876_run32_eq)

def box27686_3_gram876 : Tree 12 := .close 58 0x60b990b8b09896b776929672b0726072b781b281b27182717651983192a021a0a98076b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a175a154a1a0814081a971a471a2718490
private theorem box27686_3_gram876_checked : box27686_3_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram874_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram876_run (by decide +kernel)

def box27686_3_gram874 : Tree 12 := .split 56 0xb78198319731903192a0a9806320b1979783b183918384738173217387a1b781a0817081a9718571a271983197314390a980b1803270b398b098b197b78397839183817321738073607287a1b781708198319731903140313270b0a882a7918381738073987163714371973187317031 1 10 (74376222546300) box27686_3_gram875 box27686_3_gram876
private theorem box27686_3_gram874_checked : box27686_3_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram864_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram874_run box27686_3_gram874_left_eq box27686_3_gram874_right_eq box27686_3_gram875_checked box27686_3_gram876_checked

def box27686_3_gram864 : Tree 12 := .split 7 0x9230a08176518073914375a14371 3 7 (119708405723626) box27686_3_gram865 box27686_3_gram874
private theorem box27686_3_gram864_checked : box27686_3_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram862_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram864_run box27686_3_gram864_left_eq box27686_3_gram864_right_eq box27686_3_gram865_checked box27686_3_gram874_checked

def box27686_3_gram862 : Tree 12 := .split 6 0xa287a08770838273807387a1 1 7 (-33923925882866) box27686_3_gram863 box27686_3_gram864
theorem box27686_3_gram862_checked : box27686_3_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram861_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram862_run box27686_3_gram862_left_eq box27686_3_gram862_right_eq box27686_3_gram863_checked box27686_3_gram864_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
