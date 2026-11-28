module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram919_left.bind (run row27686Orientation.signs 6 0xa051a2878273507387a175a1))).map Grid.toRows)
private def box27686_5_gram920_run0 : Option (Grid 12) := box27686_5_gram920_run0Rows.map Grid.ofRows
private theorem box27686_5_gram920_run0_eq : (box27686_5_gram919_left.bind (run row27686Orientation.signs 6 0xa051a2878273507387a175a1)) = box27686_5_gram920_run0 := by decide +kernel

private theorem box27686_5_gram920_run : box27686_5_gram919_left.bind (run row27686Orientation.signs 6 0xa051a2878273507387a175a1) = box27686_5_gram920_run0 :=
  box27686_5_gram920_run0_eq

private def box27686_5_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram920_run0 0 0 1 7 (-34549226958885) false).map Grid.toRows)
private def box27686_5_gram920_left : Option (Grid 12) := box27686_5_gram920_leftRows.map Grid.ofRows
private theorem box27686_5_gram920_left_eq : splitChild? row27686Orientation.signs box27686_5_gram920_run0 0 0 1 7 (-34549226958885) false = box27686_5_gram920_left := by decide +kernel

private def box27686_5_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram920_run0 0 0 1 7 (-34549226958885) true).map Grid.toRows)
private def box27686_5_gram920_right : Option (Grid 12) := box27686_5_gram920_rightRows.map Grid.ofRows
private theorem box27686_5_gram920_right_eq : splitChild? row27686Orientation.signs box27686_5_gram920_run0 0 0 1 7 (-34549226958885) true = box27686_5_gram920_right := by decide +kernel

private def box27686_5_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram920_left.bind (run row27686Orientation.signs 12 0x8094408184718490984084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_5_gram921_run0 : Option (Grid 12) := box27686_5_gram921_run0Rows.map Grid.ofRows
private theorem box27686_5_gram921_run0_eq : (box27686_5_gram920_left.bind (run row27686Orientation.signs 12 0x8094408184718490984084a78173807387a1a47187317031)) = box27686_5_gram921_run0 := by decide +kernel

private theorem box27686_5_gram921_run : box27686_5_gram920_left.bind (run row27686Orientation.signs 12 0x8094408184718490984084a78173807387a1a47187317031) = box27686_5_gram921_run0 :=
  box27686_5_gram921_run0_eq

def box27686_5_gram921 : Tree 12 := .close 12 0x8094408184718490984084a78173807387a1a47187317031
private theorem box27686_5_gram921_checked : box27686_5_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram920_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram921_run (by decide +kernel)

private def box27686_5_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram920_right.bind (run row27686Orientation.signs 7 0x9230a08180739143437176517031))).map Grid.toRows)
private def box27686_5_gram922_run0 : Option (Grid 12) := box27686_5_gram922_run0Rows.map Grid.ofRows
private theorem box27686_5_gram922_run0_eq : (box27686_5_gram920_right.bind (run row27686Orientation.signs 7 0x9230a08180739143437176517031)) = box27686_5_gram922_run0 := by decide +kernel

private theorem box27686_5_gram922_run : box27686_5_gram920_right.bind (run row27686Orientation.signs 7 0x9230a08180739143437176517031) = box27686_5_gram922_run0 :=
  box27686_5_gram922_run0_eq

private def box27686_5_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram922_run0 0 0 3 7 (120265986946169) false).map Grid.toRows)
private def box27686_5_gram922_left : Option (Grid 12) := box27686_5_gram922_leftRows.map Grid.ofRows
private theorem box27686_5_gram922_left_eq : splitChild? row27686Orientation.signs box27686_5_gram922_run0 0 0 3 7 (120265986946169) false = box27686_5_gram922_left := by decide +kernel

private def box27686_5_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram922_run0 0 0 3 7 (120265986946169) true).map Grid.toRows)
private def box27686_5_gram922_right : Option (Grid 12) := box27686_5_gram922_rightRows.map Grid.ofRows
private theorem box27686_5_gram922_right_eq : splitChild? row27686Orientation.signs box27686_5_gram922_run0 0 0 3 7 (120265986946169) true = box27686_5_gram922_right := by decide +kernel

private def box27686_5_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram922_left.bind (run row27686Orientation.signs 4 0x2173327098307031))).map Grid.toRows)
private def box27686_5_gram923_run0 : Option (Grid 12) := box27686_5_gram923_run0Rows.map Grid.ofRows
private theorem box27686_5_gram923_run0_eq : (box27686_5_gram922_left.bind (run row27686Orientation.signs 4 0x2173327098307031)) = box27686_5_gram923_run0 := by decide +kernel

private theorem box27686_5_gram923_run : box27686_5_gram922_left.bind (run row27686Orientation.signs 4 0x2173327098307031) = box27686_5_gram923_run0 :=
  box27686_5_gram923_run0_eq

private def box27686_5_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram923_run0 0 0 1 10 (75229885023374) false).map Grid.toRows)
private def box27686_5_gram923_left : Option (Grid 12) := box27686_5_gram923_leftRows.map Grid.ofRows
private theorem box27686_5_gram923_left_eq : splitChild? row27686Orientation.signs box27686_5_gram923_run0 0 0 1 10 (75229885023374) false = box27686_5_gram923_left := by decide +kernel

private def box27686_5_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram923_run0 0 0 1 10 (75229885023374) true).map Grid.toRows)
private def box27686_5_gram923_right : Option (Grid 12) := box27686_5_gram923_rightRows.map Grid.ofRows
private theorem box27686_5_gram923_right_eq : splitChild? row27686Orientation.signs box27686_5_gram923_run0 0 0 1 10 (75229885023374) true = box27686_5_gram923_right := by decide +kernel

private def box27686_5_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram923_left.bind (run row27686Orientation.signs 32 0xb1976072b78192a0849061a5a685b183a08140819831903132708640b398a974978391838173807387a185a184a17081408164519831b193b783918381738073607287a1765184909830b3a8a983857384738173807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_5_gram924_run0 : Option (Grid 12) := box27686_5_gram924_run0Rows.map Grid.ofRows
private theorem box27686_5_gram924_run0_eq : (box27686_5_gram923_left.bind (run row27686Orientation.signs 32 0xb1976072b78192a0849061a5a685b183a08140819831903132708640b398a974978391838173807387a185a184a17081408164519831b193b783918381738073607287a1765184909830b3a8a983857384738173807387a175a154a1a471a371a271)) = box27686_5_gram924_run0 := by decide +kernel

private def box27686_5_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram924_run0.bind (run row27686Orientation.signs 17 0xb1976072b78192a0849061a5a685b183a08140819831903132708640b398a9749783))).map Grid.toRows)
private def box27686_5_gram924_run32 : Option (Grid 12) := box27686_5_gram924_run32Rows.map Grid.ofRows
private theorem box27686_5_gram924_run32_eq : (box27686_5_gram924_run0.bind (run row27686Orientation.signs 17 0xb1976072b78192a0849061a5a685b183a08140819831903132708640b398a9749783)) = box27686_5_gram924_run32 := by decide +kernel

private theorem box27686_5_gram924_run : box27686_5_gram923_left.bind (run row27686Orientation.signs 49 0xb1976072b78192a0849061a5a685b183a08140819831903132708640b398a974978391838173807387a185a184a17081408164519831b193b783918381738073607287a1765184909830b3a8a983857384738173807387a175a154a1a471a371a271) = box27686_5_gram924_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb1976072b78192a0849061a5a685b183a08140819831903132708640b398a974978391838173807387a185a184a17081408164519831b193b783918381738073607287a1765184909830b3a8a983857384738173807387a175a154a1a471a371a271 box27686_5_gram924_run0_eq (box27686_5_gram924_run32_eq)

private def box27686_5_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram924_run32 0 0 1 7 (-25419941028417) false).map Grid.toRows)
private def box27686_5_gram924_left : Option (Grid 12) := box27686_5_gram924_leftRows.map Grid.ofRows
private theorem box27686_5_gram924_left_eq : splitChild? row27686Orientation.signs box27686_5_gram924_run32 0 0 1 7 (-25419941028417) false = box27686_5_gram924_left := by decide +kernel

private def box27686_5_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram924_run32 0 0 1 7 (-25419941028417) true).map Grid.toRows)
private def box27686_5_gram924_right : Option (Grid 12) := box27686_5_gram924_rightRows.map Grid.ofRows
private theorem box27686_5_gram924_right_eq : splitChild? row27686Orientation.signs box27686_5_gram924_run32 0 0 1 7 (-25419941028417) true = box27686_5_gram924_right := by decide +kernel

private def box27686_5_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram924_left.bind (run row27686Orientation.signs 12 0x87a1874184909840a18481748173807387a184a1a4718731))).map Grid.toRows)
private def box27686_5_gram925_run0 : Option (Grid 12) := box27686_5_gram925_run0Rows.map Grid.ofRows
private theorem box27686_5_gram925_run0_eq : (box27686_5_gram924_left.bind (run row27686Orientation.signs 12 0x87a1874184909840a18481748173807387a184a1a4718731)) = box27686_5_gram925_run0 := by decide +kernel

private theorem box27686_5_gram925_run : box27686_5_gram924_left.bind (run row27686Orientation.signs 12 0x87a1874184909840a18481748173807387a184a1a4718731) = box27686_5_gram925_run0 :=
  box27686_5_gram925_run0_eq

def box27686_5_gram925 : Tree 12 := .close 12 0x87a1874184909840a18481748173807387a184a1a4718731
private theorem box27686_5_gram925_checked : box27686_5_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram924_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram925_run (by decide +kernel)

private def box27686_5_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram924_right.bind (run row27686Orientation.signs 32 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320))).map Grid.toRows)
private def box27686_5_gram926_run0 : Option (Grid 12) := box27686_5_gram926_run0Rows.map Grid.ofRows
private theorem box27686_5_gram926_run0_eq : (box27686_5_gram924_right.bind (run row27686Orientation.signs 32 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320)) = box27686_5_gram926_run0 := by decide +kernel

private def box27686_5_gram926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram926_run0.bind (run row27686Orientation.signs 29 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b781408185715471637153718271))).map Grid.toRows)
private def box27686_5_gram926_run32 : Option (Grid 12) := box27686_5_gram926_run32Rows.map Grid.ofRows
private theorem box27686_5_gram926_run32_eq : (box27686_5_gram926_run0.bind (run row27686Orientation.signs 29 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b781408185715471637153718271)) = box27686_5_gram926_run32 := by decide +kernel

private theorem box27686_5_gram926_run : box27686_5_gram924_right.bind (run row27686Orientation.signs 61 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320) = box27686_5_gram926_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320 box27686_5_gram926_run0_eq (box27686_5_gram926_run32_eq)

def box27686_5_gram926 : Tree 12 := .close 61 0x52a882b6528686a58265856252a1b281a2718271a6902180864086b996b8b297b19782b65273645396726072b78140818571547163715371827192a086406320b297b19764a561a5a685a9839783a073807376536453607287a175a184a1b781a9718571a4715471a371637153714371a2717651973170316320
private theorem box27686_5_gram926_checked : box27686_5_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram924_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram926_run (by decide +kernel)

def box27686_5_gram924 : Tree 12 := .split 49 0xb1976072b78192a0849061a5a685b183a08140819831903132708640b398a974978391838173807387a185a184a17081408164519831b193b783918381738073607287a1765184909830b3a8a983857384738173807387a175a154a1a471a371a271 1 7 (-25419941028417) box27686_5_gram925 box27686_5_gram926
private theorem box27686_5_gram924_checked : box27686_5_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram923_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram924_run box27686_5_gram924_left_eq box27686_5_gram924_right_eq box27686_5_gram925_checked box27686_5_gram926_checked

private def box27686_5_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram923_right.bind (run row27686Orientation.signs 14 0x40518490632084738073607287a150a1a081547181738073507375a1))).map Grid.toRows)
private def box27686_5_gram927_run0 : Option (Grid 12) := box27686_5_gram927_run0Rows.map Grid.ofRows
private theorem box27686_5_gram927_run0_eq : (box27686_5_gram923_right.bind (run row27686Orientation.signs 14 0x40518490632084738073607287a150a1a081547181738073507375a1)) = box27686_5_gram927_run0 := by decide +kernel

private theorem box27686_5_gram927_run : box27686_5_gram923_right.bind (run row27686Orientation.signs 14 0x40518490632084738073607287a150a1a081547181738073507375a1) = box27686_5_gram927_run0 :=
  box27686_5_gram927_run0_eq

private def box27686_5_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram927_run0 0 0 1 7 (-25419941028417) false).map Grid.toRows)
private def box27686_5_gram927_left : Option (Grid 12) := box27686_5_gram927_leftRows.map Grid.ofRows
private theorem box27686_5_gram927_left_eq : splitChild? row27686Orientation.signs box27686_5_gram927_run0 0 0 1 7 (-25419941028417) false = box27686_5_gram927_left := by decide +kernel

private def box27686_5_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram927_run0 0 0 1 7 (-25419941028417) true).map Grid.toRows)
private def box27686_5_gram927_right : Option (Grid 12) := box27686_5_gram927_rightRows.map Grid.ofRows
private theorem box27686_5_gram927_right_eq : splitChild? row27686Orientation.signs box27686_5_gram927_run0 0 0 1 7 (-25419941028417) true = box27686_5_gram927_right := by decide +kernel

private def box27686_5_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram927_left.bind (run row27686Orientation.signs 32 0x643164806180864086b960a996b861a5a68581738073645398439672647287a142a140818571847154714371a271a94197418741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_5_gram928_run0 : Option (Grid 12) := box27686_5_gram928_run0Rows.map Grid.ofRows
private theorem box27686_5_gram928_run0_eq : (box27686_5_gram927_left.bind (run row27686Orientation.signs 32 0x643164806180864086b960a996b861a5a68581738073645398439672647287a142a140818571847154714371a271a94197418741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a271765197317031)) = box27686_5_gram928_run0 := by decide +kernel

private def box27686_5_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram928_run0.bind (run row27686Orientation.signs 29 0x643164806180864086b960a996b861a5a68581738073645398439672647287a142a140818571847154714371a271a94197418741854192a021a0))).map Grid.toRows)
private def box27686_5_gram928_run32 : Option (Grid 12) := box27686_5_gram928_run32Rows.map Grid.ofRows
private theorem box27686_5_gram928_run32_eq : (box27686_5_gram928_run0.bind (run row27686Orientation.signs 29 0x643164806180864086b960a996b861a5a68581738073645398439672647287a142a140818571847154714371a271a94197418741854192a021a0)) = box27686_5_gram928_run32 := by decide +kernel

private theorem box27686_5_gram928_run : box27686_5_gram927_left.bind (run row27686Orientation.signs 61 0x643164806180864086b960a996b861a5a68581738073645398439672647287a142a140818571847154714371a271a94197418741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a271765197317031) = box27686_5_gram928_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x643164806180864086b960a996b861a5a68581738073645398439672647287a142a140818571847154714371a271a94197418741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a271765197317031 box27686_5_gram928_run0_eq (box27686_5_gram928_run32_eq)

def box27686_5_gram928 : Tree 12 := .close 61 0x643164806180864086b960a996b861a5a68581738073645398439672647287a142a140818571847154714371a271a94197418741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a4715471a371637153714371a271765197317031
private theorem box27686_5_gram928_checked : box27686_5_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram927_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram928_run (by decide +kernel)

private def box27686_5_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram927_right.bind (run row27686Orientation.signs 32 0x96b892a0864021a776536453a27140519541632021a764a5a68597832173607287a184a150a1a971857154715371a2717651983121a032709840a98391838173a0738073a07287a175a184a19871a471a37163714371a27197317031))).map Grid.toRows)
private def box27686_5_gram929_run0 : Option (Grid 12) := box27686_5_gram929_run0Rows.map Grid.ofRows
private theorem box27686_5_gram929_run0_eq : (box27686_5_gram927_right.bind (run row27686Orientation.signs 32 0x96b892a0864021a776536453a27140519541632021a764a5a68597832173607287a184a150a1a971857154715371a2717651983121a032709840a98391838173a0738073a07287a175a184a19871a471a37163714371a27197317031)) = box27686_5_gram929_run0 := by decide +kernel

private def box27686_5_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram929_run0.bind (run row27686Orientation.signs 14 0x96b892a0864021a776536453a27140519541632021a764a5a6859783))).map Grid.toRows)
private def box27686_5_gram929_run32 : Option (Grid 12) := box27686_5_gram929_run32Rows.map Grid.ofRows
private theorem box27686_5_gram929_run32_eq : (box27686_5_gram929_run0.bind (run row27686Orientation.signs 14 0x96b892a0864021a776536453a27140519541632021a764a5a6859783)) = box27686_5_gram929_run32 := by decide +kernel

private theorem box27686_5_gram929_run : box27686_5_gram927_right.bind (run row27686Orientation.signs 46 0x96b892a0864021a776536453a27140519541632021a764a5a68597832173607287a184a150a1a971857154715371a2717651983121a032709840a98391838173a0738073a07287a175a184a19871a471a37163714371a27197317031) = box27686_5_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b892a0864021a776536453a27140519541632021a764a5a68597832173607287a184a150a1a971857154715371a2717651983121a032709840a98391838173a0738073a07287a175a184a19871a471a37163714371a27197317031 box27686_5_gram929_run0_eq (box27686_5_gram929_run32_eq)

private def box27686_5_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram929_run32 0 0 3 7 (114220972380944) false).map Grid.toRows)
private def box27686_5_gram929_left : Option (Grid 12) := box27686_5_gram929_leftRows.map Grid.ofRows
private theorem box27686_5_gram929_left_eq : splitChild? row27686Orientation.signs box27686_5_gram929_run32 0 0 3 7 (114220972380944) false = box27686_5_gram929_left := by decide +kernel

private def box27686_5_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram929_run32 0 0 3 7 (114220972380944) true).map Grid.toRows)
private def box27686_5_gram929_right : Option (Grid 12) := box27686_5_gram929_rightRows.map Grid.ofRows
private theorem box27686_5_gram929_right_eq : splitChild? row27686Orientation.signs box27686_5_gram929_run32 0 0 3 7 (114220972380944) true = box27686_5_gram929_right := by decide +kernel

private def box27686_5_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram929_left.bind (run row27686Orientation.signs 30 0x96729762768086b960a996b8a685a9749783857396726072983192a08640a974a983978391838173a0738073975376536453a0726072a37153717031))).map Grid.toRows)
private def box27686_5_gram930_run0 : Option (Grid 12) := box27686_5_gram930_run0Rows.map Grid.ofRows
private theorem box27686_5_gram930_run0_eq : (box27686_5_gram929_left.bind (run row27686Orientation.signs 30 0x96729762768086b960a996b8a685a9749783857396726072983192a08640a974a983978391838173a0738073975376536453a0726072a37153717031)) = box27686_5_gram930_run0 := by decide +kernel

private theorem box27686_5_gram930_run : box27686_5_gram929_left.bind (run row27686Orientation.signs 30 0x96729762768086b960a996b8a685a9749783857396726072983192a08640a974a983978391838173a0738073975376536453a0726072a37153717031) = box27686_5_gram930_run0 :=
  box27686_5_gram930_run0_eq

def box27686_5_gram930 : Tree 12 := .close 30 0x96729762768086b960a996b8a685a9749783857396726072983192a08640a974a983978391838173a0738073975376536453a0726072a37153717031
private theorem box27686_5_gram930_checked : box27686_5_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram929_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram930_run (by decide +kernel)

private def box27686_5_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram929_right.bind (run row27686Orientation.signs 29 0x86b996b898b6867585737692967287a19831923192a08640213086b932a7a98391838173a073807397539672a072a971a3715371973170313270))).map Grid.toRows)
private def box27686_5_gram931_run0 : Option (Grid 12) := box27686_5_gram931_run0Rows.map Grid.ofRows
private theorem box27686_5_gram931_run0_eq : (box27686_5_gram929_right.bind (run row27686Orientation.signs 29 0x86b996b898b6867585737692967287a19831923192a08640213086b932a7a98391838173a073807397539672a072a971a3715371973170313270)) = box27686_5_gram931_run0 := by decide +kernel

private theorem box27686_5_gram931_run : box27686_5_gram929_right.bind (run row27686Orientation.signs 29 0x86b996b898b6867585737692967287a19831923192a08640213086b932a7a98391838173a073807397539672a072a971a3715371973170313270) = box27686_5_gram931_run0 :=
  box27686_5_gram931_run0_eq

def box27686_5_gram931 : Tree 12 := .close 29 0x86b996b898b6867585737692967287a19831923192a08640213086b932a7a98391838173a073807397539672a072a971a3715371973170313270
private theorem box27686_5_gram931_checked : box27686_5_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram929_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram931_run (by decide +kernel)

def box27686_5_gram929 : Tree 12 := .split 46 0x96b892a0864021a776536453a27140519541632021a764a5a68597832173607287a184a150a1a971857154715371a2717651983121a032709840a98391838173a0738073a07287a175a184a19871a471a37163714371a27197317031 3 7 (114220972380944) box27686_5_gram930 box27686_5_gram931
private theorem box27686_5_gram929_checked : box27686_5_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram927_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram929_run box27686_5_gram929_left_eq box27686_5_gram929_right_eq box27686_5_gram930_checked box27686_5_gram931_checked

def box27686_5_gram927 : Tree 12 := .split 14 0x40518490632084738073607287a150a1a081547181738073507375a1 1 7 (-25419941028417) box27686_5_gram928 box27686_5_gram929
private theorem box27686_5_gram927_checked : box27686_5_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram923_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram927_run box27686_5_gram927_left_eq box27686_5_gram927_right_eq box27686_5_gram928_checked box27686_5_gram929_checked

def box27686_5_gram923 : Tree 12 := .split 4 0x2173327098307031 1 10 (75229885023374) box27686_5_gram924 box27686_5_gram927
private theorem box27686_5_gram923_checked : box27686_5_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram922_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram923_run box27686_5_gram923_left_eq box27686_5_gram923_right_eq box27686_5_gram924_checked box27686_5_gram927_checked

private def box27686_5_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram922_right.bind (run row27686Orientation.signs 32 0x84734081849043908473408143908473b7814081439032706320b197b18384732173b781a0817081408198319731903184904390a980b18032708510b398b098b197b78397839183847381738073607287a1708140819831b0a882a791838473817380735073987163714371973187317031))).map Grid.toRows)
private def box27686_5_gram932_run0 : Option (Grid 12) := box27686_5_gram932_run0Rows.map Grid.ofRows
private theorem box27686_5_gram932_run0_eq : (box27686_5_gram922_right.bind (run row27686Orientation.signs 32 0x84734081849043908473408143908473b7814081439032706320b197b18384732173b781a0817081408198319731903184904390a980b18032708510b398b098b197b78397839183847381738073607287a1708140819831b0a882a791838473817380735073987163714371973187317031)) = box27686_5_gram932_run0 := by decide +kernel

private def box27686_5_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram932_run0.bind (run row27686Orientation.signs 25 0x84734081849043908473408143908473b7814081439032706320b197b18384732173b781a081708140819831973190318490))).map Grid.toRows)
private def box27686_5_gram932_run32 : Option (Grid 12) := box27686_5_gram932_run32Rows.map Grid.ofRows
private theorem box27686_5_gram932_run32_eq : (box27686_5_gram932_run0.bind (run row27686Orientation.signs 25 0x84734081849043908473408143908473b7814081439032706320b197b18384732173b781a081708140819831973190318490)) = box27686_5_gram932_run32 := by decide +kernel

private theorem box27686_5_gram932_run : box27686_5_gram922_right.bind (run row27686Orientation.signs 57 0x84734081849043908473408143908473b7814081439032706320b197b18384732173b781a0817081408198319731903184904390a980b18032708510b398b098b197b78397839183847381738073607287a1708140819831b0a882a791838473817380735073987163714371973187317031) = box27686_5_gram932_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x84734081849043908473408143908473b7814081439032706320b197b18384732173b781a0817081408198319731903184904390a980b18032708510b398b098b197b78397839183847381738073607287a1708140819831b0a882a791838473817380735073987163714371973187317031 box27686_5_gram932_run0_eq (box27686_5_gram932_run32_eq)

private def box27686_5_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram932_run32 0 0 1 10 (75229885023374) false).map Grid.toRows)
private def box27686_5_gram932_left : Option (Grid 12) := box27686_5_gram932_leftRows.map Grid.ofRows
private theorem box27686_5_gram932_left_eq : splitChild? row27686Orientation.signs box27686_5_gram932_run32 0 0 1 10 (75229885023374) false = box27686_5_gram932_left := by decide +kernel

private def box27686_5_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram932_run32 0 0 1 10 (75229885023374) true).map Grid.toRows)
private def box27686_5_gram932_right : Option (Grid 12) := box27686_5_gram932_rightRows.map Grid.ofRows
private theorem box27686_5_gram932_right_eq : splitChild? row27686Orientation.signs box27686_5_gram932_run32 0 0 1 10 (75229885023374) true = box27686_5_gram932_right := by decide +kernel

private def box27686_5_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram932_left.bind (run row27686Orientation.signs 32 0x605161909680618086b960a996b8a6859672607285a150a1a0817081a9717651983197318031703192a0a980864061a5a68591837183847381738073645387a185a175a154a1a0814081a971a471a2714390a480))).map Grid.toRows)
private def box27686_5_gram933_run0 : Option (Grid 12) := box27686_5_gram933_run0Rows.map Grid.ofRows
private theorem box27686_5_gram933_run0_eq : (box27686_5_gram932_left.bind (run row27686Orientation.signs 32 0x605161909680618086b960a996b8a6859672607285a150a1a0817081a9717651983197318031703192a0a980864061a5a68591837183847381738073645387a185a175a154a1a0814081a971a471a2714390a480)) = box27686_5_gram933_run0 := by decide +kernel

private def box27686_5_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram933_run0.bind (run row27686Orientation.signs 10 0x605161909680618086b960a996b8a68596726072))).map Grid.toRows)
private def box27686_5_gram933_run32 : Option (Grid 12) := box27686_5_gram933_run32Rows.map Grid.ofRows
private theorem box27686_5_gram933_run32_eq : (box27686_5_gram933_run0.bind (run row27686Orientation.signs 10 0x605161909680618086b960a996b8a68596726072)) = box27686_5_gram933_run32 := by decide +kernel

private theorem box27686_5_gram933_run : box27686_5_gram932_left.bind (run row27686Orientation.signs 42 0x605161909680618086b960a996b8a6859672607285a150a1a0817081a9717651983197318031703192a0a980864061a5a68591837183847381738073645387a185a175a154a1a0814081a971a471a2714390a480) = box27686_5_gram933_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x605161909680618086b960a996b8a6859672607285a150a1a0817081a9717651983197318031703192a0a980864061a5a68591837183847381738073645387a185a175a154a1a0814081a971a471a2714390a480 box27686_5_gram933_run0_eq (box27686_5_gram933_run32_eq)

def box27686_5_gram933 : Tree 12 := .close 42 0x605161909680618086b960a996b8a6859672607285a150a1a0817081a9717651983197318031703192a0a980864061a5a68591837183847381738073645387a185a175a154a1a0814081a971a471a2714390a480
private theorem box27686_5_gram933_checked : box27686_5_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram932_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram933_run (by decide +kernel)

private def box27686_5_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram932_right.bind (run row27686Orientation.signs 32 0x60b960a990b896b797b6a685b79276929672b072607285a1b781b28192a021a0a98086b976b9b297b197978391838173b792967287a1b781a081a971a2718271765198319731903192a0a9808640213032a7b1979783918381738073645387a175a154a1a081a971a471a371a271))).map Grid.toRows)
private def box27686_5_gram934_run0 : Option (Grid 12) := box27686_5_gram934_run0Rows.map Grid.ofRows
private theorem box27686_5_gram934_run0_eq : (box27686_5_gram932_right.bind (run row27686Orientation.signs 32 0x60b960a990b896b797b6a685b79276929672b072607285a1b781b28192a021a0a98086b976b9b297b197978391838173b792967287a1b781a081a971a2718271765198319731903192a0a9808640213032a7b1979783918381738073645387a175a154a1a081a971a471a371a271)) = box27686_5_gram934_run0 := by decide +kernel

private def box27686_5_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram934_run0.bind (run row27686Orientation.signs 23 0x60b960a990b896b797b6a685b79276929672b072607285a1b781b28192a021a0a98086b976b9b297b19797839183))).map Grid.toRows)
private def box27686_5_gram934_run32 : Option (Grid 12) := box27686_5_gram934_run32Rows.map Grid.ofRows
private theorem box27686_5_gram934_run32_eq : (box27686_5_gram934_run0.bind (run row27686Orientation.signs 23 0x60b960a990b896b797b6a685b79276929672b072607285a1b781b28192a021a0a98086b976b9b297b19797839183)) = box27686_5_gram934_run32 := by decide +kernel

private theorem box27686_5_gram934_run : box27686_5_gram932_right.bind (run row27686Orientation.signs 55 0x60b960a990b896b797b6a685b79276929672b072607285a1b781b28192a021a0a98086b976b9b297b197978391838173b792967287a1b781a081a971a2718271765198319731903192a0a9808640213032a7b1979783918381738073645387a175a154a1a081a971a471a371a271) = box27686_5_gram934_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x60b960a990b896b797b6a685b79276929672b072607285a1b781b28192a021a0a98086b976b9b297b197978391838173b792967287a1b781a081a971a2718271765198319731903192a0a9808640213032a7b1979783918381738073645387a175a154a1a081a971a471a371a271 box27686_5_gram934_run0_eq (box27686_5_gram934_run32_eq)

def box27686_5_gram934 : Tree 12 := .close 55 0x60b960a990b896b797b6a685b79276929672b072607285a1b781b28192a021a0a98086b976b9b297b197978391838173b792967287a1b781a081a971a2718271765198319731903192a0a9808640213032a7b1979783918381738073645387a175a154a1a081a971a471a371a271
private theorem box27686_5_gram934_checked : box27686_5_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram932_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram934_run (by decide +kernel)

def box27686_5_gram932 : Tree 12 := .split 57 0x84734081849043908473408143908473b7814081439032706320b197b18384732173b781a0817081408198319731903184904390a980b18032708510b398b098b197b78397839183847381738073607287a1708140819831b0a882a791838473817380735073987163714371973187317031 1 10 (75229885023374) box27686_5_gram933 box27686_5_gram934
private theorem box27686_5_gram932_checked : box27686_5_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram922_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram932_run box27686_5_gram932_left_eq box27686_5_gram932_right_eq box27686_5_gram933_checked box27686_5_gram934_checked

def box27686_5_gram922 : Tree 12 := .split 7 0x9230a08180739143437176517031 3 7 (120265986946169) box27686_5_gram923 box27686_5_gram932
private theorem box27686_5_gram922_checked : box27686_5_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram920_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram922_run box27686_5_gram922_left_eq box27686_5_gram922_right_eq box27686_5_gram923_checked box27686_5_gram932_checked

def box27686_5_gram920 : Tree 12 := .split 6 0xa051a2878273507387a175a1 1 7 (-34549226958885) box27686_5_gram921 box27686_5_gram922
theorem box27686_5_gram920_checked : box27686_5_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram919_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram920_run box27686_5_gram920_left_eq box27686_5_gram920_right_eq box27686_5_gram921_checked box27686_5_gram922_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
