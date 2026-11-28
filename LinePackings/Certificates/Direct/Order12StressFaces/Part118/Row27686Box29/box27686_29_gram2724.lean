module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2724_run : box27686_29_gram2698_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2698_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2698_right

private def box27686_29_gram2724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2698_right 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram2724_left : Option (Grid 12) := box27686_29_gram2724_leftRows.map Grid.ofRows
private theorem box27686_29_gram2724_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2698_right 0 0 1 7 (-95511602917857) false = box27686_29_gram2724_left := by decide +kernel

private def box27686_29_gram2724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2698_right 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram2724_right : Option (Grid 12) := box27686_29_gram2724_rightRows.map Grid.ofRows
private theorem box27686_29_gram2724_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2698_right 0 0 1 7 (-95511602917857) true = box27686_29_gram2724_right := by decide +kernel

private def box27686_29_gram2725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2724_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_29_gram2725_run0 : Option (Grid 12) := box27686_29_gram2725_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2725_run0_eq : (box27686_29_gram2724_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_29_gram2725_run0 := by decide +kernel

private theorem box27686_29_gram2725_run : box27686_29_gram2724_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_29_gram2725_run0 :=
  box27686_29_gram2725_run0_eq

def box27686_29_gram2725 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_29_gram2725_checked : box27686_29_gram2725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2724_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2725_run (by decide +kernel)

private def box27686_29_gram2726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2724_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27686_29_gram2726_run0 : Option (Grid 12) := box27686_29_gram2726_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2726_run0_eq : (box27686_29_gram2724_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_29_gram2726_run0 := by decide +kernel

private theorem box27686_29_gram2726_run : box27686_29_gram2724_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_29_gram2726_run0 :=
  box27686_29_gram2726_run0_eq

private def box27686_29_gram2726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2726_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram2726_left : Option (Grid 12) := box27686_29_gram2726_leftRows.map Grid.ofRows
private theorem box27686_29_gram2726_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2726_run0 0 0 3 7 (80115272322727) false = box27686_29_gram2726_left := by decide +kernel

private def box27686_29_gram2726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2726_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram2726_right : Option (Grid 12) := box27686_29_gram2726_rightRows.map Grid.ofRows
private theorem box27686_29_gram2726_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2726_run0 0 0 3 7 (80115272322727) true = box27686_29_gram2726_right := by decide +kernel

private theorem box27686_29_gram2727_run : box27686_29_gram2726_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2726_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2726_left

private def box27686_29_gram2727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2726_left 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2727_left : Option (Grid 12) := box27686_29_gram2727_leftRows.map Grid.ofRows
private theorem box27686_29_gram2727_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2726_left 0 0 1 10 (153078703905422) false = box27686_29_gram2727_left := by decide +kernel

private def box27686_29_gram2727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2726_left 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2727_right : Option (Grid 12) := box27686_29_gram2727_rightRows.map Grid.ofRows
private theorem box27686_29_gram2727_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2726_left 0 0 1 10 (153078703905422) true = box27686_29_gram2727_right := by decide +kernel

private def box27686_29_gram2728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2727_left.bind (run row27686Orientation.signs 3 0x5073537175a1))).map Grid.toRows)
private def box27686_29_gram2728_run0 : Option (Grid 12) := box27686_29_gram2728_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2728_run0_eq : (box27686_29_gram2727_left.bind (run row27686Orientation.signs 3 0x5073537175a1)) = box27686_29_gram2728_run0 := by decide +kernel

private theorem box27686_29_gram2728_run : box27686_29_gram2727_left.bind (run row27686Orientation.signs 3 0x5073537175a1) = box27686_29_gram2728_run0 :=
  box27686_29_gram2728_run0_eq

private def box27686_29_gram2728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2728_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2728_left : Option (Grid 12) := box27686_29_gram2728_leftRows.map Grid.ofRows
private theorem box27686_29_gram2728_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2728_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2728_left := by decide +kernel

private def box27686_29_gram2728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2728_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2728_right : Option (Grid 12) := box27686_29_gram2728_rightRows.map Grid.ofRows
private theorem box27686_29_gram2728_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2728_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2728_right := by decide +kernel

private def box27686_29_gram2729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2728_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_29_gram2729_run0 : Option (Grid 12) := box27686_29_gram2729_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2729_run0_eq : (box27686_29_gram2728_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_29_gram2729_run0 := by decide +kernel

private theorem box27686_29_gram2729_run : box27686_29_gram2728_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_29_gram2729_run0 :=
  box27686_29_gram2729_run0_eq

def box27686_29_gram2729 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_29_gram2729_checked : box27686_29_gram2729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2728_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2729_run (by decide +kernel)

private def box27686_29_gram2730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2728_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031))).map Grid.toRows)
private def box27686_29_gram2730_run0 : Option (Grid 12) := box27686_29_gram2730_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2730_run0_eq : (box27686_29_gram2728_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031)) = box27686_29_gram2730_run0 := by decide +kernel

private theorem box27686_29_gram2730_run : box27686_29_gram2728_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031) = box27686_29_gram2730_run0 :=
  box27686_29_gram2730_run0_eq

private def box27686_29_gram2730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2730_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2730_left : Option (Grid 12) := box27686_29_gram2730_leftRows.map Grid.ofRows
private theorem box27686_29_gram2730_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2730_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2730_left := by decide +kernel

private def box27686_29_gram2730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2730_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2730_right : Option (Grid 12) := box27686_29_gram2730_rightRows.map Grid.ofRows
private theorem box27686_29_gram2730_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2730_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2730_right := by decide +kernel

private def box27686_29_gram2731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2730_left.bind (run row27686Orientation.signs 13 0x63525273217350314031327087a36372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2731_run0 : Option (Grid 12) := box27686_29_gram2731_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2731_run0_eq : (box27686_29_gram2730_left.bind (run row27686Orientation.signs 13 0x63525273217350314031327087a36372a3715371437170313270)) = box27686_29_gram2731_run0 := by decide +kernel

private theorem box27686_29_gram2731_run : box27686_29_gram2730_left.bind (run row27686Orientation.signs 13 0x63525273217350314031327087a36372a3715371437170313270) = box27686_29_gram2731_run0 :=
  box27686_29_gram2731_run0_eq

private def box27686_29_gram2731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2731_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2731_left : Option (Grid 12) := box27686_29_gram2731_leftRows.map Grid.ofRows
private theorem box27686_29_gram2731_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2731_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2731_left := by decide +kernel

private def box27686_29_gram2731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2731_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2731_right : Option (Grid 12) := box27686_29_gram2731_rightRows.map Grid.ofRows
private theorem box27686_29_gram2731_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2731_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2731_right := by decide +kernel

private def box27686_29_gram2732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2731_left.bind (run row27686Orientation.signs 32 0x409884a798b6967187618621762186b996b898b661a587a3819398738273807391439671a341a6218621762121a0974086b943a761a5967587a381939873a27382739543914390439571a051a341543150314031a621762121a03270974043a761a587a3a2739143904353717051a3414031a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2732_run0 : Option (Grid 12) := box27686_29_gram2732_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2732_run0_eq : (box27686_29_gram2731_left.bind (run row27686Orientation.signs 32 0x409884a798b6967187618621762186b996b898b661a587a3819398738273807391439671a341a6218621762121a0974086b943a761a5967587a381939873a27382739543914390439571a051a341543150314031a621762121a03270974043a761a587a3a2739143904353717051a3414031a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051)) = box27686_29_gram2732_run0 := by decide +kernel

private def box27686_29_gram2732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2732_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967187618621762186b996b898b661a587a3819398738273807391439671a341a6218621762121a0974086b943a761a5967587a381939873a27382739543914390439571a051a34154315031))).map Grid.toRows)
private def box27686_29_gram2732_run32 : Option (Grid 12) := box27686_29_gram2732_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2732_run32_eq : (box27686_29_gram2732_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967187618621762186b996b898b661a587a3819398738273807391439671a341a6218621762121a0974086b943a761a5967587a381939873a27382739543914390439571a051a34154315031)) = box27686_29_gram2732_run32 := by decide +kernel

private def box27686_29_gram2732_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2732_run32.bind (run row27686Orientation.signs 9 0x409884a798b6967187618621762186b996b8))).map Grid.toRows)
private def box27686_29_gram2732_run64 : Option (Grid 12) := box27686_29_gram2732_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2732_run64_eq : (box27686_29_gram2732_run32.bind (run row27686Orientation.signs 9 0x409884a798b6967187618621762186b996b8)) = box27686_29_gram2732_run64 := by decide +kernel

private theorem box27686_29_gram2732_run : box27686_29_gram2731_left.bind (run row27686Orientation.signs 73 0x409884a798b6967187618621762186b996b898b661a587a3819398738273807391439671a341a6218621762121a0974086b943a761a5967587a381939873a27382739543914390439571a051a341543150314031a621762121a03270974043a761a587a3a2739143904353717051a3414031a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051) = box27686_29_gram2732_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x409884a798b6967187618621762186b996b898b661a587a3819398738273807391439671a341a6218621762121a0974086b943a761a5967587a381939873a27382739543914390439571a051a341543150314031a621762121a03270974043a761a587a3a2739143904353717051a3414031a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051 box27686_29_gram2732_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x409884a798b6967187618621762186b996b898b661a587a3819398738273807391439671a341a6218621762121a0974086b943a761a5967587a381939873a27382739543914390439571a051a34154315031 box27686_29_gram2732_run32_eq (box27686_29_gram2732_run64_eq))

def box27686_29_gram2732 : Tree 12 := .close 73 0x409884a798b6967187618621762186b996b898b661a587a3819398738273807391439671a341a6218621762121a0974086b943a761a5967587a381939873a27382739543914390439571a051a341543150314031a621762121a03270974043a761a587a3a2739143904353717051a3414031a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051
private theorem box27686_29_gram2732_checked : box27686_29_gram2732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2731_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2732_run (by decide +kernel)

private def box27686_29_gram2733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2731_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b998b661a596758193987382739543914390434031a6218621762132a021a0974086b943a79675617587a381939873a27382739571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073a65376539143904363525371a4517051a3415431403143a7a273527375a154a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2733_run0 : Option (Grid 12) := box27686_29_gram2733_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2733_run0_eq : (box27686_29_gram2731_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b998b661a596758193987382739543914390434031a6218621762132a021a0974086b943a79675617587a381939873a27382739571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073a65376539143904363525371a4517051a3415431403143a7a273527375a154a1a471a371a051)) = box27686_29_gram2733_run0 := by decide +kernel

private def box27686_29_gram2733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2733_run0.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b998b661a596758193987382739543914390434031a6218621762132a021a0974086b943a79675617587a381939873a27382739571a451a051a3415431))).map Grid.toRows)
private def box27686_29_gram2733_run32 : Option (Grid 12) := box27686_29_gram2733_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2733_run32_eq : (box27686_29_gram2733_run0.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b998b661a596758193987382739543914390434031a6218621762132a021a0974086b943a79675617587a381939873a27382739571a451a051a3415431)) = box27686_29_gram2733_run32 := by decide +kernel

private def box27686_29_gram2733_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2733_run32.bind (run row27686Orientation.signs 6 0x96b898b69873967186217621))).map Grid.toRows)
private def box27686_29_gram2733_run64 : Option (Grid 12) := box27686_29_gram2733_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2733_run64_eq : (box27686_29_gram2733_run32.bind (run row27686Orientation.signs 6 0x96b898b69873967186217621)) = box27686_29_gram2733_run64 := by decide +kernel

private theorem box27686_29_gram2733_run : box27686_29_gram2731_right.bind (run row27686Orientation.signs 70 0x96b898b69873967186217621974086b998b661a596758193987382739543914390434031a6218621762132a021a0974086b943a79675617587a381939873a27382739571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073a65376539143904363525371a4517051a3415431403143a7a273527375a154a1a471a371a051) = box27686_29_gram2733_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x96b898b69873967186217621974086b998b661a596758193987382739543914390434031a6218621762132a021a0974086b943a79675617587a381939873a27382739571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073a65376539143904363525371a4517051a3415431403143a7a273527375a154a1a471a371a051 box27686_29_gram2733_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x96b898b69873967186217621974086b998b661a596758193987382739543914390434031a6218621762132a021a0974086b943a79675617587a381939873a27382739571a451a051a3415431 box27686_29_gram2733_run32_eq (box27686_29_gram2733_run64_eq))

def box27686_29_gram2733 : Tree 12 := .close 70 0x96b898b69873967186217621974086b998b661a596758193987382739543914390434031a6218621762132a021a0974086b943a79675617587a381939873a27382739571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073a65376539143904363525371a4517051a3415431403143a7a273527375a154a1a471a371a051
private theorem box27686_29_gram2733_checked : box27686_29_gram2733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2731_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2733_run (by decide +kernel)

def box27686_29_gram2731 : Tree 12 := .split 13 0x63525273217350314031327087a36372a3715371437170313270 1 10 (147453632121714) box27686_29_gram2732 box27686_29_gram2733
private theorem box27686_29_gram2731_checked : box27686_29_gram2731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2730_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2731_run box27686_29_gram2731_left_eq box27686_29_gram2731_right_eq box27686_29_gram2732_checked box27686_29_gram2733_checked

private def box27686_29_gram2734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2730_right.bind (run row27686Orientation.signs 32 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a6218621974086b996b898b661a56375987396719031a62186217621974086b961a5819398739143904396714031a62176219840974043a761a591439043a45154314031a62143a76175849382738073a451543176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a75273a371537132717051753170313270))).map Grid.toRows)
private def box27686_29_gram2734_run0 : Option (Grid 12) := box27686_29_gram2734_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2734_run0_eq : (box27686_29_gram2730_right.bind (run row27686Orientation.signs 32 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a6218621974086b996b898b661a56375987396719031a62186217621974086b961a5819398739143904396714031a62176219840974043a761a591439043a45154314031a62143a76175849382738073a451543176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a75273a371537132717051753170313270)) = box27686_29_gram2734_run0 := by decide +kernel

private def box27686_29_gram2734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2734_run0.bind (run row27686Orientation.signs 32 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a6218621974086b996b898b661a56375987396719031a62186217621974086b961a5819398739143904396714031a62176219840974043a761a591439043a45154314031a621))).map Grid.toRows)
private def box27686_29_gram2734_run32 : Option (Grid 12) := box27686_29_gram2734_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2734_run32_eq : (box27686_29_gram2734_run0.bind (run row27686Orientation.signs 32 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a6218621974086b996b898b661a56375987396719031a62186217621974086b961a5819398739143904396714031a62176219840974043a761a591439043a45154314031a621)) = box27686_29_gram2734_run32 := by decide +kernel

private def box27686_29_gram2734_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2734_run32.bind (run row27686Orientation.signs 31 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a62186219740))).map Grid.toRows)
private def box27686_29_gram2734_run64 : Option (Grid 12) := box27686_29_gram2734_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2734_run64_eq : (box27686_29_gram2734_run32.bind (run row27686Orientation.signs 31 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a62186219740)) = box27686_29_gram2734_run64 := by decide +kernel

private theorem box27686_29_gram2734_run : box27686_29_gram2730_right.bind (run row27686Orientation.signs 95 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a6218621974086b996b898b661a56375987396719031a62186217621974086b961a5819398739143904396714031a62176219840974043a761a591439043a45154314031a62143a76175849382738073a451543176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a75273a371537132717051753170313270) = box27686_29_gram2734_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a6218621974086b996b898b661a56375987396719031a62186217621974086b961a5819398739143904396714031a62176219840974043a761a591439043a45154314031a62143a76175849382738073a451543176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a75273a371537132717051753170313270 box27686_29_gram2734_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a6218621974086b996b898b661a56375987396719031a62186217621974086b961a5819398739143904396714031a62176219840974043a761a591439043a45154314031a621 box27686_29_gram2734_run32_eq (box27686_29_gram2734_run64_eq))

def box27686_29_gram2734 : Tree 12 := .close 95 0x968198619631862186b963b996b8b39898b681939843914396718621762186b996b884a743a798b661a581939873873296718261a4515431a6218621974086b996b898b661a56375987396719031a62186217621974086b961a5819398739143904396714031a62176219840974043a761a591439043a45154314031a62143a76175849382738073a451543176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a75273a371537132717051753170313270
private theorem box27686_29_gram2734_checked : box27686_29_gram2734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2730_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2734_run (by decide +kernel)

def box27686_29_gram2730 : Tree 12 := .split 9 0x7653637270515031327075a1a47153717031 3 7 (74241901894555) box27686_29_gram2731 box27686_29_gram2734
private theorem box27686_29_gram2730_checked : box27686_29_gram2730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2728_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2730_run box27686_29_gram2730_left_eq box27686_29_gram2730_right_eq box27686_29_gram2731_checked box27686_29_gram2734_checked

def box27686_29_gram2728 : Tree 12 := .split 3 0x5073537175a1 1 7 (-84480856542188) box27686_29_gram2729 box27686_29_gram2730
private theorem box27686_29_gram2728_checked : box27686_29_gram2728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2727_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2728_run box27686_29_gram2728_left_eq box27686_29_gram2728_right_eq box27686_29_gram2729_checked box27686_29_gram2730_checked

private def box27686_29_gram2735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2727_right.bind (run row27686Orientation.signs 3 0x5073537175a1))).map Grid.toRows)
private def box27686_29_gram2735_run0 : Option (Grid 12) := box27686_29_gram2735_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2735_run0_eq : (box27686_29_gram2727_right.bind (run row27686Orientation.signs 3 0x5073537175a1)) = box27686_29_gram2735_run0 := by decide +kernel

private theorem box27686_29_gram2735_run : box27686_29_gram2727_right.bind (run row27686Orientation.signs 3 0x5073537175a1) = box27686_29_gram2735_run0 :=
  box27686_29_gram2735_run0_eq

private def box27686_29_gram2735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2735_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2735_left : Option (Grid 12) := box27686_29_gram2735_leftRows.map Grid.ofRows
private theorem box27686_29_gram2735_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2735_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2735_left := by decide +kernel

private def box27686_29_gram2735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2735_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2735_right : Option (Grid 12) := box27686_29_gram2735_rightRows.map Grid.ofRows
private theorem box27686_29_gram2735_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2735_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2735_right := by decide +kernel

private def box27686_29_gram2736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2735_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_29_gram2736_run0 : Option (Grid 12) := box27686_29_gram2736_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2736_run0_eq : (box27686_29_gram2735_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_29_gram2736_run0 := by decide +kernel

private theorem box27686_29_gram2736_run : box27686_29_gram2735_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_29_gram2736_run0 :=
  box27686_29_gram2736_run0_eq

def box27686_29_gram2736 : Tree 12 := .close 2 0xa1757531
private theorem box27686_29_gram2736_checked : box27686_29_gram2736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2735_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2736_run (by decide +kernel)

private def box27686_29_gram2737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2735_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a62132a061a5a2732173a62132a061a590a3a2732173a62132a0a94061a590a3a2732173a62161a5a62132a0a94061a590a3a2732173a653635232a032a7a27352736372a351a051503140313270a94043a7765363725371a451a0517051543150314031327043a7a67575a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2737_run0 : Option (Grid 12) := box27686_29_gram2737_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2737_run0_eq : (box27686_29_gram2735_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a62132a061a5a2732173a62132a061a590a3a2732173a62132a0a94061a590a3a2732173a62161a5a62132a0a94061a590a3a2732173a653635232a032a7a27352736372a351a051503140313270a94043a7765363725371a451a0517051543150314031327043a7a67575a1a471a3717031)) = box27686_29_gram2737_run0 := by decide +kernel

private def box27686_29_gram2737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2737_run0.bind (run row27686Orientation.signs 28 0x61a5a2732173a62132a061a5a2732173a62132a061a590a3a2732173a62132a0a94061a590a3a2732173a62161a5a62132a0a94061a590a3))).map Grid.toRows)
private def box27686_29_gram2737_run32 : Option (Grid 12) := box27686_29_gram2737_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2737_run32_eq : (box27686_29_gram2737_run0.bind (run row27686Orientation.signs 28 0x61a5a2732173a62132a061a5a2732173a62132a061a590a3a2732173a62132a0a94061a590a3a2732173a62161a5a62132a0a94061a590a3)) = box27686_29_gram2737_run32 := by decide +kernel

private theorem box27686_29_gram2737_run : box27686_29_gram2735_right.bind (run row27686Orientation.signs 60 0x61a5a2732173a62132a061a5a2732173a62132a061a590a3a2732173a62132a0a94061a590a3a2732173a62161a5a62132a0a94061a590a3a2732173a653635232a032a7a27352736372a351a051503140313270a94043a7765363725371a451a0517051543150314031327043a7a67575a1a471a3717031) = box27686_29_gram2737_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x61a5a2732173a62132a061a5a2732173a62132a061a590a3a2732173a62132a0a94061a590a3a2732173a62161a5a62132a0a94061a590a3a2732173a653635232a032a7a27352736372a351a051503140313270a94043a7765363725371a451a0517051543150314031327043a7a67575a1a471a3717031 box27686_29_gram2737_run0_eq (box27686_29_gram2737_run32_eq)

private def box27686_29_gram2737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2737_run32 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2737_left : Option (Grid 12) := box27686_29_gram2737_leftRows.map Grid.ofRows
private theorem box27686_29_gram2737_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2737_run32 0 0 3 7 (74241901894555) false = box27686_29_gram2737_left := by decide +kernel

private def box27686_29_gram2737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2737_run32 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2737_right : Option (Grid 12) := box27686_29_gram2737_rightRows.map Grid.ofRows
private theorem box27686_29_gram2737_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2737_run32 0 0 3 7 (74241901894555) true = box27686_29_gram2737_right := by decide +kernel

private def box27686_29_gram2738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2737_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1a581939873ba92967186217621a940974086b996b898b6b29661a592a381939873a273827321739143904396714031a6218621762132a0a940974086b943a732a761a587a381939873a27382732173914390439671a451a351a051543150314031a621762132709840974084a743a761a587a3a273217380739143537143717031a6213270))).map Grid.toRows)
private def box27686_29_gram2738_run0 : Option (Grid 12) := box27686_29_gram2738_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2738_run0_eq : (box27686_29_gram2737_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1a581939873ba92967186217621a940974086b996b898b6b29661a592a381939873a273827321739143904396714031a6218621762132a0a940974086b943a732a761a587a381939873a27382732173914390439671a451a351a051543150314031a621762132709840974084a743a761a587a3a273217380739143537143717031a6213270)) = box27686_29_gram2738_run0 := by decide +kernel

private def box27686_29_gram2738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2738_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1a581939873ba92967186217621a940974086b996b898b6b29661a592a381939873a273827321739143904396714031a6218621762132a0a940974086b943a732a761a587a3))).map Grid.toRows)
private def box27686_29_gram2738_run32 : Option (Grid 12) := box27686_29_gram2738_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2738_run32_eq : (box27686_29_gram2738_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1a581939873ba92967186217621a940974086b996b898b6b29661a592a381939873a273827321739143904396714031a6218621762132a0a940974086b943a732a761a587a3)) = box27686_29_gram2738_run32 := by decide +kernel

private def box27686_29_gram2738_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2738_run32.bind (run row27686Orientation.signs 6 0x61b8b19898b6b1a581939873))).map Grid.toRows)
private def box27686_29_gram2738_run64 : Option (Grid 12) := box27686_29_gram2738_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2738_run64_eq : (box27686_29_gram2738_run32.bind (run row27686Orientation.signs 6 0x61b8b19898b6b1a581939873)) = box27686_29_gram2738_run64 := by decide +kernel

private theorem box27686_29_gram2738_run : box27686_29_gram2737_left.bind (run row27686Orientation.signs 70 0x61b8b19898b6b1a581939873ba92967186217621a940974086b996b898b6b29661a592a381939873a273827321739143904396714031a6218621762132a0a940974086b943a732a761a587a381939873a27382732173914390439671a451a351a051543150314031a621762132709840974084a743a761a587a3a273217380739143537143717031a6213270) = box27686_29_gram2738_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x61b8b19898b6b1a581939873ba92967186217621a940974086b996b898b6b29661a592a381939873a273827321739143904396714031a6218621762132a0a940974086b943a732a761a587a381939873a27382732173914390439671a451a351a051543150314031a621762132709840974084a743a761a587a3a273217380739143537143717031a6213270 box27686_29_gram2738_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x61b8b19898b6b1a581939873ba92967186217621a940974086b996b898b6b29661a592a381939873a273827321739143904396714031a6218621762132a0a940974086b943a732a761a587a3 box27686_29_gram2738_run32_eq (box27686_29_gram2738_run64_eq))

def box27686_29_gram2738 : Tree 12 := .close 70 0x61b8b19898b6b1a581939873ba92967186217621a940974086b996b898b6b29661a592a381939873a273827321739143904396714031a6218621762132a0a940974086b943a732a761a587a381939873a27382732173914390439671a451a351a051543150314031a621762132709840974084a743a761a587a3a273217380739143537143717031a6213270
private theorem box27686_29_gram2738_checked : box27686_29_gram2738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2737_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2738_run (by decide +kernel)

private def box27686_29_gram2739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2737_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740213086b932a761a596758193987382739543914390439571a35154314031a621762132a098409740213084a743a732a761a587a3a273a073807391435471537132717031a621))).map Grid.toRows)
private def box27686_29_gram2739_run0 : Option (Grid 12) := box27686_29_gram2739_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2739_run0_eq : (box27686_29_gram2737_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740213086b932a761a596758193987382739543914390439571a35154314031a621762132a098409740213084a743a732a761a587a3a273a073807391435471537132717031a621)) = box27686_29_gram2739_run0 := by decide +kernel

private def box27686_29_gram2739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2739_run0.bind (run row27686Orientation.signs 11 0x86b996b898b698739671862176219740213086b932a7))).map Grid.toRows)
private def box27686_29_gram2739_run32 : Option (Grid 12) := box27686_29_gram2739_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2739_run32_eq : (box27686_29_gram2739_run0.bind (run row27686Orientation.signs 11 0x86b996b898b698739671862176219740213086b932a7)) = box27686_29_gram2739_run32 := by decide +kernel

private theorem box27686_29_gram2739_run : box27686_29_gram2737_right.bind (run row27686Orientation.signs 43 0x86b996b898b698739671862176219740213086b932a761a596758193987382739543914390439571a35154314031a621762132a098409740213084a743a732a761a587a3a273a073807391435471537132717031a621) = box27686_29_gram2739_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b698739671862176219740213086b932a761a596758193987382739543914390439571a35154314031a621762132a098409740213084a743a732a761a587a3a273a073807391435471537132717031a621 box27686_29_gram2739_run0_eq (box27686_29_gram2739_run32_eq)

def box27686_29_gram2739 : Tree 12 := .close 43 0x86b996b898b698739671862176219740213086b932a761a596758193987382739543914390439571a35154314031a621762132a098409740213084a743a732a761a587a3a273a073807391435471537132717031a621
private theorem box27686_29_gram2739_checked : box27686_29_gram2739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2737_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2739_run (by decide +kernel)

def box27686_29_gram2737 : Tree 12 := .split 60 0x61a5a2732173a62132a061a5a2732173a62132a061a590a3a2732173a62132a0a94061a590a3a2732173a62161a5a62132a0a94061a590a3a2732173a653635232a032a7a27352736372a351a051503140313270a94043a7765363725371a451a0517051543150314031327043a7a67575a1a471a3717031 3 7 (74241901894555) box27686_29_gram2738 box27686_29_gram2739
private theorem box27686_29_gram2737_checked : box27686_29_gram2737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2735_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2737_run box27686_29_gram2737_left_eq box27686_29_gram2737_right_eq box27686_29_gram2738_checked box27686_29_gram2739_checked

def box27686_29_gram2735 : Tree 12 := .split 3 0x5073537175a1 1 7 (-84480856542188) box27686_29_gram2736 box27686_29_gram2737
private theorem box27686_29_gram2735_checked : box27686_29_gram2735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2727_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2735_run box27686_29_gram2735_left_eq box27686_29_gram2735_right_eq box27686_29_gram2736_checked box27686_29_gram2737_checked

def box27686_29_gram2727 : Tree 12 := .split 0 0x0 1 10 (153078703905422) box27686_29_gram2728 box27686_29_gram2735
private theorem box27686_29_gram2727_checked : box27686_29_gram2727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2726_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2727_run box27686_29_gram2727_left_eq box27686_29_gram2727_right_eq box27686_29_gram2728_checked box27686_29_gram2735_checked

private def box27686_29_gram2740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2726_right.bind (run row27686Orientation.signs 9 0xa751753171a575a1753171a5753171a57531))).map Grid.toRows)
private def box27686_29_gram2740_run0 : Option (Grid 12) := box27686_29_gram2740_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2740_run0_eq : (box27686_29_gram2726_right.bind (run row27686Orientation.signs 9 0xa751753171a575a1753171a5753171a57531)) = box27686_29_gram2740_run0 := by decide +kernel

private theorem box27686_29_gram2740_run : box27686_29_gram2726_right.bind (run row27686Orientation.signs 9 0xa751753171a575a1753171a5753171a57531) = box27686_29_gram2740_run0 :=
  box27686_29_gram2740_run0_eq

def box27686_29_gram2740 : Tree 12 := .close 9 0xa751753171a575a1753171a5753171a57531
private theorem box27686_29_gram2740_checked : box27686_29_gram2740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2726_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2740_run (by decide +kernel)

def box27686_29_gram2726 : Tree 12 := .split 1 0x9731 3 7 (80115272322727) box27686_29_gram2727 box27686_29_gram2740
private theorem box27686_29_gram2726_checked : box27686_29_gram2726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2724_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2726_run box27686_29_gram2726_left_eq box27686_29_gram2726_right_eq box27686_29_gram2727_checked box27686_29_gram2740_checked

def box27686_29_gram2724 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram2725 box27686_29_gram2726
theorem box27686_29_gram2724_checked : box27686_29_gram2724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2698_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2724_run box27686_29_gram2724_left_eq box27686_29_gram2724_right_eq box27686_29_gram2725_checked box27686_29_gram2726_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
