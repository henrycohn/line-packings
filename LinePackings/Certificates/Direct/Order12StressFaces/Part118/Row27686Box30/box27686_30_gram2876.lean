module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram2876_run : box27686_30_gram2848_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2848_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2848_right

private def box27686_30_gram2876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2848_right 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram2876_left : Option (Grid 12) := box27686_30_gram2876_leftRows.map Grid.ofRows
private theorem box27686_30_gram2876_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2848_right 0 0 1 7 (-95592057053141) false = box27686_30_gram2876_left := by decide +kernel

private def box27686_30_gram2876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2848_right 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram2876_right : Option (Grid 12) := box27686_30_gram2876_rightRows.map Grid.ofRows
private theorem box27686_30_gram2876_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2848_right 0 0 1 7 (-95592057053141) true = box27686_30_gram2876_right := by decide +kernel

private def box27686_30_gram2877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2876_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_30_gram2877_run0 : Option (Grid 12) := box27686_30_gram2877_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2877_run0_eq : (box27686_30_gram2876_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_30_gram2877_run0 := by decide +kernel

private theorem box27686_30_gram2877_run : box27686_30_gram2876_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_30_gram2877_run0 :=
  box27686_30_gram2877_run0_eq

def box27686_30_gram2877 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_30_gram2877_checked : box27686_30_gram2877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2876_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2877_run (by decide +kernel)

private def box27686_30_gram2878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2876_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27686_30_gram2878_run0 : Option (Grid 12) := box27686_30_gram2878_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2878_run0_eq : (box27686_30_gram2876_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_30_gram2878_run0 := by decide +kernel

private theorem box27686_30_gram2878_run : box27686_30_gram2876_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_30_gram2878_run0 :=
  box27686_30_gram2878_run0_eq

private def box27686_30_gram2878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2878_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram2878_left : Option (Grid 12) := box27686_30_gram2878_leftRows.map Grid.ofRows
private theorem box27686_30_gram2878_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2878_run0 0 0 3 7 (80466550703160) false = box27686_30_gram2878_left := by decide +kernel

private def box27686_30_gram2878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2878_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram2878_right : Option (Grid 12) := box27686_30_gram2878_rightRows.map Grid.ofRows
private theorem box27686_30_gram2878_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2878_run0 0 0 3 7 (80466550703160) true = box27686_30_gram2878_right := by decide +kernel

private theorem box27686_30_gram2879_run : box27686_30_gram2878_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2878_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2878_left

private def box27686_30_gram2879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2878_left 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram2879_left : Option (Grid 12) := box27686_30_gram2879_leftRows.map Grid.ofRows
private theorem box27686_30_gram2879_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2878_left 0 0 1 10 (153377337276481) false = box27686_30_gram2879_left := by decide +kernel

private def box27686_30_gram2879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2878_left 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram2879_right : Option (Grid 12) := box27686_30_gram2879_rightRows.map Grid.ofRows
private theorem box27686_30_gram2879_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2878_left 0 0 1 10 (153377337276481) true = box27686_30_gram2879_right := by decide +kernel

private def box27686_30_gram2880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2879_left.bind (run row27686Orientation.signs 3 0x5073537175a1))).map Grid.toRows)
private def box27686_30_gram2880_run0 : Option (Grid 12) := box27686_30_gram2880_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2880_run0_eq : (box27686_30_gram2879_left.bind (run row27686Orientation.signs 3 0x5073537175a1)) = box27686_30_gram2880_run0 := by decide +kernel

private theorem box27686_30_gram2880_run : box27686_30_gram2879_left.bind (run row27686Orientation.signs 3 0x5073537175a1) = box27686_30_gram2880_run0 :=
  box27686_30_gram2880_run0_eq

private def box27686_30_gram2880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2880_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2880_left : Option (Grid 12) := box27686_30_gram2880_leftRows.map Grid.ofRows
private theorem box27686_30_gram2880_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2880_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram2880_left := by decide +kernel

private def box27686_30_gram2880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2880_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2880_right : Option (Grid 12) := box27686_30_gram2880_rightRows.map Grid.ofRows
private theorem box27686_30_gram2880_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2880_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram2880_right := by decide +kernel

private def box27686_30_gram2881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2880_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_30_gram2881_run0 : Option (Grid 12) := box27686_30_gram2881_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2881_run0_eq : (box27686_30_gram2880_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_30_gram2881_run0 := by decide +kernel

private theorem box27686_30_gram2881_run : box27686_30_gram2880_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_30_gram2881_run0 :=
  box27686_30_gram2881_run0_eq

def box27686_30_gram2881 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_30_gram2881_checked : box27686_30_gram2881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2880_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2881_run (by decide +kernel)

private def box27686_30_gram2882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2880_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031))).map Grid.toRows)
private def box27686_30_gram2882_run0 : Option (Grid 12) := box27686_30_gram2882_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2882_run0_eq : (box27686_30_gram2880_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031)) = box27686_30_gram2882_run0 := by decide +kernel

private theorem box27686_30_gram2882_run : box27686_30_gram2880_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031) = box27686_30_gram2882_run0 :=
  box27686_30_gram2882_run0_eq

private def box27686_30_gram2882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2882_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram2882_left : Option (Grid 12) := box27686_30_gram2882_leftRows.map Grid.ofRows
private theorem box27686_30_gram2882_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2882_run0 0 0 3 7 (74600751203487) false = box27686_30_gram2882_left := by decide +kernel

private def box27686_30_gram2882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2882_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram2882_right : Option (Grid 12) := box27686_30_gram2882_rightRows.map Grid.ofRows
private theorem box27686_30_gram2882_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2882_run0 0 0 3 7 (74600751203487) true = box27686_30_gram2882_right := by decide +kernel

private def box27686_30_gram2883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2882_left.bind (run row27686Orientation.signs 13 0x63525273217350314031327087a36372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2883_run0 : Option (Grid 12) := box27686_30_gram2883_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2883_run0_eq : (box27686_30_gram2882_left.bind (run row27686Orientation.signs 13 0x63525273217350314031327087a36372a3715371437170313270)) = box27686_30_gram2883_run0 := by decide +kernel

private theorem box27686_30_gram2883_run : box27686_30_gram2882_left.bind (run row27686Orientation.signs 13 0x63525273217350314031327087a36372a3715371437170313270) = box27686_30_gram2883_run0 :=
  box27686_30_gram2883_run0_eq

private def box27686_30_gram2883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2883_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2883_left : Option (Grid 12) := box27686_30_gram2883_leftRows.map Grid.ofRows
private theorem box27686_30_gram2883_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2883_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2883_left := by decide +kernel

private def box27686_30_gram2883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2883_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2883_right : Option (Grid 12) := box27686_30_gram2883_rightRows.map Grid.ofRows
private theorem box27686_30_gram2883_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2883_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2883_right := by decide +kernel

private def box27686_30_gram2884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2883_left.bind (run row27686Orientation.signs 32 0xa283a2738261a34186b996b843a798b661a59671a341a62186217621974086b943a761a596758193987382739543914390439571a34154314031a621762121a0974043a7617587a3a27391439043a051a341503140317621327043a761a553717051a341a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2884_run0 : Option (Grid 12) := box27686_30_gram2884_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2884_run0_eq : (box27686_30_gram2883_left.bind (run row27686Orientation.signs 32 0xa283a2738261a34186b996b843a798b661a59671a341a62186217621974086b943a761a596758193987382739543914390439571a34154314031a621762121a0974043a7617587a3a27391439043a051a341503140317621327043a761a553717051a341a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051)) = box27686_30_gram2884_run0 := by decide +kernel

private def box27686_30_gram2884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2884_run0.bind (run row27686Orientation.signs 32 0xa283a2738261a34186b996b843a798b661a59671a341a62186217621974086b943a761a596758193987382739543914390439571a34154314031a621762121a0974043a7))).map Grid.toRows)
private def box27686_30_gram2884_run32 : Option (Grid 12) := box27686_30_gram2884_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2884_run32_eq : (box27686_30_gram2884_run0.bind (run row27686Orientation.signs 32 0xa283a2738261a34186b996b843a798b661a59671a341a62186217621974086b943a761a596758193987382739543914390439571a34154314031a621762121a0974043a7)) = box27686_30_gram2884_run32 := by decide +kernel

private def box27686_30_gram2884_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2884_run32.bind (run row27686Orientation.signs 2 0xa283a273))).map Grid.toRows)
private def box27686_30_gram2884_run64 : Option (Grid 12) := box27686_30_gram2884_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2884_run64_eq : (box27686_30_gram2884_run32.bind (run row27686Orientation.signs 2 0xa283a273)) = box27686_30_gram2884_run64 := by decide +kernel

private theorem box27686_30_gram2884_run : box27686_30_gram2883_left.bind (run row27686Orientation.signs 66 0xa283a2738261a34186b996b843a798b661a59671a341a62186217621974086b943a761a596758193987382739543914390439571a34154314031a621762121a0974043a7617587a3a27391439043a051a341503140317621327043a761a553717051a341a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051) = box27686_30_gram2884_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xa283a2738261a34186b996b843a798b661a59671a341a62186217621974086b943a761a596758193987382739543914390439571a34154314031a621762121a0974043a7617587a3a27391439043a051a341503140317621327043a761a553717051a341a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051 box27686_30_gram2884_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xa283a2738261a34186b996b843a798b661a59671a341a62186217621974086b943a761a596758193987382739543914390439571a34154314031a621762121a0974043a7 box27686_30_gram2884_run32_eq (box27686_30_gram2884_run64_eq))

def box27686_30_gram2884 : Tree 12 := .close 66 0xa283a2738261a34186b996b843a798b661a59671a341a62186217621974086b943a761a596758193987382739543914390439571a34154314031a621762121a0974043a7617587a3a27391439043a051a341503140317621327043a761a553717051a341a62121a0984084a743a761a587a3a2738073a653765375a154a1a471a371a051
private theorem box27686_30_gram2884_checked : box27686_30_gram2884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2883_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2884_run (by decide +kernel)

private def box27686_30_gram2885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2883_right.bind (run row27686Orientation.signs 32 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a59675975487a38193a2738273984395439143904387a19571a451a34154314031a621762132a021a0974084a743a7617587a381939873a2739143a451a051a341543150314031762121a03270974043a761a5a6537653904363525371a4517051a3415431403132a0984084a743a787a3a2735273807375a154a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2885_run0 : Option (Grid 12) := box27686_30_gram2885_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2885_run0_eq : (box27686_30_gram2883_right.bind (run row27686Orientation.signs 32 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a59675975487a38193a2738273984395439143904387a19571a451a34154314031a621762132a021a0974084a743a7617587a381939873a2739143a451a051a341543150314031762121a03270974043a761a5a6537653904363525371a4517051a3415431403132a0984084a743a787a3a2735273807375a154a1a471a371a051)) = box27686_30_gram2885_run0 := by decide +kernel

private def box27686_30_gram2885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2885_run0.bind (run row27686Orientation.signs 32 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a59675975487a38193a2738273984395439143904387a19571a451a34154314031a621762132a021a0974084a743a7617587a381939873a2739143a451a051a341))).map Grid.toRows)
private def box27686_30_gram2885_run32 : Option (Grid 12) := box27686_30_gram2885_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2885_run32_eq : (box27686_30_gram2885_run0.bind (run row27686Orientation.signs 32 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a59675975487a38193a2738273984395439143904387a19571a451a34154314031a621762132a021a0974084a743a7617587a381939873a2739143a451a051a341)) = box27686_30_gram2885_run32 := by decide +kernel

private def box27686_30_gram2885_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2885_run32.bind (run row27686Orientation.signs 21 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a5))).map Grid.toRows)
private def box27686_30_gram2885_run64 : Option (Grid 12) := box27686_30_gram2885_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2885_run64_eq : (box27686_30_gram2885_run32.bind (run row27686Orientation.signs 21 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a5)) = box27686_30_gram2885_run64 := by decide +kernel

private theorem box27686_30_gram2885_run : box27686_30_gram2883_right.bind (run row27686Orientation.signs 85 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a59675975487a38193a2738273984395439143904387a19571a451a34154314031a621762132a021a0974084a743a7617587a381939873a2739143a451a051a341543150314031762121a03270974043a761a5a6537653904363525371a4517051a3415431403132a0984084a743a787a3a2735273807375a154a1a471a371a051) = box27686_30_gram2885_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a59675975487a38193a2738273984395439143904387a19571a451a34154314031a621762132a021a0974084a743a7617587a381939873a2739143a451a051a341543150314031762121a03270974043a761a5a6537653904363525371a4517051a3415431403132a0984084a743a787a3a2735273807375a154a1a471a371a051 box27686_30_gram2885_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a59675975487a38193a2738273984395439143904387a19571a451a34154314031a621762132a021a0974084a743a7617587a381939873a2739143a451a051a341 box27686_30_gram2885_run32_eq (box27686_30_gram2885_run64_eq))

def box27686_30_gram2885 : Tree 12 := .close 85 0x862121a086b996b898b661a58193a273827398439671a6218621762132a021a0974086b984a743a761a59675975487a38193a2738273984395439143904387a19571a451a34154314031a621762132a021a0974084a743a7617587a381939873a2739143a451a051a341543150314031762121a03270974043a761a5a6537653904363525371a4517051a3415431403132a0984084a743a787a3a2735273807375a154a1a471a371a051
private theorem box27686_30_gram2885_checked : box27686_30_gram2885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2883_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2885_run (by decide +kernel)

def box27686_30_gram2883 : Tree 12 := .split 13 0x63525273217350314031327087a36372a3715371437170313270 1 10 (147763657034532) box27686_30_gram2884 box27686_30_gram2885
private theorem box27686_30_gram2883_checked : box27686_30_gram2883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2882_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2883_run box27686_30_gram2883_left_eq box27686_30_gram2883_right_eq box27686_30_gram2884_checked box27686_30_gram2885_checked

private def box27686_30_gram2886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2882_right.bind (run row27686Orientation.signs 32 0x409884a798b68761862186b996b898b681939843862186b996b884a798b661a58193873296718261a6218621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974043a761758273807391439043a451543140317621213084a743a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_30_gram2886_run0 : Option (Grid 12) := box27686_30_gram2886_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2886_run0_eq : (box27686_30_gram2882_right.bind (run row27686Orientation.signs 32 0x409884a798b68761862186b996b898b681939843862186b996b884a798b661a58193873296718261a6218621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974043a761758273807391439043a451543140317621213084a743a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270)) = box27686_30_gram2886_run0 := by decide +kernel

private def box27686_30_gram2886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2886_run0.bind (run row27686Orientation.signs 32 0x409884a798b68761862186b996b898b681939843862186b996b884a798b661a58193873296718261a6218621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974043a761758273))).map Grid.toRows)
private def box27686_30_gram2886_run32 : Option (Grid 12) := box27686_30_gram2886_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2886_run32_eq : (box27686_30_gram2886_run0.bind (run row27686Orientation.signs 32 0x409884a798b68761862186b996b898b681939843862186b996b884a798b661a58193873296718261a6218621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974043a761758273)) = box27686_30_gram2886_run32 := by decide +kernel

private def box27686_30_gram2886_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2886_run32.bind (run row27686Orientation.signs 15 0x409884a798b68761862186b996b898b681939843862186b996b884a798b6))).map Grid.toRows)
private def box27686_30_gram2886_run64 : Option (Grid 12) := box27686_30_gram2886_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2886_run64_eq : (box27686_30_gram2886_run32.bind (run row27686Orientation.signs 15 0x409884a798b68761862186b996b898b681939843862186b996b884a798b6)) = box27686_30_gram2886_run64 := by decide +kernel

private theorem box27686_30_gram2886_run : box27686_30_gram2882_right.bind (run row27686Orientation.signs 79 0x409884a798b68761862186b996b898b681939843862186b996b884a798b661a58193873296718261a6218621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974043a761758273807391439043a451543140317621213084a743a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270) = box27686_30_gram2886_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x409884a798b68761862186b996b898b681939843862186b996b884a798b661a58193873296718261a6218621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974043a761758273807391439043a451543140317621213084a743a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270 box27686_30_gram2886_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x409884a798b68761862186b996b898b681939843862186b996b884a798b661a58193873296718261a6218621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974043a761758273 box27686_30_gram2886_run32_eq (box27686_30_gram2886_run64_eq))

def box27686_30_gram2886 : Tree 12 := .close 79 0x409884a798b68761862186b996b898b681939843862186b996b884a798b661a58193873296718261a6218621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974043a761758273807391439043a451543140317621213084a743a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270
private theorem box27686_30_gram2886_checked : box27686_30_gram2886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2882_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2886_run (by decide +kernel)

def box27686_30_gram2882 : Tree 12 := .split 9 0x7653637270515031327075a1a47153717031 3 7 (74600751203487) box27686_30_gram2883 box27686_30_gram2886
private theorem box27686_30_gram2882_checked : box27686_30_gram2882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2880_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2882_run box27686_30_gram2882_left_eq box27686_30_gram2882_right_eq box27686_30_gram2883_checked box27686_30_gram2886_checked

def box27686_30_gram2880 : Tree 12 := .split 3 0x5073537175a1 1 7 (-84639442869885) box27686_30_gram2881 box27686_30_gram2882
private theorem box27686_30_gram2880_checked : box27686_30_gram2880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2879_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2880_run box27686_30_gram2880_left_eq box27686_30_gram2880_right_eq box27686_30_gram2881_checked box27686_30_gram2882_checked

private def box27686_30_gram2887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2879_right.bind (run row27686Orientation.signs 3 0x5073537175a1))).map Grid.toRows)
private def box27686_30_gram2887_run0 : Option (Grid 12) := box27686_30_gram2887_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2887_run0_eq : (box27686_30_gram2879_right.bind (run row27686Orientation.signs 3 0x5073537175a1)) = box27686_30_gram2887_run0 := by decide +kernel

private theorem box27686_30_gram2887_run : box27686_30_gram2879_right.bind (run row27686Orientation.signs 3 0x5073537175a1) = box27686_30_gram2887_run0 :=
  box27686_30_gram2887_run0_eq

private def box27686_30_gram2887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2887_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2887_left : Option (Grid 12) := box27686_30_gram2887_leftRows.map Grid.ofRows
private theorem box27686_30_gram2887_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2887_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram2887_left := by decide +kernel

private def box27686_30_gram2887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2887_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2887_right : Option (Grid 12) := box27686_30_gram2887_rightRows.map Grid.ofRows
private theorem box27686_30_gram2887_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2887_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram2887_right := by decide +kernel

private def box27686_30_gram2888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2887_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_30_gram2888_run0 : Option (Grid 12) := box27686_30_gram2888_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2888_run0_eq : (box27686_30_gram2887_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_30_gram2888_run0 := by decide +kernel

private theorem box27686_30_gram2888_run : box27686_30_gram2887_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_30_gram2888_run0 :=
  box27686_30_gram2888_run0_eq

def box27686_30_gram2888 : Tree 12 := .close 2 0xa1757531
private theorem box27686_30_gram2888_checked : box27686_30_gram2888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2887_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2888_run (by decide +kernel)

private def box27686_30_gram2889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2887_right.bind (run row27686Orientation.signs 32 0x61a5a62161a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62132a0a940213061a5a273a653635232a032a7a273527390436372a351a051503140313270765363725371a451705154315031327043a7a67575a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2889_run0 : Option (Grid 12) := box27686_30_gram2889_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2889_run0_eq : (box27686_30_gram2887_right.bind (run row27686Orientation.signs 32 0x61a5a62161a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62132a0a940213061a5a273a653635232a032a7a273527390436372a351a051503140313270765363725371a451705154315031327043a7a67575a1a471a3717031)) = box27686_30_gram2889_run0 := by decide +kernel

private def box27686_30_gram2889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2889_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a621))).map Grid.toRows)
private def box27686_30_gram2889_run32 : Option (Grid 12) := box27686_30_gram2889_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2889_run32_eq : (box27686_30_gram2889_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a621)) = box27686_30_gram2889_run32 := by decide +kernel

private theorem box27686_30_gram2889_run : box27686_30_gram2887_right.bind (run row27686Orientation.signs 51 0x61a5a62161a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62132a0a940213061a5a273a653635232a032a7a273527390436372a351a051503140313270765363725371a451705154315031327043a7a67575a1a471a3717031) = box27686_30_gram2889_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a5a62161a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62132a0a940213061a5a273a653635232a032a7a273527390436372a351a051503140313270765363725371a451705154315031327043a7a67575a1a471a3717031 box27686_30_gram2889_run0_eq (box27686_30_gram2889_run32_eq)

private def box27686_30_gram2889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2889_run32 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram2889_left : Option (Grid 12) := box27686_30_gram2889_leftRows.map Grid.ofRows
private theorem box27686_30_gram2889_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2889_run32 0 0 3 7 (74600751203487) false = box27686_30_gram2889_left := by decide +kernel

private def box27686_30_gram2889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2889_run32 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram2889_right : Option (Grid 12) := box27686_30_gram2889_rightRows.map Grid.ofRows
private theorem box27686_30_gram2889_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2889_run32 0 0 3 7 (74600751203487) true = box27686_30_gram2889_right := by decide +kernel

private def box27686_30_gram2890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2889_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398738273217396718261a6218621762132a0974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a09840974084a743a761a587a3a2732173a07380739143537143717031a62132a02130))).map Grid.toRows)
private def box27686_30_gram2890_run0 : Option (Grid 12) := box27686_30_gram2890_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2890_run0_eq : (box27686_30_gram2889_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398738273217396718261a6218621762132a0974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a09840974084a743a761a587a3a2732173a07380739143537143717031a62132a02130)) = box27686_30_gram2890_run0 := by decide +kernel

private def box27686_30_gram2890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2890_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398738273217396718261a6218621762132a0974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a3))).map Grid.toRows)
private def box27686_30_gram2890_run32 : Option (Grid 12) := box27686_30_gram2890_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2890_run32_eq : (box27686_30_gram2890_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398738273217396718261a6218621762132a0974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a3)) = box27686_30_gram2890_run32 := by decide +kernel

private def box27686_30_gram2890_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2890_run32.bind (run row27686Orientation.signs 7 0x862186b996b898b661a581939873))).map Grid.toRows)
private def box27686_30_gram2890_run64 : Option (Grid 12) := box27686_30_gram2890_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2890_run64_eq : (box27686_30_gram2890_run32.bind (run row27686Orientation.signs 7 0x862186b996b898b661a581939873)) = box27686_30_gram2890_run64 := by decide +kernel

private theorem box27686_30_gram2890_run : box27686_30_gram2889_left.bind (run row27686Orientation.signs 71 0x862186b996b898b661a5819398738273217396718261a6218621762132a0974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a09840974084a743a761a587a3a2732173a07380739143537143717031a62132a02130) = box27686_30_gram2890_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x862186b996b898b661a5819398738273217396718261a6218621762132a0974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a09840974084a743a761a587a3a2732173a07380739143537143717031a62132a02130 box27686_30_gram2890_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x862186b996b898b661a5819398738273217396718261a6218621762132a0974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a3 box27686_30_gram2890_run32_eq (box27686_30_gram2890_run64_eq))

def box27686_30_gram2890 : Tree 12 := .close 71 0x862186b996b898b661a5819398738273217396718261a6218621762132a0974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a09840974084a743a761a587a3a2732173a07380739143537143717031a62132a02130
private theorem box27686_30_gram2890_checked : box27686_30_gram2890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2889_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2890_run (by decide +kernel)

private def box27686_30_gram2891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2889_right.bind (run row27686Orientation.signs 32 0x8621213086b996b898b661a5987382739671a6218621762132a09740213086b932a761a5967581939873a27382739543914390439571a35154314031a621762132a098409740213084a743a732a787a3a273a07380739143547153713271705175317031))).map Grid.toRows)
private def box27686_30_gram2891_run0 : Option (Grid 12) := box27686_30_gram2891_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2891_run0_eq : (box27686_30_gram2889_right.bind (run row27686Orientation.signs 32 0x8621213086b996b898b661a5987382739671a6218621762132a09740213086b932a761a5967581939873a27382739543914390439571a35154314031a621762132a098409740213084a743a732a787a3a273a07380739143547153713271705175317031)) = box27686_30_gram2891_run0 := by decide +kernel

private def box27686_30_gram2891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2891_run0.bind (run row27686Orientation.signs 18 0x8621213086b996b898b661a5987382739671a6218621762132a09740213086b932a761a5))).map Grid.toRows)
private def box27686_30_gram2891_run32 : Option (Grid 12) := box27686_30_gram2891_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2891_run32_eq : (box27686_30_gram2891_run0.bind (run row27686Orientation.signs 18 0x8621213086b996b898b661a5987382739671a6218621762132a09740213086b932a761a5)) = box27686_30_gram2891_run32 := by decide +kernel

private theorem box27686_30_gram2891_run : box27686_30_gram2889_right.bind (run row27686Orientation.signs 50 0x8621213086b996b898b661a5987382739671a6218621762132a09740213086b932a761a5967581939873a27382739543914390439571a35154314031a621762132a098409740213084a743a732a787a3a273a07380739143547153713271705175317031) = box27686_30_gram2891_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8621213086b996b898b661a5987382739671a6218621762132a09740213086b932a761a5967581939873a27382739543914390439571a35154314031a621762132a098409740213084a743a732a787a3a273a07380739143547153713271705175317031 box27686_30_gram2891_run0_eq (box27686_30_gram2891_run32_eq)

def box27686_30_gram2891 : Tree 12 := .close 50 0x8621213086b996b898b661a5987382739671a6218621762132a09740213086b932a761a5967581939873a27382739543914390439571a35154314031a621762132a098409740213084a743a732a787a3a273a07380739143547153713271705175317031
private theorem box27686_30_gram2891_checked : box27686_30_gram2891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2889_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2891_run (by decide +kernel)

def box27686_30_gram2889 : Tree 12 := .split 51 0x61a5a62161a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62132a0a940213061a5a273a653635232a032a7a273527390436372a351a051503140313270765363725371a451705154315031327043a7a67575a1a471a3717031 3 7 (74600751203487) box27686_30_gram2890 box27686_30_gram2891
private theorem box27686_30_gram2889_checked : box27686_30_gram2889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2887_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2889_run box27686_30_gram2889_left_eq box27686_30_gram2889_right_eq box27686_30_gram2890_checked box27686_30_gram2891_checked

def box27686_30_gram2887 : Tree 12 := .split 3 0x5073537175a1 1 7 (-84639442869885) box27686_30_gram2888 box27686_30_gram2889
private theorem box27686_30_gram2887_checked : box27686_30_gram2887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2879_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2887_run box27686_30_gram2887_left_eq box27686_30_gram2887_right_eq box27686_30_gram2888_checked box27686_30_gram2889_checked

def box27686_30_gram2879 : Tree 12 := .split 0 0x0 1 10 (153377337276481) box27686_30_gram2880 box27686_30_gram2887
private theorem box27686_30_gram2879_checked : box27686_30_gram2879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2878_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2879_run box27686_30_gram2879_left_eq box27686_30_gram2879_right_eq box27686_30_gram2880_checked box27686_30_gram2887_checked

private def box27686_30_gram2892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2878_right.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531))).map Grid.toRows)
private def box27686_30_gram2892_run0 : Option (Grid 12) := box27686_30_gram2892_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2892_run0_eq : (box27686_30_gram2878_right.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531)) = box27686_30_gram2892_run0 := by decide +kernel

private theorem box27686_30_gram2892_run : box27686_30_gram2878_right.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531) = box27686_30_gram2892_run0 :=
  box27686_30_gram2892_run0_eq

def box27686_30_gram2892 : Tree 12 := .close 7 0xa751753171a575a1753171a57531
private theorem box27686_30_gram2892_checked : box27686_30_gram2892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2878_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2892_run (by decide +kernel)

def box27686_30_gram2878 : Tree 12 := .split 1 0x9731 3 7 (80466550703160) box27686_30_gram2879 box27686_30_gram2892
private theorem box27686_30_gram2878_checked : box27686_30_gram2878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2876_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2878_run box27686_30_gram2878_left_eq box27686_30_gram2878_right_eq box27686_30_gram2879_checked box27686_30_gram2892_checked

def box27686_30_gram2876 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram2877 box27686_30_gram2878
theorem box27686_30_gram2876_checked : box27686_30_gram2876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2848_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2876_run box27686_30_gram2876_left_eq box27686_30_gram2876_right_eq box27686_30_gram2877_checked box27686_30_gram2878_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
