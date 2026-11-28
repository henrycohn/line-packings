module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2524_right.bind (run row27686Orientation.signs 2 0xa3719731))).map Grid.toRows)
private def box27686_27_gram2546_run0 : Option (Grid 12) := box27686_27_gram2546_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2546_run0_eq : (box27686_27_gram2524_right.bind (run row27686Orientation.signs 2 0xa3719731)) = box27686_27_gram2546_run0 := by decide +kernel

private theorem box27686_27_gram2546_run : box27686_27_gram2524_right.bind (run row27686Orientation.signs 2 0xa3719731) = box27686_27_gram2546_run0 :=
  box27686_27_gram2546_run0_eq

private def box27686_27_gram2546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2546_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2546_left : Option (Grid 12) := box27686_27_gram2546_leftRows.map Grid.ofRows
private theorem box27686_27_gram2546_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2546_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2546_left := by decide +kernel

private def box27686_27_gram2546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2546_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2546_right : Option (Grid 12) := box27686_27_gram2546_rightRows.map Grid.ofRows
private theorem box27686_27_gram2546_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2546_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2546_right := by decide +kernel

private def box27686_27_gram2547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2546_left.bind (run row27686Orientation.signs 5 0x5073537143a775a1a471))).map Grid.toRows)
private def box27686_27_gram2547_run0 : Option (Grid 12) := box27686_27_gram2547_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2547_run0_eq : (box27686_27_gram2546_left.bind (run row27686Orientation.signs 5 0x5073537143a775a1a471)) = box27686_27_gram2547_run0 := by decide +kernel

private theorem box27686_27_gram2547_run : box27686_27_gram2546_left.bind (run row27686Orientation.signs 5 0x5073537143a775a1a471) = box27686_27_gram2547_run0 :=
  box27686_27_gram2547_run0_eq

private def box27686_27_gram2547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2547_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2547_left : Option (Grid 12) := box27686_27_gram2547_leftRows.map Grid.ofRows
private theorem box27686_27_gram2547_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2547_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2547_left := by decide +kernel

private def box27686_27_gram2547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2547_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2547_right : Option (Grid 12) := box27686_27_gram2547_rightRows.map Grid.ofRows
private theorem box27686_27_gram2547_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2547_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2547_right := by decide +kernel

private def box27686_27_gram2548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2547_left.bind (run row27686Orientation.signs 14 0x76536472637242a0a273a05170515031327075a1a471537132717031))).map Grid.toRows)
private def box27686_27_gram2548_run0 : Option (Grid 12) := box27686_27_gram2548_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2548_run0_eq : (box27686_27_gram2547_left.bind (run row27686Orientation.signs 14 0x76536472637242a0a273a05170515031327075a1a471537132717031)) = box27686_27_gram2548_run0 := by decide +kernel

private theorem box27686_27_gram2548_run : box27686_27_gram2547_left.bind (run row27686Orientation.signs 14 0x76536472637242a0a273a05170515031327075a1a471537132717031) = box27686_27_gram2548_run0 :=
  box27686_27_gram2548_run0_eq

private def box27686_27_gram2548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2548_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2548_left : Option (Grid 12) := box27686_27_gram2548_leftRows.map Grid.ofRows
private theorem box27686_27_gram2548_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2548_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2548_left := by decide +kernel

private def box27686_27_gram2548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2548_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2548_right : Option (Grid 12) := box27686_27_gram2548_rightRows.map Grid.ofRows
private theorem box27686_27_gram2548_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2548_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2548_right := by decide +kernel

private def box27686_27_gram2549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2548_left.bind (run row27686Orientation.signs 32 0x86b998b69671862186b998b661a5a67196718621762186b961a5a6719671762161a5a671762161a5a671762161a5a67176216175762161a581937653a62198409740213061a582738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270))).map Grid.toRows)
private def box27686_27_gram2549_run0 : Option (Grid 12) := box27686_27_gram2549_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2549_run0_eq : (box27686_27_gram2548_left.bind (run row27686Orientation.signs 32 0x86b998b69671862186b998b661a5a67196718621762186b961a5a6719671762161a5a671762161a5a671762161a5a67176216175762161a581937653a62198409740213061a582738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270)) = box27686_27_gram2549_run0 := by decide +kernel

private def box27686_27_gram2549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2549_run0.bind (run row27686Orientation.signs 23 0x86b998b69671862186b998b661a5a67196718621762186b961a5a6719671762161a5a671762161a5a671762161a5))).map Grid.toRows)
private def box27686_27_gram2549_run32 : Option (Grid 12) := box27686_27_gram2549_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2549_run32_eq : (box27686_27_gram2549_run0.bind (run row27686Orientation.signs 23 0x86b998b69671862186b998b661a5a67196718621762186b961a5a6719671762161a5a671762161a5a671762161a5)) = box27686_27_gram2549_run32 := by decide +kernel

private theorem box27686_27_gram2549_run : box27686_27_gram2548_left.bind (run row27686Orientation.signs 55 0x86b998b69671862186b998b661a5a67196718621762186b961a5a6719671762161a5a671762161a5a671762161a5a67176216175762161a581937653a62198409740213061a582738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270) = box27686_27_gram2549_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x86b998b69671862186b998b661a5a67196718621762186b961a5a6719671762161a5a671762161a5a671762161a5a67176216175762161a581937653a62198409740213061a582738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270 box27686_27_gram2549_run0_eq (box27686_27_gram2549_run32_eq)

private def box27686_27_gram2549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2549_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2549_left : Option (Grid 12) := box27686_27_gram2549_leftRows.map Grid.ofRows
private theorem box27686_27_gram2549_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2549_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2549_left := by decide +kernel

private def box27686_27_gram2549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2549_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2549_right : Option (Grid 12) := box27686_27_gram2549_rightRows.map Grid.ofRows
private theorem box27686_27_gram2549_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2549_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2549_right := by decide +kernel

private def box27686_27_gram2550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2549_left.bind (run row27686Orientation.signs 32 0x98b6987387a1967197418621974086b998b661a581938273984391439043a671967182617621984086b984a743a798b661a587a380a38493a671a471a371a051))).map Grid.toRows)
private def box27686_27_gram2550_run0 : Option (Grid 12) := box27686_27_gram2550_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2550_run0_eq : (box27686_27_gram2549_left.bind (run row27686Orientation.signs 32 0x98b6987387a1967197418621974086b998b661a581938273984391439043a671967182617621984086b984a743a798b661a587a380a38493a671a471a371a051)) = box27686_27_gram2550_run0 := by decide +kernel

private theorem box27686_27_gram2550_run : box27686_27_gram2549_left.bind (run row27686Orientation.signs 32 0x98b6987387a1967197418621974086b998b661a581938273984391439043a671967182617621984086b984a743a798b661a587a380a38493a671a471a371a051) = box27686_27_gram2550_run0 :=
  box27686_27_gram2550_run0_eq

def box27686_27_gram2550 : Tree 12 := .close 32 0x98b6987387a1967197418621974086b998b661a581938273984391439043a671967182617621984086b984a743a798b661a587a380a38493a671a471a371a051
private theorem box27686_27_gram2550_checked : box27686_27_gram2550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2549_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2550_run (by decide +kernel)

private def box27686_27_gram2551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2549_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974086b998b661a581938273807391439043a67196714031862176219840213086b984a743a732a798b661a587a387a1a671a471a371))).map Grid.toRows)
private def box27686_27_gram2551_run0 : Option (Grid 12) := box27686_27_gram2551_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2551_run0_eq : (box27686_27_gram2549_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974086b998b661a581938273807391439043a67196714031862176219840213086b984a743a732a798b661a587a387a1a671a471a371)) = box27686_27_gram2551_run0 := by decide +kernel

private def box27686_27_gram2551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2551_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_27_gram2551_run32 : Option (Grid 12) := box27686_27_gram2551_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2551_run32_eq : (box27686_27_gram2551_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_27_gram2551_run32 := by decide +kernel

private theorem box27686_27_gram2551_run : box27686_27_gram2549_right.bind (run row27686Orientation.signs 34 0x86b996b898b69671862176219840974086b998b661a581938273807391439043a67196714031862176219840213086b984a743a732a798b661a587a387a1a671a471a371) = box27686_27_gram2551_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b69671862176219840974086b998b661a581938273807391439043a67196714031862176219840213086b984a743a732a798b661a587a387a1a671a471a371 box27686_27_gram2551_run0_eq (box27686_27_gram2551_run32_eq)

def box27686_27_gram2551 : Tree 12 := .close 34 0x86b996b898b69671862176219840974086b998b661a581938273807391439043a67196714031862176219840213086b984a743a732a798b661a587a387a1a671a471a371
private theorem box27686_27_gram2551_checked : box27686_27_gram2551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2549_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2551_run (by decide +kernel)

def box27686_27_gram2549 : Tree 12 := .split 55 0x86b998b69671862186b998b661a5a67196718621762186b961a5a6719671762161a5a671762161a5a671762161a5a67176216175762161a581937653a62198409740213061a582738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270 1 10 (146834082333351) box27686_27_gram2550 box27686_27_gram2551
private theorem box27686_27_gram2549_checked : box27686_27_gram2549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2548_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2549_run box27686_27_gram2549_left_eq box27686_27_gram2549_right_eq box27686_27_gram2550_checked box27686_27_gram2551_checked

private def box27686_27_gram2552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2548_right.bind (run row27686Orientation.signs 32 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b6819380738732967182618621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a5a6719671762161a58193a67164317621a94098409740637561759143904340317621213043a761a5a27382738073a65376536352a451a05154315031327084a743a732a787a352736372a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_27_gram2552_run0 : Option (Grid 12) := box27686_27_gram2552_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2552_run0_eq : (box27686_27_gram2548_right.bind (run row27686Orientation.signs 32 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b6819380738732967182618621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a5a6719671762161a58193a67164317621a94098409740637561759143904340317621213043a761a5a27382738073a65376536352a451a05154315031327084a743a732a787a352736372a3716371537132717051753170313270)) = box27686_27_gram2552_run0 := by decide +kernel

private def box27686_27_gram2552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2552_run0.bind (run row27686Orientation.signs 32 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b6819380738732967182618621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a5a6719671762161a58193a67164317621a9409840974063756175))).map Grid.toRows)
private def box27686_27_gram2552_run32 : Option (Grid 12) := box27686_27_gram2552_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2552_run32_eq : (box27686_27_gram2552_run0.bind (run row27686Orientation.signs 32 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b6819380738732967182618621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a5a6719671762161a58193a67164317621a9409840974063756175)) = box27686_27_gram2552_run32 := by decide +kernel

private def box27686_27_gram2552_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2552_run32.bind (run row27686Orientation.signs 32 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b681938073873296718261))).map Grid.toRows)
private def box27686_27_gram2552_run64 : Option (Grid 12) := box27686_27_gram2552_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2552_run64_eq : (box27686_27_gram2552_run32.bind (run row27686Orientation.signs 32 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b681938073873296718261)) = box27686_27_gram2552_run64 := by decide +kernel

private def box27686_27_gram2552_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2552_run64.bind (run row27686Orientation.signs 15 0x819798b69764916497a387a364938193a9839863876391637653a3826471))).map Grid.toRows)
private def box27686_27_gram2552_run96 : Option (Grid 12) := box27686_27_gram2552_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2552_run96_eq : (box27686_27_gram2552_run64.bind (run row27686Orientation.signs 15 0x819798b69764916497a387a364938193a9839863876391637653a3826471)) = box27686_27_gram2552_run96 := by decide +kernel

private theorem box27686_27_gram2552_run : box27686_27_gram2548_right.bind (run row27686Orientation.signs 111 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b6819380738732967182618621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a5a6719671762161a58193a67164317621a94098409740637561759143904340317621213043a761a5a27382738073a65376536352a451a05154315031327084a743a732a787a352736372a3716371537132717051753170313270) = box27686_27_gram2552_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b6819380738732967182618621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a5a6719671762161a58193a67164317621a94098409740637561759143904340317621213043a761a5a27382738073a65376536352a451a05154315031327084a743a732a787a352736372a3716371537132717051753170313270 box27686_27_gram2552_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b6819380738732967182618621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a5a6719671762161a58193a67164317621a9409840974063756175 box27686_27_gram2552_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b681938073873296718261 box27686_27_gram2552_run64_eq (box27686_27_gram2552_run96_eq)))

def box27686_27_gram2552 : Tree 12 := .close 111 0x819798b69764916497a387a364938193a9839863876391637653a382647182619631862186b963b996b8b39898b681938621984086b996b884a798b661a56375819380738732a67182618621984086b984a798b6819380738732967182618621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a5a6719671762161a58193a67164317621a94098409740637561759143904340317621213043a761a5a27382738073a65376536352a451a05154315031327084a743a732a787a352736372a3716371537132717051753170313270
private theorem box27686_27_gram2552_checked : box27686_27_gram2552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2548_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2552_run (by decide +kernel)

def box27686_27_gram2548 : Tree 12 := .split 14 0x76536472637242a0a273a05170515031327075a1a471537132717031 3 7 (85303353836932) box27686_27_gram2549 box27686_27_gram2552
private theorem box27686_27_gram2548_checked : box27686_27_gram2548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2547_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2548_run box27686_27_gram2548_left_eq box27686_27_gram2548_right_eq box27686_27_gram2549_checked box27686_27_gram2552_checked

private def box27686_27_gram2553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2547_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_27_gram2553_run0 : Option (Grid 12) := box27686_27_gram2553_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2553_run0_eq : (box27686_27_gram2547_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_27_gram2553_run0 := by decide +kernel

private theorem box27686_27_gram2553_run : box27686_27_gram2547_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_27_gram2553_run0 :=
  box27686_27_gram2553_run0_eq

private def box27686_27_gram2553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2553_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2553_left : Option (Grid 12) := box27686_27_gram2553_leftRows.map Grid.ofRows
private theorem box27686_27_gram2553_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2553_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2553_left := by decide +kernel

private def box27686_27_gram2553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2553_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2553_right : Option (Grid 12) := box27686_27_gram2553_rightRows.map Grid.ofRows
private theorem box27686_27_gram2553_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2553_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2553_right := by decide +kernel

private def box27686_27_gram2554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2553_left.bind (run row27686Orientation.signs 32 0x61a5a273a372a671762132a0213021a761a5a273a372a671762132a061a5a273a372a62132a0213061a5a273a62132a09740213021a7a2736152a0519731503140313270213032a7a273527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2554_run0 : Option (Grid 12) := box27686_27_gram2554_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2554_run0_eq : (box27686_27_gram2553_left.bind (run row27686Orientation.signs 32 0x61a5a273a372a671762132a0213021a761a5a273a372a671762132a061a5a273a372a62132a0213061a5a273a62132a09740213021a7a2736152a0519731503140313270213032a7a273527391436372a072a3715371437170313270)) = box27686_27_gram2554_run0 := by decide +kernel

private def box27686_27_gram2554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2554_run0.bind (run row27686Orientation.signs 14 0x61a5a273a372a671762132a0213021a761a5a273a372a671762132a0))).map Grid.toRows)
private def box27686_27_gram2554_run32 : Option (Grid 12) := box27686_27_gram2554_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2554_run32_eq : (box27686_27_gram2554_run0.bind (run row27686Orientation.signs 14 0x61a5a273a372a671762132a0213021a761a5a273a372a671762132a0)) = box27686_27_gram2554_run32 := by decide +kernel

private theorem box27686_27_gram2554_run : box27686_27_gram2553_left.bind (run row27686Orientation.signs 46 0x61a5a273a372a671762132a0213021a761a5a273a372a671762132a061a5a273a372a62132a0213061a5a273a62132a09740213021a7a2736152a0519731503140313270213032a7a273527391436372a072a3715371437170313270) = box27686_27_gram2554_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a5a273a372a671762132a0213021a761a5a273a372a671762132a061a5a273a372a62132a0213061a5a273a62132a09740213021a7a2736152a0519731503140313270213032a7a273527391436372a072a3715371437170313270 box27686_27_gram2554_run0_eq (box27686_27_gram2554_run32_eq)

private def box27686_27_gram2554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2554_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2554_left : Option (Grid 12) := box27686_27_gram2554_leftRows.map Grid.ofRows
private theorem box27686_27_gram2554_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2554_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2554_left := by decide +kernel

private def box27686_27_gram2554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2554_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2554_right : Option (Grid 12) := box27686_27_gram2554_rightRows.map Grid.ofRows
private theorem box27686_27_gram2554_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2554_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2554_right := by decide +kernel

private def box27686_27_gram2555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2554_left.bind (run row27686Orientation.signs 32 0x958798b69576857697a387a395a3a983a382873296718261854197318621762198a032a08490a9409740213086b996b821a798b6957661a581938673a273827380739143904382a1a671967163714031762132a09840213084a743a721a761a587a380a3a273807387a175a154a1a671a471a371a051762132a02130))).map Grid.toRows)
private def box27686_27_gram2555_run0 : Option (Grid 12) := box27686_27_gram2555_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2555_run0_eq : (box27686_27_gram2554_left.bind (run row27686Orientation.signs 32 0x958798b69576857697a387a395a3a983a382873296718261854197318621762198a032a08490a9409740213086b996b821a798b6957661a581938673a273827380739143904382a1a671967163714031762132a09840213084a743a721a761a587a380a3a273807387a175a154a1a671a471a371a051762132a02130)) = box27686_27_gram2555_run0 := by decide +kernel

private def box27686_27_gram2555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2555_run0.bind (run row27686Orientation.signs 30 0x958798b69576857697a387a395a3a983a382873296718261854197318621762198a032a08490a9409740213086b996b821a798b6957661a581938673))).map Grid.toRows)
private def box27686_27_gram2555_run32 : Option (Grid 12) := box27686_27_gram2555_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2555_run32_eq : (box27686_27_gram2555_run0.bind (run row27686Orientation.signs 30 0x958798b69576857697a387a395a3a983a382873296718261854197318621762198a032a08490a9409740213086b996b821a798b6957661a581938673)) = box27686_27_gram2555_run32 := by decide +kernel

private theorem box27686_27_gram2555_run : box27686_27_gram2554_left.bind (run row27686Orientation.signs 62 0x958798b69576857697a387a395a3a983a382873296718261854197318621762198a032a08490a9409740213086b996b821a798b6957661a581938673a273827380739143904382a1a671967163714031762132a09840213084a743a721a761a587a380a3a273807387a175a154a1a671a471a371a051762132a02130) = box27686_27_gram2555_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x958798b69576857697a387a395a3a983a382873296718261854197318621762198a032a08490a9409740213086b996b821a798b6957661a581938673a273827380739143904382a1a671967163714031762132a09840213084a743a721a761a587a380a3a273807387a175a154a1a671a471a371a051762132a02130 box27686_27_gram2555_run0_eq (box27686_27_gram2555_run32_eq)

def box27686_27_gram2555 : Tree 12 := .close 62 0x958798b69576857697a387a395a3a983a382873296718261854197318621762198a032a08490a9409740213086b996b821a798b6957661a581938673a273827380739143904382a1a671967163714031762132a09840213084a743a721a761a587a380a3a273807387a175a154a1a671a471a371a051762132a02130
private theorem box27686_27_gram2555_checked : box27686_27_gram2555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2554_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2555_run (by decide +kernel)

private def box27686_27_gram2556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2554_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372321032a721a7a273a371))).map Grid.toRows)
private def box27686_27_gram2556_run0 : Option (Grid 12) := box27686_27_gram2556_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2556_run0_eq : (box27686_27_gram2554_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372321032a721a7a273a371)) = box27686_27_gram2556_run0 := by decide +kernel

private theorem box27686_27_gram2556_run : box27686_27_gram2554_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372321032a721a7a273a371) = box27686_27_gram2556_run0 :=
  box27686_27_gram2556_run0_eq

def box27686_27_gram2556 : Tree 12 := .close 9 0x312021a7a273a372321032a721a7a273a371
private theorem box27686_27_gram2556_checked : box27686_27_gram2556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2554_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2556_run (by decide +kernel)

def box27686_27_gram2554 : Tree 12 := .split 46 0x61a5a273a372a671762132a0213021a761a5a273a372a671762132a061a5a273a372a62132a0213061a5a273a62132a09740213021a7a2736152a0519731503140313270213032a7a273527391436372a072a3715371437170313270 1 10 (146834082333351) box27686_27_gram2555 box27686_27_gram2556
private theorem box27686_27_gram2554_checked : box27686_27_gram2554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2553_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2554_run box27686_27_gram2554_left_eq box27686_27_gram2554_right_eq box27686_27_gram2555_checked box27686_27_gram2556_checked

private def box27686_27_gram2557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2553_right.bind (run row27686Orientation.signs 32 0x81b6b176b193b7838673b3a687a3a372b162a6716371a621762163212130321021a761a5a273a372a67176212130321021a761a5a273a372a67176212130321021a761a5a273a3723271a621213021a7a273a372615232712130a2735273327032a7a27391436372a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2557_run0 : Option (Grid 12) := box27686_27_gram2557_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2557_run0_eq : (box27686_27_gram2553_right.bind (run row27686Orientation.signs 32 0x81b6b176b193b7838673b3a687a3a372b162a6716371a621762163212130321021a761a5a273a372a67176212130321021a761a5a273a372a67176212130321021a761a5a273a3723271a621213021a7a273a372615232712130a2735273327032a7a27391436372a3715371437170313270)) = box27686_27_gram2557_run0 := by decide +kernel

private def box27686_27_gram2557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2557_run0.bind (run row27686Orientation.signs 25 0x81b6b176b193b7838673b3a687a3a372b162a6716371a621762163212130321021a761a5a273a372a67176212130321021a7))).map Grid.toRows)
private def box27686_27_gram2557_run32 : Option (Grid 12) := box27686_27_gram2557_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2557_run32_eq : (box27686_27_gram2557_run0.bind (run row27686Orientation.signs 25 0x81b6b176b193b7838673b3a687a3a372b162a6716371a621762163212130321021a761a5a273a372a67176212130321021a7)) = box27686_27_gram2557_run32 := by decide +kernel

private theorem box27686_27_gram2557_run : box27686_27_gram2553_right.bind (run row27686Orientation.signs 57 0x81b6b176b193b7838673b3a687a3a372b162a6716371a621762163212130321021a761a5a273a372a67176212130321021a761a5a273a372a67176212130321021a761a5a273a3723271a621213021a7a273a372615232712130a2735273327032a7a27391436372a3715371437170313270) = box27686_27_gram2557_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x81b6b176b193b7838673b3a687a3a372b162a6716371a621762163212130321021a761a5a273a372a67176212130321021a761a5a273a372a67176212130321021a761a5a273a3723271a621213021a7a273a372615232712130a2735273327032a7a27391436372a3715371437170313270 box27686_27_gram2557_run0_eq (box27686_27_gram2557_run32_eq)

def box27686_27_gram2557 : Tree 12 := .close 57 0x81b6b176b193b7838673b3a687a3a372b162a6716371a621762163212130321021a761a5a273a372a67176212130321021a761a5a273a372a67176212130321021a761a5a273a3723271a621213021a7a273a372615232712130a2735273327032a7a27391436372a3715371437170313270
private theorem box27686_27_gram2557_checked : box27686_27_gram2557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2553_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2557_run (by decide +kernel)

def box27686_27_gram2553 : Tree 12 := .split 2 0x75a17031 3 7 (85303353836932) box27686_27_gram2554 box27686_27_gram2557
private theorem box27686_27_gram2553_checked : box27686_27_gram2553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2547_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2553_run box27686_27_gram2553_left_eq box27686_27_gram2553_right_eq box27686_27_gram2554_checked box27686_27_gram2557_checked

def box27686_27_gram2547 : Tree 12 := .split 5 0x5073537143a775a1a471 1 7 (-61789466856046) box27686_27_gram2548 box27686_27_gram2553
private theorem box27686_27_gram2547_checked : box27686_27_gram2547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2546_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2547_run box27686_27_gram2547_left_eq box27686_27_gram2547_right_eq box27686_27_gram2548_checked box27686_27_gram2553_checked

private def box27686_27_gram2558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2546_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a27332a0a27332a0a273327032a7a27370a2a351a0515031507353717051507375a1))).map Grid.toRows)
private def box27686_27_gram2558_run0 : Option (Grid 12) := box27686_27_gram2558_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2558_run0_eq : (box27686_27_gram2546_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a27332a0a27332a0a273327032a7a27370a2a351a0515031507353717051507375a1)) = box27686_27_gram2558_run0 := by decide +kernel

private theorem box27686_27_gram2558_run : box27686_27_gram2546_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a27332a0a27332a0a273327032a7a27370a2a351a0515031507353717051507375a1) = box27686_27_gram2558_run0 :=
  box27686_27_gram2558_run0_eq

private def box27686_27_gram2558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2558_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2558_left : Option (Grid 12) := box27686_27_gram2558_leftRows.map Grid.ofRows
private theorem box27686_27_gram2558_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2558_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2558_left := by decide +kernel

private def box27686_27_gram2558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2558_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2558_right : Option (Grid 12) := box27686_27_gram2558_rightRows.map Grid.ofRows
private theorem box27686_27_gram2558_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2558_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2558_right := by decide +kernel

private def box27686_27_gram2559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2558_left.bind (run row27686Orientation.signs 32 0x61a570a2a671a621762132a021306175a27376213270213032a761a587a3a653765370a2647263524271a351a051503140313270213043a732a7a273527363725371a3517051423132707653637275a1a47153714371705170312130))).map Grid.toRows)
private def box27686_27_gram2559_run0 : Option (Grid 12) := box27686_27_gram2559_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2559_run0_eq : (box27686_27_gram2558_left.bind (run row27686Orientation.signs 32 0x61a570a2a671a621762132a021306175a27376213270213032a761a587a3a653765370a2647263524271a351a051503140313270213043a732a7a273527363725371a3517051423132707653637275a1a47153714371705170312130)) = box27686_27_gram2559_run0 := by decide +kernel

private def box27686_27_gram2559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2559_run0.bind (run row27686Orientation.signs 14 0x61a570a2a671a621762132a021306175a27376213270213032a761a5))).map Grid.toRows)
private def box27686_27_gram2559_run32 : Option (Grid 12) := box27686_27_gram2559_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2559_run32_eq : (box27686_27_gram2559_run0.bind (run row27686Orientation.signs 14 0x61a570a2a671a621762132a021306175a27376213270213032a761a5)) = box27686_27_gram2559_run32 := by decide +kernel

private theorem box27686_27_gram2559_run : box27686_27_gram2558_left.bind (run row27686Orientation.signs 46 0x61a570a2a671a621762132a021306175a27376213270213032a761a587a3a653765370a2647263524271a351a051503140313270213043a732a7a273527363725371a3517051423132707653637275a1a47153714371705170312130) = box27686_27_gram2559_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a570a2a671a621762132a021306175a27376213270213032a761a587a3a653765370a2647263524271a351a051503140313270213043a732a7a273527363725371a3517051423132707653637275a1a47153714371705170312130 box27686_27_gram2559_run0_eq (box27686_27_gram2559_run32_eq)

private def box27686_27_gram2559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2559_run32 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2559_left : Option (Grid 12) := box27686_27_gram2559_leftRows.map Grid.ofRows
private theorem box27686_27_gram2559_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2559_run32 0 0 3 7 (85303353836932) false = box27686_27_gram2559_left := by decide +kernel

private def box27686_27_gram2559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2559_run32 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2559_right : Option (Grid 12) := box27686_27_gram2559_rightRows.map Grid.ofRows
private theorem box27686_27_gram2559_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2559_run32 0 0 3 7 (85303353836932) true = box27686_27_gram2559_right := by decide +kernel

private def box27686_27_gram2560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2559_left.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a56375a6719671862176219840213086b996b884a798b661a581938273807387a1a67196718621762132a098409740213086b998b661a58673a273827380739143904381a2a6719671403176216321327098409740213084a743a732a761a5637587a3a273827380739143a671a37143717031762132702130))).map Grid.toRows)
private def box27686_27_gram2560_run0 : Option (Grid 12) := box27686_27_gram2560_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2560_run0_eq : (box27686_27_gram2559_left.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a56375a6719671862176219840213086b996b884a798b661a581938273807387a1a67196718621762132a098409740213086b998b661a58673a273827380739143904381a2a6719671403176216321327098409740213084a743a732a761a5637587a3a273827380739143a671a37143717031762132702130)) = box27686_27_gram2560_run0 := by decide +kernel

private def box27686_27_gram2560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2560_run0.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a56375a6719671862176219840213086b996b884a798b661a581938273807387a1a67196718621762132a098409740213086b998b661a58673))).map Grid.toRows)
private def box27686_27_gram2560_run32 : Option (Grid 12) := box27686_27_gram2560_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2560_run32_eq : (box27686_27_gram2560_run0.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a56375a6719671862176219840213086b996b884a798b661a581938273807387a1a67196718621762132a098409740213086b998b661a58673)) = box27686_27_gram2560_run32 := by decide +kernel

private def box27686_27_gram2560_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2560_run32.bind (run row27686Orientation.signs 2 0x963163b9))).map Grid.toRows)
private def box27686_27_gram2560_run64 : Option (Grid 12) := box27686_27_gram2560_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2560_run64_eq : (box27686_27_gram2560_run32.bind (run row27686Orientation.signs 2 0x963163b9)) = box27686_27_gram2560_run64 := by decide +kernel

private theorem box27686_27_gram2560_run : box27686_27_gram2559_left.bind (run row27686Orientation.signs 66 0x963163b996b8b39898b661a56375a6719671862176219840213086b996b884a798b661a581938273807387a1a67196718621762132a098409740213086b998b661a58673a273827380739143904381a2a6719671403176216321327098409740213084a743a732a761a5637587a3a273827380739143a671a37143717031762132702130) = box27686_27_gram2560_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x963163b996b8b39898b661a56375a6719671862176219840213086b996b884a798b661a581938273807387a1a67196718621762132a098409740213086b998b661a58673a273827380739143904381a2a6719671403176216321327098409740213084a743a732a761a5637587a3a273827380739143a671a37143717031762132702130 box27686_27_gram2560_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x963163b996b8b39898b661a56375a6719671862176219840213086b996b884a798b661a581938273807387a1a67196718621762132a098409740213086b998b661a58673 box27686_27_gram2560_run32_eq (box27686_27_gram2560_run64_eq))

def box27686_27_gram2560 : Tree 12 := .close 66 0x963163b996b8b39898b661a56375a6719671862176219840213086b996b884a798b661a581938273807387a1a67196718621762132a098409740213086b998b661a58673a273827380739143904381a2a6719671403176216321327098409740213084a743a732a761a5637587a3a273827380739143a671a37143717031762132702130
private theorem box27686_27_gram2560_checked : box27686_27_gram2560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2559_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2560_run (by decide +kernel)

private def box27686_27_gram2561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2559_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b765b764b593b493b193b78386739543914381a2213086b932a721a798b6b3a69576637587a3a2738273a6539543a372b162a67196716471a351862176216321327098409740213084a743a732a761a5a273827380739143a67154715371437170317621))).map Grid.toRows)
private def box27686_27_gram2561_run0 : Option (Grid 12) := box27686_27_gram2561_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2561_run0_eq : (box27686_27_gram2559_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b765b764b593b493b193b78386739543914381a2213086b932a721a798b6b3a69576637587a3a2738273a6539543a372b162a67196716471a351862176216321327098409740213084a743a732a761a5a273827380739143a67154715371437170317621)) = box27686_27_gram2561_run0 := by decide +kernel

private def box27686_27_gram2561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2561_run0.bind (run row27686Orientation.signs 21 0x81b6b17661a5b765b764b593b493b193b78386739543914381a2213086b932a721a798b6b3a695766375))).map Grid.toRows)
private def box27686_27_gram2561_run32 : Option (Grid 12) := box27686_27_gram2561_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2561_run32_eq : (box27686_27_gram2561_run0.bind (run row27686Orientation.signs 21 0x81b6b17661a5b765b764b593b493b193b78386739543914381a2213086b932a721a798b6b3a695766375)) = box27686_27_gram2561_run32 := by decide +kernel

private theorem box27686_27_gram2561_run : box27686_27_gram2559_right.bind (run row27686Orientation.signs 53 0x81b6b17661a5b765b764b593b493b193b78386739543914381a2213086b932a721a798b6b3a69576637587a3a2738273a6539543a372b162a67196716471a351862176216321327098409740213084a743a732a761a5a273827380739143a67154715371437170317621) = box27686_27_gram2561_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81b6b17661a5b765b764b593b493b193b78386739543914381a2213086b932a721a798b6b3a69576637587a3a2738273a6539543a372b162a67196716471a351862176216321327098409740213084a743a732a761a5a273827380739143a67154715371437170317621 box27686_27_gram2561_run0_eq (box27686_27_gram2561_run32_eq)

def box27686_27_gram2561 : Tree 12 := .close 53 0x81b6b17661a5b765b764b593b493b193b78386739543914381a2213086b932a721a798b6b3a69576637587a3a2738273a6539543a372b162a67196716471a351862176216321327098409740213084a743a732a761a5a273827380739143a67154715371437170317621
private theorem box27686_27_gram2561_checked : box27686_27_gram2561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2559_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2561_run (by decide +kernel)

def box27686_27_gram2559 : Tree 12 := .split 46 0x61a570a2a671a621762132a021306175a27376213270213032a761a587a3a653765370a2647263524271a351a051503140313270213043a732a7a273527363725371a3517051423132707653637275a1a47153714371705170312130 3 7 (85303353836932) box27686_27_gram2560 box27686_27_gram2561
private theorem box27686_27_gram2559_checked : box27686_27_gram2559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2558_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2559_run box27686_27_gram2559_left_eq box27686_27_gram2559_right_eq box27686_27_gram2560_checked box27686_27_gram2561_checked

private def box27686_27_gram2562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2558_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2733270213032a7a371703132a0))).map Grid.toRows)
private def box27686_27_gram2562_run0 : Option (Grid 12) := box27686_27_gram2562_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2562_run0_eq : (box27686_27_gram2558_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2733270213032a7a371703132a0)) = box27686_27_gram2562_run0 := by decide +kernel

private theorem box27686_27_gram2562_run : box27686_27_gram2558_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2733270213032a7a371703132a0) = box27686_27_gram2562_run0 :=
  box27686_27_gram2562_run0_eq

def box27686_27_gram2562 : Tree 12 := .close 15 0x21a7a273a372a271a3212130321021a7a2733270213032a7a371703132a0
private theorem box27686_27_gram2562_checked : box27686_27_gram2562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2558_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2562_run (by decide +kernel)

def box27686_27_gram2558 : Tree 12 := .split 21 0xa27332a0a27332a0a27332a0a27332a0a273327032a7a27370a2a351a0515031507353717051507375a1 1 7 (-61789466856046) box27686_27_gram2559 box27686_27_gram2562
private theorem box27686_27_gram2558_checked : box27686_27_gram2558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2546_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2558_run box27686_27_gram2558_left_eq box27686_27_gram2558_right_eq box27686_27_gram2559_checked box27686_27_gram2562_checked

def box27686_27_gram2546 : Tree 12 := .split 2 0xa3719731 1 10 (152481891742644) box27686_27_gram2547 box27686_27_gram2558
theorem box27686_27_gram2546_checked : box27686_27_gram2546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2524_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2546_run box27686_27_gram2546_left_eq box27686_27_gram2546_right_eq box27686_27_gram2547_checked box27686_27_gram2558_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
