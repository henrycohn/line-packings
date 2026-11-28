module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram614_run : box27686_0_gram613_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram613_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram613_left

private def box27686_0_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram613_left 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram614_left : Option (Grid 12) := box27686_0_gram614_leftRows.map Grid.ofRows
private theorem box27686_0_gram614_left_eq : splitChild? row27686Orientation.signs box27686_0_gram613_left 0 0 1 7 (-84995899205687) false = box27686_0_gram614_left := by decide +kernel

private def box27686_0_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram613_left 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram614_right : Option (Grid 12) := box27686_0_gram614_rightRows.map Grid.ofRows
private theorem box27686_0_gram614_right_eq : splitChild? row27686Orientation.signs box27686_0_gram613_left 0 0 1 7 (-84995899205687) true = box27686_0_gram614_right := by decide +kernel

private def box27686_0_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram614_left.bind (run row27686Orientation.signs 7 0xa97480735073a471437175317031))).map Grid.toRows)
private def box27686_0_gram615_run0 : Option (Grid 12) := box27686_0_gram615_run0Rows.map Grid.ofRows
private theorem box27686_0_gram615_run0_eq : (box27686_0_gram614_left.bind (run row27686Orientation.signs 7 0xa97480735073a471437175317031)) = box27686_0_gram615_run0 := by decide +kernel

private theorem box27686_0_gram615_run : box27686_0_gram614_left.bind (run row27686Orientation.signs 7 0xa97480735073a471437175317031) = box27686_0_gram615_run0 :=
  box27686_0_gram615_run0_eq

private def box27686_0_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram615_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram615_left : Option (Grid 12) := box27686_0_gram615_leftRows.map Grid.ofRows
private theorem box27686_0_gram615_left_eq : splitChild? row27686Orientation.signs box27686_0_gram615_run0 0 0 1 10 (132586579960203) false = box27686_0_gram615_left := by decide +kernel

private def box27686_0_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram615_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram615_right : Option (Grid 12) := box27686_0_gram615_rightRows.map Grid.ofRows
private theorem box27686_0_gram615_right_eq : splitChild? row27686Orientation.signs box27686_0_gram615_run0 0 0 1 10 (132586579960203) true = box27686_0_gram615_right := by decide +kernel

private def box27686_0_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram615_left.bind (run row27686Orientation.signs 7 0xa983a341435175a154a1a471a051))).map Grid.toRows)
private def box27686_0_gram616_run0 : Option (Grid 12) := box27686_0_gram616_run0Rows.map Grid.ofRows
private theorem box27686_0_gram616_run0_eq : (box27686_0_gram615_left.bind (run row27686Orientation.signs 7 0xa983a341435175a154a1a471a051)) = box27686_0_gram616_run0 := by decide +kernel

private theorem box27686_0_gram616_run : box27686_0_gram615_left.bind (run row27686Orientation.signs 7 0xa983a341435175a154a1a471a051) = box27686_0_gram616_run0 :=
  box27686_0_gram616_run0_eq

private def box27686_0_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram616_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram616_left : Option (Grid 12) := box27686_0_gram616_leftRows.map Grid.ofRows
private theorem box27686_0_gram616_left_eq : splitChild? row27686Orientation.signs box27686_0_gram616_run0 0 0 3 7 (70248578464206) false = box27686_0_gram616_left := by decide +kernel

private def box27686_0_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram616_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram616_right : Option (Grid 12) := box27686_0_gram616_rightRows.map Grid.ofRows
private theorem box27686_0_gram616_right_eq : splitChild? row27686Orientation.signs box27686_0_gram616_run0 0 0 3 7 (70248578464206) true = box27686_0_gram616_right := by decide +kernel

private def box27686_0_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram616_left.bind (run row27686Orientation.signs 19 0x90a890a4a0848493a983807398a0a940984084a787a380a38493a983a073a341403143717031))).map Grid.toRows)
private def box27686_0_gram617_run0 : Option (Grid 12) := box27686_0_gram617_run0Rows.map Grid.ofRows
private theorem box27686_0_gram617_run0_eq : (box27686_0_gram616_left.bind (run row27686Orientation.signs 19 0x90a890a4a0848493a983807398a0a940984084a787a380a38493a983a073a341403143717031)) = box27686_0_gram617_run0 := by decide +kernel

private theorem box27686_0_gram617_run : box27686_0_gram616_left.bind (run row27686Orientation.signs 19 0x90a890a4a0848493a983807398a0a940984084a787a380a38493a983a073a341403143717031) = box27686_0_gram617_run0 :=
  box27686_0_gram617_run0_eq

def box27686_0_gram617 : Tree 12 := .close 19 0x90a890a4a0848493a983807398a0a940984084a787a380a38493a983a073a341403143717031
private theorem box27686_0_gram617_checked : box27686_0_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram616_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram617_run (by decide +kernel)

private def box27686_0_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram616_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031))).map Grid.toRows)
private def box27686_0_gram618_run0 : Option (Grid 12) := box27686_0_gram618_run0Rows.map Grid.ofRows
private theorem box27686_0_gram618_run0_eq : (box27686_0_gram616_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031)) = box27686_0_gram618_run0 := by decide +kernel

private theorem box27686_0_gram618_run : box27686_0_gram616_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031) = box27686_0_gram618_run0 :=
  box27686_0_gram618_run0_eq

def box27686_0_gram618 : Tree 12 := .close 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031
private theorem box27686_0_gram618_checked : box27686_0_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram616_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram618_run (by decide +kernel)

def box27686_0_gram616 : Tree 12 := .split 7 0xa983a341435175a154a1a471a051 3 7 (70248578464206) box27686_0_gram617 box27686_0_gram618
private theorem box27686_0_gram616_checked : box27686_0_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram615_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram616_run box27686_0_gram616_left_eq box27686_0_gram616_right_eq box27686_0_gram617_checked box27686_0_gram618_checked

private def box27686_0_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram615_right.bind (run row27686Orientation.signs 32 0xa983a27332a0a490984084a7a983a273874132a0a49098408493a983a27398a084a032a0a49098408493a983a273a940984084a787a38493a073a34140313270984084a787a384934351a0517051a3415031a37554715371435175a154a1a4719230))).map Grid.toRows)
private def box27686_0_gram619_run0 : Option (Grid 12) := box27686_0_gram619_run0Rows.map Grid.ofRows
private theorem box27686_0_gram619_run0_eq : (box27686_0_gram615_right.bind (run row27686Orientation.signs 32 0xa983a27332a0a490984084a7a983a273874132a0a49098408493a983a27398a084a032a0a49098408493a983a273a940984084a787a38493a073a34140313270984084a787a384934351a0517051a3415031a37554715371435175a154a1a4719230)) = box27686_0_gram619_run0 := by decide +kernel

private def box27686_0_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram619_run0.bind (run row27686Orientation.signs 17 0xa983a27332a0a490984084a7a983a273874132a0a49098408493a983a27398a084a0))).map Grid.toRows)
private def box27686_0_gram619_run32 : Option (Grid 12) := box27686_0_gram619_run32Rows.map Grid.ofRows
private theorem box27686_0_gram619_run32_eq : (box27686_0_gram619_run0.bind (run row27686Orientation.signs 17 0xa983a27332a0a490984084a7a983a273874132a0a49098408493a983a27398a084a0)) = box27686_0_gram619_run32 := by decide +kernel

private theorem box27686_0_gram619_run : box27686_0_gram615_right.bind (run row27686Orientation.signs 49 0xa983a27332a0a490984084a7a983a273874132a0a49098408493a983a27398a084a032a0a49098408493a983a273a940984084a787a38493a073a34140313270984084a787a384934351a0517051a3415031a37554715371435175a154a1a4719230) = box27686_0_gram619_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa983a27332a0a490984084a7a983a273874132a0a49098408493a983a27398a084a032a0a49098408493a983a273a940984084a787a38493a073a34140313270984084a787a384934351a0517051a3415031a37554715371435175a154a1a4719230 box27686_0_gram619_run0_eq (box27686_0_gram619_run32_eq)

private def box27686_0_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram619_run32 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram619_left : Option (Grid 12) := box27686_0_gram619_leftRows.map Grid.ofRows
private theorem box27686_0_gram619_left_eq : splitChild? row27686Orientation.signs box27686_0_gram619_run32 0 0 3 7 (70248578464206) false = box27686_0_gram619_left := by decide +kernel

private def box27686_0_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram619_run32 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram619_right : Option (Grid 12) := box27686_0_gram619_rightRows.map Grid.ofRows
private theorem box27686_0_gram619_right_eq : splitChild? row27686Orientation.signs box27686_0_gram619_run32 0 0 3 7 (70248578464206) true = box27686_0_gram619_right := by decide +kernel

private def box27686_0_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram619_left.bind (run row27686Orientation.signs 32 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a590a38493a983a2732173a0738073a341403187a084a032a0a49043a7a983a273a073807376536372a341403187a032a0a490a940984043a7a983a273a0738073a341403187a032a0a49043a7a983a273a073807376536372a341403132a0a49043a787a3a983a273a073a341403132a0a49043a7a375a273a0735371703132a0))).map Grid.toRows)
private def box27686_0_gram620_run0 : Option (Grid 12) := box27686_0_gram620_run0Rows.map Grid.ofRows
private theorem box27686_0_gram620_run0_eq : (box27686_0_gram619_left.bind (run row27686Orientation.signs 32 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a590a38493a983a2732173a0738073a341403187a084a032a0a49043a7a983a273a073807376536372a341403187a032a0a490a940984043a7a983a273a0738073a341403187a032a0a49043a7a983a273a073807376536372a341403132a0a49043a787a3a983a273a073a341403132a0a49043a7a375a273a0735371703132a0)) = box27686_0_gram620_run0 := by decide +kernel

private def box27686_0_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram620_run0.bind (run row27686Orientation.signs 32 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a590a38493a983a2732173a0738073a341403187a084a032a0a49043a7a983a273a073807376536372a341403187a032a0a490a940984043a7a983a273a0738073))).map Grid.toRows)
private def box27686_0_gram620_run32 : Option (Grid 12) := box27686_0_gram620_run32Rows.map Grid.ofRows
private theorem box27686_0_gram620_run32_eq : (box27686_0_gram620_run0.bind (run row27686Orientation.signs 32 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a590a38493a983a2732173a0738073a341403187a084a032a0a49043a7a983a273a073807376536372a341403187a032a0a490a940984043a7a983a273a0738073)) = box27686_0_gram620_run32 := by decide +kernel

private def box27686_0_gram620_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram620_run32.bind (run row27686Orientation.signs 32 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a5))).map Grid.toRows)
private def box27686_0_gram620_run64 : Option (Grid 12) := box27686_0_gram620_run64Rows.map Grid.ofRows
private theorem box27686_0_gram620_run64_eq : (box27686_0_gram620_run32.bind (run row27686Orientation.signs 32 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a5)) = box27686_0_gram620_run64 := by decide +kernel

private def box27686_0_gram620_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram620_run64.bind (run row27686Orientation.signs 32 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031))).map Grid.toRows)
private def box27686_0_gram620_run96 : Option (Grid 12) := box27686_0_gram620_run96Rows.map Grid.ofRows
private theorem box27686_0_gram620_run96_eq : (box27686_0_gram620_run64.bind (run row27686Orientation.signs 32 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031)) = box27686_0_gram620_run96 := by decide +kernel

private def box27686_0_gram620_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram620_run96.bind (run row27686Orientation.signs 23 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a073))).map Grid.toRows)
private def box27686_0_gram620_run128 : Option (Grid 12) := box27686_0_gram620_run128Rows.map Grid.ofRows
private theorem box27686_0_gram620_run128_eq : (box27686_0_gram620_run96.bind (run row27686Orientation.signs 23 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a073)) = box27686_0_gram620_run128 := by decide +kernel

private theorem box27686_0_gram620_run : box27686_0_gram619_left.bind (run row27686Orientation.signs 151 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a590a38493a983a2732173a0738073a341403187a084a032a0a49043a7a983a273a073807376536372a341403187a032a0a490a940984043a7a983a273a0738073a341403187a032a0a49043a7a983a273a073807376536372a341403132a0a49043a787a3a983a273a073a341403132a0a49043a7a375a273a0735371703132a0) = box27686_0_gram620_run128 :=
  run_from_eq row27686Orientation.signs 32 119 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a590a38493a983a2732173a0738073a341403187a084a032a0a49043a7a983a273a073807376536372a341403187a032a0a490a940984043a7a983a273a0738073a341403187a032a0a49043a7a983a273a073807376536372a341403132a0a49043a787a3a983a273a073a341403132a0a49043a7a375a273a0735371703132a0 box27686_0_gram620_run0_eq (run_from_eq row27686Orientation.signs 32 87 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a590a38493a983a2732173a0738073a341403187a084a032a0a49043a7a983a273a073807376536372a341403187a032a0a490a940984043a7a983a273a0738073 box27686_0_gram620_run32_eq (run_from_eq row27686Orientation.signs 32 55 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a5 box27686_0_gram620_run64_eq (run_from_eq row27686Orientation.signs 32 23 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031 box27686_0_gram620_run96_eq (box27686_0_gram620_run128_eq))))

def box27686_0_gram620 : Tree 12 := .close 151 0xa963a653a38296728261a621632182a032a0a940762086b963b960a996b8b39861a590a38193a27391732173a07380739672a3414031a621862187a092a082a032a0a9409840974080a943a782a761a590a3879384938193a9839783a27391732173a073807376536372a3414031a62187a084a032a0a490a9409840974080a943a761a590a3a9839783a2732173a073807376536372a3414031a62187a084a032a0a490a940984080a943a761a590a38493a983a2732173a0738073a341403187a084a032a0a49043a7a983a273a073807376536372a341403187a032a0a490a940984043a7a983a273a0738073a341403187a032a0a49043a7a983a273a073807376536372a341403132a0a49043a787a3a983a273a073a341403132a0a49043a7a375a273a0735371703132a0
private theorem box27686_0_gram620_checked : box27686_0_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram619_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram620_run (by decide +kernel)

private def box27686_0_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram619_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_0_gram621_run0 : Option (Grid 12) := box27686_0_gram621_run0Rows.map Grid.ofRows
private theorem box27686_0_gram621_run0_eq : (box27686_0_gram619_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_0_gram621_run0 := by decide +kernel

private theorem box27686_0_gram621_run : box27686_0_gram619_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_0_gram621_run0 :=
  box27686_0_gram621_run0_eq

def box27686_0_gram621 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_0_gram621_checked : box27686_0_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram619_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram621_run (by decide +kernel)

def box27686_0_gram619 : Tree 12 := .split 49 0xa983a27332a0a490984084a7a983a273874132a0a49098408493a983a27398a084a032a0a49098408493a983a273a940984084a787a38493a073a34140313270984084a787a384934351a0517051a3415031a37554715371435175a154a1a4719230 3 7 (70248578464206) box27686_0_gram620 box27686_0_gram621
private theorem box27686_0_gram619_checked : box27686_0_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram619_run box27686_0_gram619_left_eq box27686_0_gram619_right_eq box27686_0_gram620_checked box27686_0_gram621_checked

def box27686_0_gram615 : Tree 12 := .split 7 0xa97480735073a471437175317031 1 10 (132586579960203) box27686_0_gram616 box27686_0_gram619
private theorem box27686_0_gram615_checked : box27686_0_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram614_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram615_run box27686_0_gram615_left_eq box27686_0_gram615_right_eq box27686_0_gram616_checked box27686_0_gram619_checked

private def box27686_0_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram614_right.bind (run row27686Orientation.signs 8 0x923043714351a9419541a47154717031))).map Grid.toRows)
private def box27686_0_gram622_run0 : Option (Grid 12) := box27686_0_gram622_run0Rows.map Grid.ofRows
private theorem box27686_0_gram622_run0_eq : (box27686_0_gram614_right.bind (run row27686Orientation.signs 8 0x923043714351a9419541a47154717031)) = box27686_0_gram622_run0 := by decide +kernel

private theorem box27686_0_gram622_run : box27686_0_gram614_right.bind (run row27686Orientation.signs 8 0x923043714351a9419541a47154717031) = box27686_0_gram622_run0 :=
  box27686_0_gram622_run0_eq

private def box27686_0_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram622_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram622_left : Option (Grid 12) := box27686_0_gram622_leftRows.map Grid.ofRows
private theorem box27686_0_gram622_left_eq : splitChild? row27686Orientation.signs box27686_0_gram622_run0 0 0 1 10 (132586579960203) false = box27686_0_gram622_left := by decide +kernel

private def box27686_0_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram622_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram622_right : Option (Grid 12) := box27686_0_gram622_rightRows.map Grid.ofRows
private theorem box27686_0_gram622_right_eq : splitChild? row27686Orientation.signs box27686_0_gram622_run0 0 0 1 10 (132586579960203) true = box27686_0_gram622_right := by decide +kernel

private def box27686_0_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram622_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_0_gram623_run0 : Option (Grid 12) := box27686_0_gram623_run0Rows.map Grid.ofRows
private theorem box27686_0_gram623_run0_eq : (box27686_0_gram622_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_0_gram623_run0 := by decide +kernel

private theorem box27686_0_gram623_run : box27686_0_gram622_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_0_gram623_run0 :=
  box27686_0_gram623_run0_eq

private def box27686_0_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram623_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram623_left : Option (Grid 12) := box27686_0_gram623_leftRows.map Grid.ofRows
private theorem box27686_0_gram623_left_eq : splitChild? row27686Orientation.signs box27686_0_gram623_run0 0 0 3 7 (70248578464206) false = box27686_0_gram623_left := by decide +kernel

private def box27686_0_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram623_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram623_right : Option (Grid 12) := box27686_0_gram623_rightRows.map Grid.ofRows
private theorem box27686_0_gram623_right_eq : splitChild? row27686Orientation.signs box27686_0_gram623_run0 0 0 3 7 (70248578464206) true = box27686_0_gram623_right := by decide +kernel

private def box27686_0_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram623_left.bind (run row27686Orientation.signs 32 0x81a771948174978387a187418490984084a78193917380918741903184909840917497838471874198a084a08490918098408493a9838473807387a1a94087a3a3414031a37143717031))).map Grid.toRows)
private def box27686_0_gram624_run0 : Option (Grid 12) := box27686_0_gram624_run0Rows.map Grid.ofRows
private theorem box27686_0_gram624_run0_eq : (box27686_0_gram623_left.bind (run row27686Orientation.signs 32 0x81a771948174978387a187418490984084a78193917380918741903184909840917497838471874198a084a08490918098408493a9838473807387a1a94087a3a3414031a37143717031)) = box27686_0_gram624_run0 := by decide +kernel

private def box27686_0_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram624_run0.bind (run row27686Orientation.signs 5 0x81a771948174978387a1))).map Grid.toRows)
private def box27686_0_gram624_run32 : Option (Grid 12) := box27686_0_gram624_run32Rows.map Grid.ofRows
private theorem box27686_0_gram624_run32_eq : (box27686_0_gram624_run0.bind (run row27686Orientation.signs 5 0x81a771948174978387a1)) = box27686_0_gram624_run32 := by decide +kernel

private theorem box27686_0_gram624_run : box27686_0_gram623_left.bind (run row27686Orientation.signs 37 0x81a771948174978387a187418490984084a78193917380918741903184909840917497838471874198a084a08490918098408493a9838473807387a1a94087a3a3414031a37143717031) = box27686_0_gram624_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81a771948174978387a187418490984084a78193917380918741903184909840917497838471874198a084a08490918098408493a9838473807387a1a94087a3a3414031a37143717031 box27686_0_gram624_run0_eq (box27686_0_gram624_run32_eq)

def box27686_0_gram624 : Tree 12 := .close 37 0x81a771948174978387a187418490984084a78193917380918741903184909840917497838471874198a084a08490918098408493a9838473807387a1a94087a3a3414031a37143717031
private theorem box27686_0_gram624_checked : box27686_0_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram624_run (by decide +kernel)

private def box27686_0_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram623_right.bind (run row27686Orientation.signs 18 0x984084a0a4908493a98398a0a983a940984084308073403187a38493a073a37143717031))).map Grid.toRows)
private def box27686_0_gram625_run0 : Option (Grid 12) := box27686_0_gram625_run0Rows.map Grid.ofRows
private theorem box27686_0_gram625_run0_eq : (box27686_0_gram623_right.bind (run row27686Orientation.signs 18 0x984084a0a4908493a98398a0a983a940984084308073403187a38493a073a37143717031)) = box27686_0_gram625_run0 := by decide +kernel

private theorem box27686_0_gram625_run : box27686_0_gram623_right.bind (run row27686Orientation.signs 18 0x984084a0a4908493a98398a0a983a940984084308073403187a38493a073a37143717031) = box27686_0_gram625_run0 :=
  box27686_0_gram625_run0_eq

private def box27686_0_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram625_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram625_left : Option (Grid 12) := box27686_0_gram625_leftRows.map Grid.ofRows
private theorem box27686_0_gram625_left_eq : splitChild? row27686Orientation.signs box27686_0_gram625_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram625_left := by decide +kernel

private def box27686_0_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram625_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram625_right : Option (Grid 12) := box27686_0_gram625_rightRows.map Grid.ofRows
private theorem box27686_0_gram625_right_eq : splitChild? row27686Orientation.signs box27686_0_gram625_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram625_right := by decide +kernel

private def box27686_0_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram625_left.bind (run row27686Orientation.signs 9 0x913090a4a0848493a9839143a471a3714371))).map Grid.toRows)
private def box27686_0_gram626_run0 : Option (Grid 12) := box27686_0_gram626_run0Rows.map Grid.ofRows
private theorem box27686_0_gram626_run0_eq : (box27686_0_gram625_left.bind (run row27686Orientation.signs 9 0x913090a4a0848493a9839143a471a3714371)) = box27686_0_gram626_run0 := by decide +kernel

private theorem box27686_0_gram626_run : box27686_0_gram625_left.bind (run row27686Orientation.signs 9 0x913090a4a0848493a9839143a471a3714371) = box27686_0_gram626_run0 :=
  box27686_0_gram626_run0_eq

def box27686_0_gram626 : Tree 12 := .close 9 0x913090a4a0848493a9839143a471a3714371
private theorem box27686_0_gram626_checked : box27686_0_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram625_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram626_run (by decide +kernel)

private def box27686_0_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram625_right.bind (run row27686Orientation.signs 20 0x431040a8a083807387a1a341a49080a4a08487a380a384938193a983a0739143a471a37143717031))).map Grid.toRows)
private def box27686_0_gram627_run0 : Option (Grid 12) := box27686_0_gram627_run0Rows.map Grid.ofRows
private theorem box27686_0_gram627_run0_eq : (box27686_0_gram625_right.bind (run row27686Orientation.signs 20 0x431040a8a083807387a1a341a49080a4a08487a380a384938193a983a0739143a471a37143717031)) = box27686_0_gram627_run0 := by decide +kernel

private theorem box27686_0_gram627_run : box27686_0_gram625_right.bind (run row27686Orientation.signs 20 0x431040a8a083807387a1a341a49080a4a08487a380a384938193a983a0739143a471a37143717031) = box27686_0_gram627_run0 :=
  box27686_0_gram627_run0_eq

def box27686_0_gram627 : Tree 12 := .close 20 0x431040a8a083807387a1a341a49080a4a08487a380a384938193a983a0739143a471a37143717031
private theorem box27686_0_gram627_checked : box27686_0_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram625_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram627_run (by decide +kernel)

def box27686_0_gram625 : Tree 12 := .split 18 0x984084a0a4908493a98398a0a983a940984084308073403187a38493a073a37143717031 1 7 (-73098229017058) box27686_0_gram626 box27686_0_gram627
private theorem box27686_0_gram625_checked : box27686_0_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram623_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram625_run box27686_0_gram625_left_eq box27686_0_gram625_right_eq box27686_0_gram626_checked box27686_0_gram627_checked

def box27686_0_gram623 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (70248578464206) box27686_0_gram624 box27686_0_gram625
private theorem box27686_0_gram623_checked : box27686_0_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram622_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram623_run box27686_0_gram623_left_eq box27686_0_gram623_right_eq box27686_0_gram624_checked box27686_0_gram625_checked

private def box27686_0_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram622_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_0_gram628_run0 : Option (Grid 12) := box27686_0_gram628_run0Rows.map Grid.ofRows
private theorem box27686_0_gram628_run0_eq : (box27686_0_gram622_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_0_gram628_run0 := by decide +kernel

private theorem box27686_0_gram628_run : box27686_0_gram622_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_0_gram628_run0 :=
  box27686_0_gram628_run0_eq

private def box27686_0_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram628_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram628_left : Option (Grid 12) := box27686_0_gram628_leftRows.map Grid.ofRows
private theorem box27686_0_gram628_left_eq : splitChild? row27686Orientation.signs box27686_0_gram628_run0 0 0 3 7 (70248578464206) false = box27686_0_gram628_left := by decide +kernel

private def box27686_0_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram628_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram628_right : Option (Grid 12) := box27686_0_gram628_rightRows.map Grid.ofRows
private theorem box27686_0_gram628_right_eq : splitChild? row27686Orientation.signs box27686_0_gram628_run0 0 0 3 7 (70248578464206) true = box27686_0_gram628_right := by decide +kernel

private theorem box27686_0_gram629_run : box27686_0_gram628_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram628_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram628_left

private def box27686_0_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram628_left 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram629_left : Option (Grid 12) := box27686_0_gram629_leftRows.map Grid.ofRows
private theorem box27686_0_gram629_left_eq : splitChild? row27686Orientation.signs box27686_0_gram628_left 0 0 1 7 (-73098229017058) false = box27686_0_gram629_left := by decide +kernel

private def box27686_0_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram628_left 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram629_right : Option (Grid 12) := box27686_0_gram629_rightRows.map Grid.ofRows
private theorem box27686_0_gram629_right_eq : splitChild? row27686Orientation.signs box27686_0_gram628_left 0 0 1 7 (-73098229017058) true = box27686_0_gram629_right := by decide +kernel

private def box27686_0_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram629_left.bind (run row27686Orientation.signs 32 0x609496a390a3a693a983a6536492a38296726472637260727691826186b963b996b8b39842a761a59783967287a1a621862192a0a490984084a782a761a592a390a3879384938193a983978398738273807376a2a62198a042a0a94097409140981087a380a3a2732173a073a051a3414031327050739143a471437197317031))).map Grid.toRows)
private def box27686_0_gram630_run0 : Option (Grid 12) := box27686_0_gram630_run0Rows.map Grid.ofRows
private theorem box27686_0_gram630_run0_eq : (box27686_0_gram629_left.bind (run row27686Orientation.signs 32 0x609496a390a3a693a983a6536492a38296726472637260727691826186b963b996b8b39842a761a59783967287a1a621862192a0a490984084a782a761a592a390a3879384938193a983978398738273807376a2a62198a042a0a94097409140981087a380a3a2732173a073a051a3414031327050739143a471437197317031)) = box27686_0_gram630_run0 := by decide +kernel

private def box27686_0_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram630_run0.bind (run row27686Orientation.signs 32 0x609496a390a3a693a983a6536492a38296726472637260727691826186b963b996b8b39842a761a59783967287a1a621862192a0a490984084a782a761a592a3))).map Grid.toRows)
private def box27686_0_gram630_run32 : Option (Grid 12) := box27686_0_gram630_run32Rows.map Grid.ofRows
private theorem box27686_0_gram630_run32_eq : (box27686_0_gram630_run0.bind (run row27686Orientation.signs 32 0x609496a390a3a693a983a6536492a38296726472637260727691826186b963b996b8b39842a761a59783967287a1a621862192a0a490984084a782a761a592a3)) = box27686_0_gram630_run32 := by decide +kernel

private theorem box27686_0_gram630_run : box27686_0_gram629_left.bind (run row27686Orientation.signs 64 0x609496a390a3a693a983a6536492a38296726472637260727691826186b963b996b8b39842a761a59783967287a1a621862192a0a490984084a782a761a592a390a3879384938193a983978398738273807376a2a62198a042a0a94097409140981087a380a3a2732173a073a051a3414031327050739143a471437197317031) = box27686_0_gram630_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x609496a390a3a693a983a6536492a38296726472637260727691826186b963b996b8b39842a761a59783967287a1a621862192a0a490984084a782a761a592a390a3879384938193a983978398738273807376a2a62198a042a0a94097409140981087a380a3a2732173a073a051a3414031327050739143a471437197317031 box27686_0_gram630_run0_eq (box27686_0_gram630_run32_eq)

def box27686_0_gram630 : Tree 12 := .close 64 0x609496a390a3a693a983a6536492a38296726472637260727691826186b963b996b8b39842a761a59783967287a1a621862192a0a490984084a782a761a592a390a3879384938193a983978398738273807376a2a62198a042a0a94097409140981087a380a3a2732173a073a051a3414031327050739143a471437197317031
private theorem box27686_0_gram630_checked : box27686_0_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram630_run (by decide +kernel)

private def box27686_0_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram629_right.bind (run row27686Orientation.signs 32 0x84a787938493a940984097408493807363729871a0519741503184a787a3a2732173765363725371a3414031327050739143a07275a1a471a371637143717031))).map Grid.toRows)
private def box27686_0_gram631_run0 : Option (Grid 12) := box27686_0_gram631_run0Rows.map Grid.ofRows
private theorem box27686_0_gram631_run0_eq : (box27686_0_gram629_right.bind (run row27686Orientation.signs 32 0x84a787938493a940984097408493807363729871a0519741503184a787a3a2732173765363725371a3414031327050739143a07275a1a471a371637143717031)) = box27686_0_gram631_run0 := by decide +kernel

private theorem box27686_0_gram631_run : box27686_0_gram629_right.bind (run row27686Orientation.signs 32 0x84a787938493a940984097408493807363729871a0519741503184a787a3a2732173765363725371a3414031327050739143a07275a1a471a371637143717031) = box27686_0_gram631_run0 :=
  box27686_0_gram631_run0_eq

private def box27686_0_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram631_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram631_left : Option (Grid 12) := box27686_0_gram631_leftRows.map Grid.ofRows
private theorem box27686_0_gram631_left_eq : splitChild? row27686Orientation.signs box27686_0_gram631_run0 0 0 1 10 (144484250148832) false = box27686_0_gram631_left := by decide +kernel

private def box27686_0_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram631_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram631_right : Option (Grid 12) := box27686_0_gram631_rightRows.map Grid.ofRows
private theorem box27686_0_gram631_right_eq : splitChild? row27686Orientation.signs box27686_0_gram631_run0 0 0 1 10 (144484250148832) true = box27686_0_gram631_right := by decide +kernel

private def box27686_0_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram631_left.bind (run row27686Orientation.signs 32 0x862121a086b996b882a786a561a5a08498a396a382a38193a9838573a273807396726352857153718741a341a62192a082a0a490a9409840914084a761a5a67597a387a390a380a3a983a273527376a275a1a471a371a051a341a6219840))).map Grid.toRows)
private def box27686_0_gram632_run0 : Option (Grid 12) := box27686_0_gram632_run0Rows.map Grid.ofRows
private theorem box27686_0_gram632_run0_eq : (box27686_0_gram631_left.bind (run row27686Orientation.signs 32 0x862121a086b996b882a786a561a5a08498a396a382a38193a9838573a273807396726352857153718741a341a62192a082a0a490a9409840914084a761a5a67597a387a390a380a3a983a273527376a275a1a471a371a051a341a6219840)) = box27686_0_gram632_run0 := by decide +kernel

private def box27686_0_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram632_run0.bind (run row27686Orientation.signs 15 0x862121a086b996b882a786a561a5a08498a396a382a38193a9838573a273))).map Grid.toRows)
private def box27686_0_gram632_run32 : Option (Grid 12) := box27686_0_gram632_run32Rows.map Grid.ofRows
private theorem box27686_0_gram632_run32_eq : (box27686_0_gram632_run0.bind (run row27686Orientation.signs 15 0x862121a086b996b882a786a561a5a08498a396a382a38193a9838573a273)) = box27686_0_gram632_run32 := by decide +kernel

private theorem box27686_0_gram632_run : box27686_0_gram631_left.bind (run row27686Orientation.signs 47 0x862121a086b996b882a786a561a5a08498a396a382a38193a9838573a273807396726352857153718741a341a62192a082a0a490a9409840914084a761a5a67597a387a390a380a3a983a273527376a275a1a471a371a051a341a6219840) = box27686_0_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x862121a086b996b882a786a561a5a08498a396a382a38193a9838573a273807396726352857153718741a341a62192a082a0a490a9409840914084a761a5a67597a387a390a380a3a983a273527376a275a1a471a371a051a341a6219840 box27686_0_gram632_run0_eq (box27686_0_gram632_run32_eq)

def box27686_0_gram632 : Tree 12 := .close 47 0x862121a086b996b882a786a561a5a08498a396a382a38193a9838573a273807396726352857153718741a341a62192a082a0a490a9409840914084a761a5a67597a387a390a380a3a983a273527376a275a1a471a371a051a341a6219840
private theorem box27686_0_gram632_checked : box27686_0_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram632_run (by decide +kernel)

private def box27686_0_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram631_right.bind (run row27686Orientation.signs 32 0x98b696759562967195718621762161a592a382a3a273827352732173914376929672a341a62192a032a0a940984084a743a782a721a761a5a67597a387a390a380a3a983a27375a1a471a341))).map Grid.toRows)
private def box27686_0_gram633_run0 : Option (Grid 12) := box27686_0_gram633_run0Rows.map Grid.ofRows
private theorem box27686_0_gram633_run0_eq : (box27686_0_gram631_right.bind (run row27686Orientation.signs 32 0x98b696759562967195718621762161a592a382a3a273827352732173914376929672a341a62192a032a0a940984084a743a782a721a761a5a67597a387a390a380a3a983a27375a1a471a341)) = box27686_0_gram633_run0 := by decide +kernel

private def box27686_0_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram633_run0.bind (run row27686Orientation.signs 6 0x98b696759562967195718621))).map Grid.toRows)
private def box27686_0_gram633_run32 : Option (Grid 12) := box27686_0_gram633_run32Rows.map Grid.ofRows
private theorem box27686_0_gram633_run32_eq : (box27686_0_gram633_run0.bind (run row27686Orientation.signs 6 0x98b696759562967195718621)) = box27686_0_gram633_run32 := by decide +kernel

private theorem box27686_0_gram633_run : box27686_0_gram631_right.bind (run row27686Orientation.signs 38 0x98b696759562967195718621762161a592a382a3a273827352732173914376929672a341a62192a032a0a940984084a743a782a721a761a5a67597a387a390a380a3a983a27375a1a471a341) = box27686_0_gram633_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b696759562967195718621762161a592a382a3a273827352732173914376929672a341a62192a032a0a940984084a743a782a721a761a5a67597a387a390a380a3a983a27375a1a471a341 box27686_0_gram633_run0_eq (box27686_0_gram633_run32_eq)

def box27686_0_gram633 : Tree 12 := .close 38 0x98b696759562967195718621762161a592a382a3a273827352732173914376929672a341a62192a032a0a940984084a743a782a721a761a5a67597a387a390a380a3a983a27375a1a471a341
private theorem box27686_0_gram633_checked : box27686_0_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram633_run (by decide +kernel)

def box27686_0_gram631 : Tree 12 := .split 32 0x84a787938493a940984097408493807363729871a0519741503184a787a3a2732173765363725371a3414031327050739143a07275a1a471a371637143717031 1 10 (144484250148832) box27686_0_gram632 box27686_0_gram633
private theorem box27686_0_gram631_checked : box27686_0_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram631_run box27686_0_gram631_left_eq box27686_0_gram631_right_eq box27686_0_gram632_checked box27686_0_gram633_checked

def box27686_0_gram629 : Tree 12 := .split 0 0x0 1 7 (-73098229017058) box27686_0_gram630 box27686_0_gram631
private theorem box27686_0_gram629_checked : box27686_0_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram628_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram629_run box27686_0_gram629_left_eq box27686_0_gram629_right_eq box27686_0_gram630_checked box27686_0_gram631_checked

private def box27686_0_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram628_right.bind (run row27686Orientation.signs 3 0xa05150737031))).map Grid.toRows)
private def box27686_0_gram634_run0 : Option (Grid 12) := box27686_0_gram634_run0Rows.map Grid.ofRows
private theorem box27686_0_gram634_run0_eq : (box27686_0_gram628_right.bind (run row27686Orientation.signs 3 0xa05150737031)) = box27686_0_gram634_run0 := by decide +kernel

private theorem box27686_0_gram634_run : box27686_0_gram628_right.bind (run row27686Orientation.signs 3 0xa05150737031) = box27686_0_gram634_run0 :=
  box27686_0_gram634_run0_eq

private def box27686_0_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram634_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram634_left : Option (Grid 12) := box27686_0_gram634_leftRows.map Grid.ofRows
private theorem box27686_0_gram634_left_eq : splitChild? row27686Orientation.signs box27686_0_gram634_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram634_left := by decide +kernel

private def box27686_0_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram634_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram634_right : Option (Grid 12) := box27686_0_gram634_rightRows.map Grid.ofRows
private theorem box27686_0_gram634_right_eq : splitChild? row27686Orientation.signs box27686_0_gram634_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram634_right := by decide +kernel

private def box27686_0_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram634_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5a621862182a0984082a761a58741a62184a061a581938073a6219840954084a7a2732173874150313270a94087a38493a983547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a371437175317031))).map Grid.toRows)
private def box27686_0_gram635_run0 : Option (Grid 12) := box27686_0_gram635_run0Rows.map Grid.ofRows
private theorem box27686_0_gram635_run0_eq : (box27686_0_gram634_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5a621862182a0984082a761a58741a62184a061a581938073a6219840954084a7a2732173874150313270a94087a38493a983547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a371437175317031)) = box27686_0_gram635_run0 := by decide +kernel

private def box27686_0_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram635_run0.bind (run row27686Orientation.signs 20 0x86b996b898b696a5a621862182a0984082a761a58741a62184a061a581938073a6219840954084a7))).map Grid.toRows)
private def box27686_0_gram635_run32 : Option (Grid 12) := box27686_0_gram635_run32Rows.map Grid.ofRows
private theorem box27686_0_gram635_run32_eq : (box27686_0_gram635_run0.bind (run row27686Orientation.signs 20 0x86b996b898b696a5a621862182a0984082a761a58741a62184a061a581938073a6219840954084a7)) = box27686_0_gram635_run32 := by decide +kernel

private theorem box27686_0_gram635_run : box27686_0_gram634_left.bind (run row27686Orientation.signs 52 0x86b996b898b696a5a621862182a0984082a761a58741a62184a061a581938073a6219840954084a7a2732173874150313270a94087a38493a983547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a371437175317031) = box27686_0_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b696a5a621862182a0984082a761a58741a62184a061a581938073a6219840954084a7a2732173874150313270a94087a38493a983547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a371437175317031 box27686_0_gram635_run0_eq (box27686_0_gram635_run32_eq)

def box27686_0_gram635 : Tree 12 := .close 52 0x86b996b898b696a5a621862182a0984082a761a58741a62184a061a581938073a6219840954084a7a2732173874150313270a94087a38493a983547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a371437175317031
private theorem box27686_0_gram635_checked : box27686_0_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram635_run (by decide +kernel)

private def box27686_0_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram634_right.bind (run row27686Orientation.signs 11 0x5031849353714031327098108073914375a143717031))).map Grid.toRows)
private def box27686_0_gram636_run0 : Option (Grid 12) := box27686_0_gram636_run0Rows.map Grid.ofRows
private theorem box27686_0_gram636_run0_eq : (box27686_0_gram634_right.bind (run row27686Orientation.signs 11 0x5031849353714031327098108073914375a143717031)) = box27686_0_gram636_run0 := by decide +kernel

private theorem box27686_0_gram636_run : box27686_0_gram634_right.bind (run row27686Orientation.signs 11 0x5031849353714031327098108073914375a143717031) = box27686_0_gram636_run0 :=
  box27686_0_gram636_run0_eq

private def box27686_0_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram636_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram636_left : Option (Grid 12) := box27686_0_gram636_leftRows.map Grid.ofRows
private theorem box27686_0_gram636_left_eq : splitChild? row27686Orientation.signs box27686_0_gram636_run0 0 0 1 10 (144484250148832) false = box27686_0_gram636_left := by decide +kernel

private def box27686_0_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram636_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram636_right : Option (Grid 12) := box27686_0_gram636_rightRows.map Grid.ofRows
private theorem box27686_0_gram636_right_eq : splitChild? row27686Orientation.signs box27686_0_gram636_run0 0 0 1 10 (144484250148832) true = box27686_0_gram636_right := by decide +kernel

private def box27686_0_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram636_left.bind (run row27686Orientation.signs 14 0x93a8a39898a3a983a341a940984084a743a787a380a3a471a371a051))).map Grid.toRows)
private def box27686_0_gram637_run0 : Option (Grid 12) := box27686_0_gram637_run0Rows.map Grid.ofRows
private theorem box27686_0_gram637_run0_eq : (box27686_0_gram636_left.bind (run row27686Orientation.signs 14 0x93a8a39898a3a983a341a940984084a743a787a380a3a471a371a051)) = box27686_0_gram637_run0 := by decide +kernel

private theorem box27686_0_gram637_run : box27686_0_gram636_left.bind (run row27686Orientation.signs 14 0x93a8a39898a3a983a341a940984084a743a787a380a3a471a371a051) = box27686_0_gram637_run0 :=
  box27686_0_gram637_run0_eq

def box27686_0_gram637 : Tree 12 := .close 14 0x93a8a39898a3a983a341a940984084a743a787a380a3a471a371a051
private theorem box27686_0_gram637_checked : box27686_0_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram637_run (by decide +kernel)

private def box27686_0_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram636_right.bind (run row27686Orientation.signs 32 0x98b686a5967597838573954395718741a6217621984097409140213084a743a732a721a761a597a387a390a38493a983a27376a254715371a3414031a62132a0a9409840213084a743a732a761a5a67587a3a27375a1a471a051a341))).map Grid.toRows)
private def box27686_0_gram638_run0 : Option (Grid 12) := box27686_0_gram638_run0Rows.map Grid.ofRows
private theorem box27686_0_gram638_run0_eq : (box27686_0_gram636_right.bind (run row27686Orientation.signs 32 0x98b686a5967597838573954395718741a6217621984097409140213084a743a732a721a761a597a387a390a38493a983a27376a254715371a3414031a62132a0a9409840213084a743a732a761a5a67587a3a27375a1a471a051a341)) = box27686_0_gram638_run0 := by decide +kernel

private def box27686_0_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram638_run0.bind (run row27686Orientation.signs 14 0x98b686a5967597838573954395718741a62176219840974091402130))).map Grid.toRows)
private def box27686_0_gram638_run32 : Option (Grid 12) := box27686_0_gram638_run32Rows.map Grid.ofRows
private theorem box27686_0_gram638_run32_eq : (box27686_0_gram638_run0.bind (run row27686Orientation.signs 14 0x98b686a5967597838573954395718741a62176219840974091402130)) = box27686_0_gram638_run32 := by decide +kernel

private theorem box27686_0_gram638_run : box27686_0_gram636_right.bind (run row27686Orientation.signs 46 0x98b686a5967597838573954395718741a6217621984097409140213084a743a732a721a761a597a387a390a38493a983a27376a254715371a3414031a62132a0a9409840213084a743a732a761a5a67587a3a27375a1a471a051a341) = box27686_0_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b686a5967597838573954395718741a6217621984097409140213084a743a732a721a761a597a387a390a38493a983a27376a254715371a3414031a62132a0a9409840213084a743a732a761a5a67587a3a27375a1a471a051a341 box27686_0_gram638_run0_eq (box27686_0_gram638_run32_eq)

def box27686_0_gram638 : Tree 12 := .close 46 0x98b686a5967597838573954395718741a6217621984097409140213084a743a732a721a761a597a387a390a38493a983a27376a254715371a3414031a62132a0a9409840213084a743a732a761a5a67587a3a27375a1a471a051a341
private theorem box27686_0_gram638_checked : box27686_0_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram638_run (by decide +kernel)

def box27686_0_gram636 : Tree 12 := .split 11 0x5031849353714031327098108073914375a143717031 1 10 (144484250148832) box27686_0_gram637 box27686_0_gram638
private theorem box27686_0_gram636_checked : box27686_0_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram634_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram636_run box27686_0_gram636_left_eq box27686_0_gram636_right_eq box27686_0_gram637_checked box27686_0_gram638_checked

def box27686_0_gram634 : Tree 12 := .split 3 0xa05150737031 1 7 (-73098229017058) box27686_0_gram635 box27686_0_gram636
private theorem box27686_0_gram634_checked : box27686_0_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram628_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram634_run box27686_0_gram634_left_eq box27686_0_gram634_right_eq box27686_0_gram635_checked box27686_0_gram636_checked

def box27686_0_gram628 : Tree 12 := .split 1 0x61a5 3 7 (70248578464206) box27686_0_gram629 box27686_0_gram634
private theorem box27686_0_gram628_checked : box27686_0_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram622_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram628_run box27686_0_gram628_left_eq box27686_0_gram628_right_eq box27686_0_gram629_checked box27686_0_gram634_checked

def box27686_0_gram622 : Tree 12 := .split 8 0x923043714351a9419541a47154717031 1 10 (132586579960203) box27686_0_gram623 box27686_0_gram628
private theorem box27686_0_gram622_checked : box27686_0_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram614_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram622_run box27686_0_gram622_left_eq box27686_0_gram622_right_eq box27686_0_gram623_checked box27686_0_gram628_checked

def box27686_0_gram614 : Tree 12 := .split 0 0x0 1 7 (-84995899205687) box27686_0_gram615 box27686_0_gram622
theorem box27686_0_gram614_checked : box27686_0_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram613_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram614_run box27686_0_gram614_left_eq box27686_0_gram614_right_eq box27686_0_gram615_checked box27686_0_gram622_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
