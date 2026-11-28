module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram616_run : box27686_1_gram615_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram615_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram615_left

private def box27686_1_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram615_left 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram616_left : Option (Grid 12) := box27686_1_gram616_leftRows.map Grid.ofRows
private theorem box27686_1_gram616_left_eq : splitChild? row27686Orientation.signs box27686_1_gram615_left 0 0 1 7 (-85399659460456) false = box27686_1_gram616_left := by decide +kernel

private def box27686_1_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram615_left 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram616_right : Option (Grid 12) := box27686_1_gram616_rightRows.map Grid.ofRows
private theorem box27686_1_gram616_right_eq : splitChild? row27686Orientation.signs box27686_1_gram615_left 0 0 1 7 (-85399659460456) true = box27686_1_gram616_right := by decide +kernel

private def box27686_1_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram616_left.bind (run row27686Orientation.signs 8 0xa9748073507343713271973175317031))).map Grid.toRows)
private def box27686_1_gram617_run0 : Option (Grid 12) := box27686_1_gram617_run0Rows.map Grid.ofRows
private theorem box27686_1_gram617_run0_eq : (box27686_1_gram616_left.bind (run row27686Orientation.signs 8 0xa9748073507343713271973175317031)) = box27686_1_gram617_run0 := by decide +kernel

private theorem box27686_1_gram617_run : box27686_1_gram616_left.bind (run row27686Orientation.signs 8 0xa9748073507343713271973175317031) = box27686_1_gram617_run0 :=
  box27686_1_gram617_run0_eq

private def box27686_1_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram617_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram617_left : Option (Grid 12) := box27686_1_gram617_leftRows.map Grid.ofRows
private theorem box27686_1_gram617_left_eq : splitChild? row27686Orientation.signs box27686_1_gram617_run0 0 0 1 10 (132902723294452) false = box27686_1_gram617_left := by decide +kernel

private def box27686_1_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram617_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram617_right : Option (Grid 12) := box27686_1_gram617_rightRows.map Grid.ofRows
private theorem box27686_1_gram617_right_eq : splitChild? row27686Orientation.signs box27686_1_gram617_run0 0 0 1 10 (132902723294452) true = box27686_1_gram617_right := by decide +kernel

private def box27686_1_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram617_left.bind (run row27686Orientation.signs 9 0xa983a34143517051507375a154a1a471a051))).map Grid.toRows)
private def box27686_1_gram618_run0 : Option (Grid 12) := box27686_1_gram618_run0Rows.map Grid.ofRows
private theorem box27686_1_gram618_run0_eq : (box27686_1_gram617_left.bind (run row27686Orientation.signs 9 0xa983a34143517051507375a154a1a471a051)) = box27686_1_gram618_run0 := by decide +kernel

private theorem box27686_1_gram618_run : box27686_1_gram617_left.bind (run row27686Orientation.signs 9 0xa983a34143517051507375a154a1a471a051) = box27686_1_gram618_run0 :=
  box27686_1_gram618_run0_eq

private def box27686_1_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram618_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram618_left : Option (Grid 12) := box27686_1_gram618_leftRows.map Grid.ofRows
private theorem box27686_1_gram618_left_eq : splitChild? row27686Orientation.signs box27686_1_gram618_run0 0 0 3 7 (70578587032875) false = box27686_1_gram618_left := by decide +kernel

private def box27686_1_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram618_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram618_right : Option (Grid 12) := box27686_1_gram618_rightRows.map Grid.ofRows
private theorem box27686_1_gram618_right_eq : splitChild? row27686Orientation.signs box27686_1_gram618_run0 0 0 3 7 (70578587032875) true = box27686_1_gram618_right := by decide +kernel

private def box27686_1_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram618_left.bind (run row27686Orientation.signs 24 0xa741a490a98080a990a8a0848493a9839873807398a084a09870a940974084a787a380a3a983a073a341403143717031))).map Grid.toRows)
private def box27686_1_gram619_run0 : Option (Grid 12) := box27686_1_gram619_run0Rows.map Grid.ofRows
private theorem box27686_1_gram619_run0_eq : (box27686_1_gram618_left.bind (run row27686Orientation.signs 24 0xa741a490a98080a990a8a0848493a9839873807398a084a09870a940974084a787a380a3a983a073a341403143717031)) = box27686_1_gram619_run0 := by decide +kernel

private theorem box27686_1_gram619_run : box27686_1_gram618_left.bind (run row27686Orientation.signs 24 0xa741a490a98080a990a8a0848493a9839873807398a084a09870a940974084a787a380a3a983a073a341403143717031) = box27686_1_gram619_run0 :=
  box27686_1_gram619_run0_eq

def box27686_1_gram619 : Tree 12 := .close 24 0xa741a490a98080a990a8a0848493a9839873807398a084a09870a940974084a787a380a3a983a073a341403143717031
private theorem box27686_1_gram619_checked : box27686_1_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram618_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram619_run (by decide +kernel)

private def box27686_1_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram618_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031))).map Grid.toRows)
private def box27686_1_gram620_run0 : Option (Grid 12) := box27686_1_gram620_run0Rows.map Grid.ofRows
private theorem box27686_1_gram620_run0_eq : (box27686_1_gram618_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031)) = box27686_1_gram620_run0 := by decide +kernel

private theorem box27686_1_gram620_run : box27686_1_gram618_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031) = box27686_1_gram620_run0 :=
  box27686_1_gram620_run0_eq

def box27686_1_gram620 : Tree 12 := .close 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031
private theorem box27686_1_gram620_checked : box27686_1_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram618_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram620_run (by decide +kernel)

def box27686_1_gram618 : Tree 12 := .split 9 0xa983a34143517051507375a154a1a471a051 3 7 (70578587032875) box27686_1_gram619 box27686_1_gram620
private theorem box27686_1_gram618_checked : box27686_1_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram617_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram618_run box27686_1_gram618_left_eq box27686_1_gram618_right_eq box27686_1_gram619_checked box27686_1_gram620_checked

private def box27686_1_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram617_right.bind (run row27686Orientation.signs 32 0xa490a983a273a073a341403198a03270a940984084a787a380a38493a983a0734351a0517051a3415031984084a7a37587a38493547153714351a3414031923061a5437575a154a1a471))).map Grid.toRows)
private def box27686_1_gram621_run0 : Option (Grid 12) := box27686_1_gram621_run0Rows.map Grid.ofRows
private theorem box27686_1_gram621_run0_eq : (box27686_1_gram617_right.bind (run row27686Orientation.signs 32 0xa490a983a273a073a341403198a03270a940984084a787a380a38493a983a0734351a0517051a3415031984084a7a37587a38493547153714351a3414031923061a5437575a154a1a471)) = box27686_1_gram621_run0 := by decide +kernel

private def box27686_1_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram621_run0.bind (run row27686Orientation.signs 5 0xa490a983a273a073a341))).map Grid.toRows)
private def box27686_1_gram621_run32 : Option (Grid 12) := box27686_1_gram621_run32Rows.map Grid.ofRows
private theorem box27686_1_gram621_run32_eq : (box27686_1_gram621_run0.bind (run row27686Orientation.signs 5 0xa490a983a273a073a341)) = box27686_1_gram621_run32 := by decide +kernel

private theorem box27686_1_gram621_run : box27686_1_gram617_right.bind (run row27686Orientation.signs 37 0xa490a983a273a073a341403198a03270a940984084a787a380a38493a983a0734351a0517051a3415031984084a7a37587a38493547153714351a3414031923061a5437575a154a1a471) = box27686_1_gram621_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa490a983a273a073a341403198a03270a940984084a787a380a38493a983a0734351a0517051a3415031984084a7a37587a38493547153714351a3414031923061a5437575a154a1a471 box27686_1_gram621_run0_eq (box27686_1_gram621_run32_eq)

private def box27686_1_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram621_run32 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram621_left : Option (Grid 12) := box27686_1_gram621_leftRows.map Grid.ofRows
private theorem box27686_1_gram621_left_eq : splitChild? row27686Orientation.signs box27686_1_gram621_run32 0 0 3 7 (70578587032875) false = box27686_1_gram621_left := by decide +kernel

private def box27686_1_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram621_run32 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram621_right : Option (Grid 12) := box27686_1_gram621_rightRows.map Grid.ofRows
private theorem box27686_1_gram621_right_eq : splitChild? row27686Orientation.signs box27686_1_gram621_run32 0 0 3 7 (70578587032875) true = box27686_1_gram621_right := by decide +kernel

private def box27686_1_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram621_left.bind (run row27686Orientation.signs 32 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371a341403187a084a032a0a490a9409840b3a980a943a7a37575a390a3b79387938493a983a273a0738073a341403198a087a084a032a0a490a9409740b3a980a9b39843a790a3a983a273a07380736372a341403198a032a0a490a94043a787a3a983a273a0738073a341403132a0a49043a7a37587a3a273a0735371703132a0))).map Grid.toRows)
private def box27686_1_gram622_run0 : Option (Grid 12) := box27686_1_gram622_run0Rows.map Grid.ofRows
private theorem box27686_1_gram622_run0_eq : (box27686_1_gram621_left.bind (run row27686Orientation.signs 32 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371a341403187a084a032a0a490a9409840b3a980a943a7a37575a390a3b79387938493a983a273a0738073a341403198a087a084a032a0a490a9409740b3a980a9b39843a790a3a983a273a07380736372a341403198a032a0a490a94043a787a3a983a273a0738073a341403132a0a49043a7a37587a3a273a0735371703132a0)) = box27686_1_gram622_run0 := by decide +kernel

private def box27686_1_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram622_run0.bind (run row27686Orientation.signs 32 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371a341403187a084a032a0a490a9409840b3a980a943a7a37575a390a3b79387938493a983a273a0738073a341403198a087a084a032a0a490a9409740b3a980a9))).map Grid.toRows)
private def box27686_1_gram622_run32 : Option (Grid 12) := box27686_1_gram622_run32Rows.map Grid.ofRows
private theorem box27686_1_gram622_run32_eq : (box27686_1_gram622_run0.bind (run row27686Orientation.signs 32 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371a341403187a084a032a0a490a9409840b3a980a943a7a37575a390a3b79387938493a983a273a0738073a341403198a087a084a032a0a490a9409740b3a980a9)) = box27686_1_gram622_run32 := by decide +kernel

private def box27686_1_gram622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram622_run32.bind (run row27686Orientation.signs 32 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371))).map Grid.toRows)
private def box27686_1_gram622_run64 : Option (Grid 12) := box27686_1_gram622_run64Rows.map Grid.ofRows
private theorem box27686_1_gram622_run64_eq : (box27686_1_gram622_run32.bind (run row27686Orientation.signs 32 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371)) = box27686_1_gram622_run64 := by decide +kernel

private def box27686_1_gram622_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram622_run64.bind (run row27686Orientation.signs 32 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a2735273))).map Grid.toRows)
private def box27686_1_gram622_run96 : Option (Grid 12) := box27686_1_gram622_run96Rows.map Grid.ofRows
private theorem box27686_1_gram622_run96_eq : (box27686_1_gram622_run64.bind (run row27686Orientation.signs 32 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a2735273)) = box27686_1_gram622_run96 := by decide +kernel

private def box27686_1_gram622_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram622_run96.bind (run row27686Orientation.signs 31 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792))).map Grid.toRows)
private def box27686_1_gram622_run128 : Option (Grid 12) := box27686_1_gram622_run128Rows.map Grid.ofRows
private theorem box27686_1_gram622_run128_eq : (box27686_1_gram622_run96.bind (run row27686Orientation.signs 31 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792)) = box27686_1_gram622_run128 := by decide +kernel

private theorem box27686_1_gram622_run : box27686_1_gram621_left.bind (run row27686Orientation.signs 159 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371a341403187a084a032a0a490a9409840b3a980a943a7a37575a390a3b79387938493a983a273a0738073a341403198a087a084a032a0a490a9409740b3a980a9b39843a790a3a983a273a07380736372a341403198a032a0a490a94043a787a3a983a273a0738073a341403132a0a49043a7a37587a3a273a0735371703132a0) = box27686_1_gram622_run128 :=
  run_from_eq row27686Orientation.signs 32 127 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371a341403187a084a032a0a490a9409840b3a980a943a7a37575a390a3b79387938493a983a273a0738073a341403198a087a084a032a0a490a9409740b3a980a9b39843a790a3a983a273a07380736372a341403198a032a0a490a94043a787a3a983a273a0738073a341403132a0a49043a7a37587a3a273a0735371703132a0 box27686_1_gram622_run0_eq (run_from_eq row27686Orientation.signs 32 95 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371a341403187a084a032a0a490a9409840b3a980a943a7a37575a390a3b79387938493a983a273a0738073a341403198a087a084a032a0a490a9409740b3a980a9 box27686_1_gram622_run32_eq (run_from_eq row27686Orientation.signs 32 63 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371 box27686_1_gram622_run64_eq (run_from_eq row27686Orientation.signs 32 31 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a2735273 box27686_1_gram622_run96_eq (box27686_1_gram622_run128_eq))))

def box27686_1_gram622 : Tree 12 := .close 159 0xb273b763b753b79276929672b762b5627652b35263527532537192a032a0a94063b996b8b39852b6b26575a3b2a390a3a9839783b573a2735273a073b792b7625371a3414031862192a082a032a0a490a9409840974080a9b39843a782a752b661a5a375b26587a375a3b2a390a3879384938193a9839783b573a273527391732173a073807353717051a3414031a62187a084a032a0a490a9409840974080a9b39843a7a375917475a390a38493a983b7839783a2732173a07380735371a341403187a084a032a0a490a9409840b3a980a943a7a37575a390a3b79387938493a983a273a0738073a341403198a087a084a032a0a490a9409740b3a980a9b39843a790a3a983a273a07380736372a341403198a032a0a490a94043a787a3a983a273a0738073a341403132a0a49043a7a37587a3a273a0735371703132a0
private theorem box27686_1_gram622_checked : box27686_1_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram621_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram622_run (by decide +kernel)

private def box27686_1_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram621_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_1_gram623_run0 : Option (Grid 12) := box27686_1_gram623_run0Rows.map Grid.ofRows
private theorem box27686_1_gram623_run0_eq : (box27686_1_gram621_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_1_gram623_run0 := by decide +kernel

private theorem box27686_1_gram623_run : box27686_1_gram621_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_1_gram623_run0 :=
  box27686_1_gram623_run0_eq

def box27686_1_gram623 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_1_gram623_checked : box27686_1_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram621_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram623_run (by decide +kernel)

def box27686_1_gram621 : Tree 12 := .split 37 0xa490a983a273a073a341403198a03270a940984084a787a380a38493a983a0734351a0517051a3415031984084a7a37587a38493547153714351a3414031923061a5437575a154a1a471 3 7 (70578587032875) box27686_1_gram622 box27686_1_gram623
private theorem box27686_1_gram621_checked : box27686_1_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram617_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram621_run box27686_1_gram621_left_eq box27686_1_gram621_right_eq box27686_1_gram622_checked box27686_1_gram623_checked

def box27686_1_gram617 : Tree 12 := .split 8 0xa9748073507343713271973175317031 1 10 (132902723294452) box27686_1_gram618 box27686_1_gram621
private theorem box27686_1_gram617_checked : box27686_1_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram616_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram617_run box27686_1_gram617_left_eq box27686_1_gram617_right_eq box27686_1_gram618_checked box27686_1_gram621_checked

private def box27686_1_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram616_right.bind (run row27686Orientation.signs 7 0x92304351a9419541a47154717031))).map Grid.toRows)
private def box27686_1_gram624_run0 : Option (Grid 12) := box27686_1_gram624_run0Rows.map Grid.ofRows
private theorem box27686_1_gram624_run0_eq : (box27686_1_gram616_right.bind (run row27686Orientation.signs 7 0x92304351a9419541a47154717031)) = box27686_1_gram624_run0 := by decide +kernel

private theorem box27686_1_gram624_run : box27686_1_gram616_right.bind (run row27686Orientation.signs 7 0x92304351a9419541a47154717031) = box27686_1_gram624_run0 :=
  box27686_1_gram624_run0_eq

private def box27686_1_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram624_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram624_left : Option (Grid 12) := box27686_1_gram624_leftRows.map Grid.ofRows
private theorem box27686_1_gram624_left_eq : splitChild? row27686Orientation.signs box27686_1_gram624_run0 0 0 1 10 (132902723294452) false = box27686_1_gram624_left := by decide +kernel

private def box27686_1_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram624_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram624_right : Option (Grid 12) := box27686_1_gram624_rightRows.map Grid.ofRows
private theorem box27686_1_gram624_right_eq : splitChild? row27686Orientation.signs box27686_1_gram624_run0 0 0 1 10 (132902723294452) true = box27686_1_gram624_right := by decide +kernel

private def box27686_1_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram624_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_1_gram625_run0 : Option (Grid 12) := box27686_1_gram625_run0Rows.map Grid.ofRows
private theorem box27686_1_gram625_run0_eq : (box27686_1_gram624_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_1_gram625_run0 := by decide +kernel

private theorem box27686_1_gram625_run : box27686_1_gram624_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_1_gram625_run0 :=
  box27686_1_gram625_run0_eq

private def box27686_1_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram625_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram625_left : Option (Grid 12) := box27686_1_gram625_leftRows.map Grid.ofRows
private theorem box27686_1_gram625_left_eq : splitChild? row27686Orientation.signs box27686_1_gram625_run0 0 0 3 7 (70578587032875) false = box27686_1_gram625_left := by decide +kernel

private def box27686_1_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram625_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram625_right : Option (Grid 12) := box27686_1_gram625_rightRows.map Grid.ofRows
private theorem box27686_1_gram625_right_eq : splitChild? row27686Orientation.signs box27686_1_gram625_run0 0 0 3 7 (70578587032875) true = box27686_1_gram625_right := by decide +kernel

private def box27686_1_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram625_left.bind (run row27686Orientation.signs 19 0x849398a084a09840a9838073a9409840843087a3a0738073a341403187a38493a37143717031))).map Grid.toRows)
private def box27686_1_gram626_run0 : Option (Grid 12) := box27686_1_gram626_run0Rows.map Grid.ofRows
private theorem box27686_1_gram626_run0_eq : (box27686_1_gram625_left.bind (run row27686Orientation.signs 19 0x849398a084a09840a9838073a9409840843087a3a0738073a341403187a38493a37143717031)) = box27686_1_gram626_run0 := by decide +kernel

private theorem box27686_1_gram626_run : box27686_1_gram625_left.bind (run row27686Orientation.signs 19 0x849398a084a09840a9838073a9409840843087a3a0738073a341403187a38493a37143717031) = box27686_1_gram626_run0 :=
  box27686_1_gram626_run0_eq

private def box27686_1_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram626_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram626_left : Option (Grid 12) := box27686_1_gram626_leftRows.map Grid.ofRows
private theorem box27686_1_gram626_left_eq : splitChild? row27686Orientation.signs box27686_1_gram626_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram626_left := by decide +kernel

private def box27686_1_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram626_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram626_right : Option (Grid 12) := box27686_1_gram626_rightRows.map Grid.ofRows
private theorem box27686_1_gram626_right_eq : splitChild? row27686Orientation.signs box27686_1_gram626_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram626_right := by decide +kernel

private def box27686_1_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram626_left.bind (run row27686Orientation.signs 9 0x913090a4a0848493a9839143a471a3714371))).map Grid.toRows)
private def box27686_1_gram627_run0 : Option (Grid 12) := box27686_1_gram627_run0Rows.map Grid.ofRows
private theorem box27686_1_gram627_run0_eq : (box27686_1_gram626_left.bind (run row27686Orientation.signs 9 0x913090a4a0848493a9839143a471a3714371)) = box27686_1_gram627_run0 := by decide +kernel

private theorem box27686_1_gram627_run : box27686_1_gram626_left.bind (run row27686Orientation.signs 9 0x913090a4a0848493a9839143a471a3714371) = box27686_1_gram627_run0 :=
  box27686_1_gram627_run0_eq

def box27686_1_gram627 : Tree 12 := .close 9 0x913090a4a0848493a9839143a471a3714371
private theorem box27686_1_gram627_checked : box27686_1_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram627_run (by decide +kernel)

private def box27686_1_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram626_right.bind (run row27686Orientation.signs 22 0x817487a181a787a381939173874184a0984084a780a4917484939783a073807387a1a471a371437187417031))).map Grid.toRows)
private def box27686_1_gram628_run0 : Option (Grid 12) := box27686_1_gram628_run0Rows.map Grid.ofRows
private theorem box27686_1_gram628_run0_eq : (box27686_1_gram626_right.bind (run row27686Orientation.signs 22 0x817487a181a787a381939173874184a0984084a780a4917484939783a073807387a1a471a371437187417031)) = box27686_1_gram628_run0 := by decide +kernel

private theorem box27686_1_gram628_run : box27686_1_gram626_right.bind (run row27686Orientation.signs 22 0x817487a181a787a381939173874184a0984084a780a4917484939783a073807387a1a471a371437187417031) = box27686_1_gram628_run0 :=
  box27686_1_gram628_run0_eq

def box27686_1_gram628 : Tree 12 := .close 22 0x817487a181a787a381939173874184a0984084a780a4917484939783a073807387a1a471a371437187417031
private theorem box27686_1_gram628_checked : box27686_1_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram628_run (by decide +kernel)

def box27686_1_gram626 : Tree 12 := .split 19 0x849398a084a09840a9838073a9409840843087a3a0738073a341403187a38493a37143717031 1 7 (-73523893501957) box27686_1_gram627 box27686_1_gram628
private theorem box27686_1_gram626_checked : box27686_1_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram625_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram626_run box27686_1_gram626_left_eq box27686_1_gram626_right_eq box27686_1_gram627_checked box27686_1_gram628_checked

private theorem box27686_1_gram629_run : box27686_1_gram625_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram625_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram625_right

private def box27686_1_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram625_right 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram629_left : Option (Grid 12) := box27686_1_gram629_leftRows.map Grid.ofRows
private theorem box27686_1_gram629_left_eq : splitChild? row27686Orientation.signs box27686_1_gram625_right 0 0 1 7 (-73523893501957) false = box27686_1_gram629_left := by decide +kernel

private def box27686_1_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram625_right 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram629_right : Option (Grid 12) := box27686_1_gram629_rightRows.map Grid.ofRows
private theorem box27686_1_gram629_right_eq : splitChild? row27686Orientation.signs box27686_1_gram625_right 0 0 1 7 (-73523893501957) true = box27686_1_gram629_right := by decide +kernel

private def box27686_1_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram629_left.bind (run row27686Orientation.signs 18 0xa0848493807387a198a084a0a940984084a787a380a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_1_gram630_run0 : Option (Grid 12) := box27686_1_gram630_run0Rows.map Grid.ofRows
private theorem box27686_1_gram630_run0_eq : (box27686_1_gram629_left.bind (run row27686Orientation.signs 18 0xa0848493807387a198a084a0a940984084a787a380a38493a983a073a471a37143717031)) = box27686_1_gram630_run0 := by decide +kernel

private theorem box27686_1_gram630_run : box27686_1_gram629_left.bind (run row27686Orientation.signs 18 0xa0848493807387a198a084a0a940984084a787a380a38493a983a073a471a37143717031) = box27686_1_gram630_run0 :=
  box27686_1_gram630_run0_eq

def box27686_1_gram630 : Tree 12 := .close 18 0xa0848493807387a198a084a0a940984084a787a380a38493a983a073a471a37143717031
private theorem box27686_1_gram630_checked : box27686_1_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram630_run (by decide +kernel)

private def box27686_1_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram629_right.bind (run row27686Orientation.signs 25 0xa983a341a480a380a94080a4a0848493807387a18471403198a084a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_1_gram631_run0 : Option (Grid 12) := box27686_1_gram631_run0Rows.map Grid.ofRows
private theorem box27686_1_gram631_run0_eq : (box27686_1_gram629_right.bind (run row27686Orientation.signs 25 0xa983a341a480a380a94080a4a0848493807387a18471403198a084a0a940984084a787a380a38493a073a471a37143717031)) = box27686_1_gram631_run0 := by decide +kernel

private theorem box27686_1_gram631_run : box27686_1_gram629_right.bind (run row27686Orientation.signs 25 0xa983a341a480a380a94080a4a0848493807387a18471403198a084a0a940984084a787a380a38493a073a471a37143717031) = box27686_1_gram631_run0 :=
  box27686_1_gram631_run0_eq

def box27686_1_gram631 : Tree 12 := .close 25 0xa983a341a480a380a94080a4a0848493807387a18471403198a084a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_1_gram631_checked : box27686_1_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram629_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram631_run (by decide +kernel)

def box27686_1_gram629 : Tree 12 := .split 0 0x0 1 7 (-73523893501957) box27686_1_gram630 box27686_1_gram631
private theorem box27686_1_gram629_checked : box27686_1_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram629_run box27686_1_gram629_left_eq box27686_1_gram629_right_eq box27686_1_gram630_checked box27686_1_gram631_checked

def box27686_1_gram625 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (70578587032875) box27686_1_gram626 box27686_1_gram629
private theorem box27686_1_gram625_checked : box27686_1_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram624_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram625_run box27686_1_gram625_left_eq box27686_1_gram625_right_eq box27686_1_gram626_checked box27686_1_gram629_checked

private def box27686_1_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram624_right.bind (run row27686Orientation.signs 2 0x61a575a1))).map Grid.toRows)
private def box27686_1_gram632_run0 : Option (Grid 12) := box27686_1_gram632_run0Rows.map Grid.ofRows
private theorem box27686_1_gram632_run0_eq : (box27686_1_gram624_right.bind (run row27686Orientation.signs 2 0x61a575a1)) = box27686_1_gram632_run0 := by decide +kernel

private theorem box27686_1_gram632_run : box27686_1_gram624_right.bind (run row27686Orientation.signs 2 0x61a575a1) = box27686_1_gram632_run0 :=
  box27686_1_gram632_run0_eq

private def box27686_1_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram632_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram632_left : Option (Grid 12) := box27686_1_gram632_leftRows.map Grid.ofRows
private theorem box27686_1_gram632_left_eq : splitChild? row27686Orientation.signs box27686_1_gram632_run0 0 0 3 7 (70578587032875) false = box27686_1_gram632_left := by decide +kernel

private def box27686_1_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram632_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram632_right : Option (Grid 12) := box27686_1_gram632_rightRows.map Grid.ofRows
private theorem box27686_1_gram632_right_eq : splitChild? row27686Orientation.signs box27686_1_gram632_run0 0 0 3 7 (70578587032875) true = box27686_1_gram632_right := by decide +kernel

private theorem box27686_1_gram633_run : box27686_1_gram632_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram632_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram632_left

private def box27686_1_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram632_left 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram633_left : Option (Grid 12) := box27686_1_gram633_leftRows.map Grid.ofRows
private theorem box27686_1_gram633_left_eq : splitChild? row27686Orientation.signs box27686_1_gram632_left 0 0 1 7 (-73523893501957) false = box27686_1_gram633_left := by decide +kernel

private def box27686_1_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram632_left 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram633_right : Option (Grid 12) := box27686_1_gram633_rightRows.map Grid.ofRows
private theorem box27686_1_gram633_right_eq : splitChild? row27686Orientation.signs box27686_1_gram632_left 0 0 1 7 (-73523893501957) true = box27686_1_gram633_right := by decide +kernel

private def box27686_1_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram633_left.bind (run row27686Orientation.signs 32 0x9761762196b861a576a2a621862161a58193a62182a761a5879398738273a6219840974084a787a380a38493a2732173a073a341403132709143a471437197317031))).map Grid.toRows)
private def box27686_1_gram634_run0 : Option (Grid 12) := box27686_1_gram634_run0Rows.map Grid.ofRows
private theorem box27686_1_gram634_run0_eq : (box27686_1_gram633_left.bind (run row27686Orientation.signs 32 0x9761762196b861a576a2a621862161a58193a62182a761a5879398738273a6219840974084a787a380a38493a2732173a073a341403132709143a471437197317031)) = box27686_1_gram634_run0 := by decide +kernel

private def box27686_1_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram634_run0.bind (run row27686Orientation.signs 1 0x9761))).map Grid.toRows)
private def box27686_1_gram634_run32 : Option (Grid 12) := box27686_1_gram634_run32Rows.map Grid.ofRows
private theorem box27686_1_gram634_run32_eq : (box27686_1_gram634_run0.bind (run row27686Orientation.signs 1 0x9761)) = box27686_1_gram634_run32 := by decide +kernel

private theorem box27686_1_gram634_run : box27686_1_gram633_left.bind (run row27686Orientation.signs 33 0x9761762196b861a576a2a621862161a58193a62182a761a5879398738273a6219840974084a787a380a38493a2732173a073a341403132709143a471437197317031) = box27686_1_gram634_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x9761762196b861a576a2a621862161a58193a62182a761a5879398738273a6219840974084a787a380a38493a2732173a073a341403132709143a471437197317031 box27686_1_gram634_run0_eq (box27686_1_gram634_run32_eq)

def box27686_1_gram634 : Tree 12 := .close 33 0x9761762196b861a576a2a621862161a58193a62182a761a5879398738273a6219840974084a787a380a38493a2732173a073a341403132709143a471437197317031
private theorem box27686_1_gram634_checked : box27686_1_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram633_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram634_run (by decide +kernel)

private def box27686_1_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram633_right.bind (run row27686Orientation.signs 32 0x984084a787938493637298a0a940984097409140807376a2a0519741503184a787a3a27321735371a3414031327050739143a07275a1a471a371637143717031))).map Grid.toRows)
private def box27686_1_gram635_run0 : Option (Grid 12) := box27686_1_gram635_run0Rows.map Grid.ofRows
private theorem box27686_1_gram635_run0_eq : (box27686_1_gram633_right.bind (run row27686Orientation.signs 32 0x984084a787938493637298a0a940984097409140807376a2a0519741503184a787a3a27321735371a3414031327050739143a07275a1a471a371637143717031)) = box27686_1_gram635_run0 := by decide +kernel

private theorem box27686_1_gram635_run : box27686_1_gram633_right.bind (run row27686Orientation.signs 32 0x984084a787938493637298a0a940984097409140807376a2a0519741503184a787a3a27321735371a3414031327050739143a07275a1a471a371637143717031) = box27686_1_gram635_run0 :=
  box27686_1_gram635_run0_eq

private def box27686_1_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram635_run0 0 0 1 10 (144778489252951) false).map Grid.toRows)
private def box27686_1_gram635_left : Option (Grid 12) := box27686_1_gram635_leftRows.map Grid.ofRows
private theorem box27686_1_gram635_left_eq : splitChild? row27686Orientation.signs box27686_1_gram635_run0 0 0 1 10 (144778489252951) false = box27686_1_gram635_left := by decide +kernel

private def box27686_1_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram635_run0 0 0 1 10 (144778489252951) true).map Grid.toRows)
private def box27686_1_gram635_right : Option (Grid 12) := box27686_1_gram635_rightRows.map Grid.ofRows
private theorem box27686_1_gram635_right_eq : splitChild? row27686Orientation.signs box27686_1_gram635_run0 0 0 1 10 (144778489252951) true = box27686_1_gram635_right := by decide +kernel

private def box27686_1_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram635_left.bind (run row27686Orientation.signs 32 0x6082867280726072873287a1768160818261762186b982a761a598a387a396a382a38193a983a2738073a65376929672635253718741a34192a082a0a490a940984084a7a67597a387a392a380a3a983527375a1a471a371a051))).map Grid.toRows)
private def box27686_1_gram636_run0 : Option (Grid 12) := box27686_1_gram636_run0Rows.map Grid.ofRows
private theorem box27686_1_gram636_run0_eq : (box27686_1_gram635_left.bind (run row27686Orientation.signs 32 0x6082867280726072873287a1768160818261762186b982a761a598a387a396a382a38193a983a2738073a65376929672635253718741a34192a082a0a490a940984084a7a67597a387a392a380a3a983527375a1a471a371a051)) = box27686_1_gram636_run0 := by decide +kernel

private def box27686_1_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram636_run0.bind (run row27686Orientation.signs 13 0x6082867280726072873287a1768160818261762186b982a761a5))).map Grid.toRows)
private def box27686_1_gram636_run32 : Option (Grid 12) := box27686_1_gram636_run32Rows.map Grid.ofRows
private theorem box27686_1_gram636_run32_eq : (box27686_1_gram636_run0.bind (run row27686Orientation.signs 13 0x6082867280726072873287a1768160818261762186b982a761a5)) = box27686_1_gram636_run32 := by decide +kernel

private theorem box27686_1_gram636_run : box27686_1_gram635_left.bind (run row27686Orientation.signs 45 0x6082867280726072873287a1768160818261762186b982a761a598a387a396a382a38193a983a2738073a65376929672635253718741a34192a082a0a490a940984084a7a67597a387a392a380a3a983527375a1a471a371a051) = box27686_1_gram636_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6082867280726072873287a1768160818261762186b982a761a598a387a396a382a38193a983a2738073a65376929672635253718741a34192a082a0a490a940984084a7a67597a387a392a380a3a983527375a1a471a371a051 box27686_1_gram636_run0_eq (box27686_1_gram636_run32_eq)

def box27686_1_gram636 : Tree 12 := .close 45 0x6082867280726072873287a1768160818261762186b982a761a598a387a396a382a38193a983a2738073a65376929672635253718741a34192a082a0a490a940984084a7a67597a387a392a380a3a983527375a1a471a371a051
private theorem box27686_1_gram636_checked : box27686_1_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram635_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram636_run (by decide +kernel)

private def box27686_1_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram635_right.bind (run row27686Orientation.signs 32 0x98b696759783967195718621762198409740914084a782a761a597a387a382a390a382739143769296728741a3414031a62192a084a743a721a761a5a67597a387a392a380a3a983a273a07375a1a471a341))).map Grid.toRows)
private def box27686_1_gram637_run0 : Option (Grid 12) := box27686_1_gram637_run0Rows.map Grid.ofRows
private theorem box27686_1_gram637_run0_eq : (box27686_1_gram635_right.bind (run row27686Orientation.signs 32 0x98b696759783967195718621762198409740914084a782a761a597a387a382a390a382739143769296728741a3414031a62192a084a743a721a761a5a67597a387a392a380a3a983a273a07375a1a471a341)) = box27686_1_gram637_run0 := by decide +kernel

private def box27686_1_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram637_run0.bind (run row27686Orientation.signs 9 0x98b696759783967195718621762198409740))).map Grid.toRows)
private def box27686_1_gram637_run32 : Option (Grid 12) := box27686_1_gram637_run32Rows.map Grid.ofRows
private theorem box27686_1_gram637_run32_eq : (box27686_1_gram637_run0.bind (run row27686Orientation.signs 9 0x98b696759783967195718621762198409740)) = box27686_1_gram637_run32 := by decide +kernel

private theorem box27686_1_gram637_run : box27686_1_gram635_right.bind (run row27686Orientation.signs 41 0x98b696759783967195718621762198409740914084a782a761a597a387a382a390a382739143769296728741a3414031a62192a084a743a721a761a5a67597a387a392a380a3a983a273a07375a1a471a341) = box27686_1_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696759783967195718621762198409740914084a782a761a597a387a382a390a382739143769296728741a3414031a62192a084a743a721a761a5a67597a387a392a380a3a983a273a07375a1a471a341 box27686_1_gram637_run0_eq (box27686_1_gram637_run32_eq)

def box27686_1_gram637 : Tree 12 := .close 41 0x98b696759783967195718621762198409740914084a782a761a597a387a382a390a382739143769296728741a3414031a62192a084a743a721a761a5a67597a387a392a380a3a983a273a07375a1a471a341
private theorem box27686_1_gram637_checked : box27686_1_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram635_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram637_run (by decide +kernel)

def box27686_1_gram635 : Tree 12 := .split 32 0x984084a787938493637298a0a940984097409140807376a2a0519741503184a787a3a27321735371a3414031327050739143a07275a1a471a371637143717031 1 10 (144778489252951) box27686_1_gram636 box27686_1_gram637
private theorem box27686_1_gram635_checked : box27686_1_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram633_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram635_run box27686_1_gram635_left_eq box27686_1_gram635_right_eq box27686_1_gram636_checked box27686_1_gram637_checked

def box27686_1_gram633 : Tree 12 := .split 0 0x0 1 7 (-73523893501957) box27686_1_gram634 box27686_1_gram635
private theorem box27686_1_gram633_checked : box27686_1_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram632_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram633_run box27686_1_gram633_left_eq box27686_1_gram633_right_eq box27686_1_gram634_checked box27686_1_gram635_checked

private def box27686_1_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram632_right.bind (run row27686Orientation.signs 2 0xa0515073))).map Grid.toRows)
private def box27686_1_gram638_run0 : Option (Grid 12) := box27686_1_gram638_run0Rows.map Grid.ofRows
private theorem box27686_1_gram638_run0_eq : (box27686_1_gram632_right.bind (run row27686Orientation.signs 2 0xa0515073)) = box27686_1_gram638_run0 := by decide +kernel

private theorem box27686_1_gram638_run : box27686_1_gram632_right.bind (run row27686Orientation.signs 2 0xa0515073) = box27686_1_gram638_run0 :=
  box27686_1_gram638_run0_eq

private def box27686_1_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram638_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram638_left : Option (Grid 12) := box27686_1_gram638_leftRows.map Grid.ofRows
private theorem box27686_1_gram638_left_eq : splitChild? row27686Orientation.signs box27686_1_gram638_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram638_left := by decide +kernel

private def box27686_1_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram638_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram638_right : Option (Grid 12) := box27686_1_gram638_rightRows.map Grid.ofRows
private theorem box27686_1_gram638_right_eq : splitChild? row27686Orientation.signs box27686_1_gram638_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram638_right := by decide +kernel

private def box27686_1_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram638_left.bind (run row27686Orientation.signs 32 0x409898b696a58073a621862187a084a082a0984096b882a761a580a480738741a621862187a084a082a0984082a761a5819380738741a62187a084a0a940984095408193a983a2732173a073807350313270984080a487a3849353717051a34154315031403198a084a0a940984084a7a37587a38493a07380739543914375a1a4715471a37153714371327175317031))).map Grid.toRows)
private def box27686_1_gram639_run0 : Option (Grid 12) := box27686_1_gram639_run0Rows.map Grid.ofRows
private theorem box27686_1_gram639_run0_eq : (box27686_1_gram638_left.bind (run row27686Orientation.signs 32 0x409898b696a58073a621862187a084a082a0984096b882a761a580a480738741a621862187a084a082a0984082a761a5819380738741a62187a084a0a940984095408193a983a2732173a073807350313270984080a487a3849353717051a34154315031403198a084a0a940984084a7a37587a38493a07380739543914375a1a4715471a37153714371327175317031)) = box27686_1_gram639_run0 := by decide +kernel

private def box27686_1_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram639_run0.bind (run row27686Orientation.signs 32 0x409898b696a58073a621862187a084a082a0984096b882a761a580a480738741a621862187a084a082a0984082a761a5819380738741a62187a084a0a940984095408193a983a2732173a07380735031))).map Grid.toRows)
private def box27686_1_gram639_run32 : Option (Grid 12) := box27686_1_gram639_run32Rows.map Grid.ofRows
private theorem box27686_1_gram639_run32_eq : (box27686_1_gram639_run0.bind (run row27686Orientation.signs 32 0x409898b696a58073a621862187a084a082a0984096b882a761a580a480738741a621862187a084a082a0984082a761a5819380738741a62187a084a0a940984095408193a983a2732173a07380735031)) = box27686_1_gram639_run32 := by decide +kernel

private def box27686_1_gram639_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram639_run32.bind (run row27686Orientation.signs 8 0x409898b696a58073a621862187a084a0))).map Grid.toRows)
private def box27686_1_gram639_run64 : Option (Grid 12) := box27686_1_gram639_run64Rows.map Grid.ofRows
private theorem box27686_1_gram639_run64_eq : (box27686_1_gram639_run32.bind (run row27686Orientation.signs 8 0x409898b696a58073a621862187a084a0)) = box27686_1_gram639_run64 := by decide +kernel

private theorem box27686_1_gram639_run : box27686_1_gram638_left.bind (run row27686Orientation.signs 72 0x409898b696a58073a621862187a084a082a0984096b882a761a580a480738741a621862187a084a082a0984082a761a5819380738741a62187a084a0a940984095408193a983a2732173a073807350313270984080a487a3849353717051a34154315031403198a084a0a940984084a7a37587a38493a07380739543914375a1a4715471a37153714371327175317031) = box27686_1_gram639_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x409898b696a58073a621862187a084a082a0984096b882a761a580a480738741a621862187a084a082a0984082a761a5819380738741a62187a084a0a940984095408193a983a2732173a073807350313270984080a487a3849353717051a34154315031403198a084a0a940984084a7a37587a38493a07380739543914375a1a4715471a37153714371327175317031 box27686_1_gram639_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x409898b696a58073a621862187a084a082a0984096b882a761a580a480738741a621862187a084a082a0984082a761a5819380738741a62187a084a0a940984095408193a983a2732173a07380735031 box27686_1_gram639_run32_eq (box27686_1_gram639_run64_eq))

def box27686_1_gram639 : Tree 12 := .close 72 0x409898b696a58073a621862187a084a082a0984096b882a761a580a480738741a621862187a084a082a0984082a761a5819380738741a62187a084a0a940984095408193a983a2732173a073807350313270984080a487a3849353717051a34154315031403198a084a0a940984084a7a37587a38493a07380739543914375a1a4715471a37153714371327175317031
private theorem box27686_1_gram639_checked : box27686_1_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram638_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram639_run (by decide +kernel)

private def box27686_1_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram638_right.bind (run row27686Orientation.signs 13 0x8493503140313270984084a78493807387a1a471537143717031))).map Grid.toRows)
private def box27686_1_gram640_run0 : Option (Grid 12) := box27686_1_gram640_run0Rows.map Grid.ofRows
private theorem box27686_1_gram640_run0_eq : (box27686_1_gram638_right.bind (run row27686Orientation.signs 13 0x8493503140313270984084a78493807387a1a471537143717031)) = box27686_1_gram640_run0 := by decide +kernel

private theorem box27686_1_gram640_run : box27686_1_gram638_right.bind (run row27686Orientation.signs 13 0x8493503140313270984084a78493807387a1a471537143717031) = box27686_1_gram640_run0 :=
  box27686_1_gram640_run0_eq

private def box27686_1_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram640_run0 0 0 1 10 (144778489252951) false).map Grid.toRows)
private def box27686_1_gram640_left : Option (Grid 12) := box27686_1_gram640_leftRows.map Grid.ofRows
private theorem box27686_1_gram640_left_eq : splitChild? row27686Orientation.signs box27686_1_gram640_run0 0 0 1 10 (144778489252951) false = box27686_1_gram640_left := by decide +kernel

private def box27686_1_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram640_run0 0 0 1 10 (144778489252951) true).map Grid.toRows)
private def box27686_1_gram640_right : Option (Grid 12) := box27686_1_gram640_rightRows.map Grid.ofRows
private theorem box27686_1_gram640_right_eq : splitChild? row27686Orientation.signs box27686_1_gram640_run0 0 0 1 10 (144778489252951) true = box27686_1_gram640_right := by decide +kernel

private def box27686_1_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram640_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273b79292a09740b398b79498a3a9839783a273a341a940984084a787a380a3a471a371a051))).map Grid.toRows)
private def box27686_1_gram641_run0 : Option (Grid 12) := box27686_1_gram641_run0Rows.map Grid.ofRows
private theorem box27686_1_gram641_run0_eq : (box27686_1_gram640_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273b79292a09740b398b79498a3a9839783a273a341a940984084a787a380a3a471a371a051)) = box27686_1_gram641_run0 := by decide +kernel

private theorem box27686_1_gram641_run : box27686_1_gram640_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273b79292a09740b398b79498a3a9839783a273a341a940984084a787a380a3a471a371a051) = box27686_1_gram641_run0 :=
  box27686_1_gram641_run0_eq

def box27686_1_gram641 : Tree 12 := .close 22 0x52b6b2a3b5735273b79292a09740b398b79498a3a9839783a273a341a940984084a787a380a3a471a371a051
private theorem box27686_1_gram641_checked : box27686_1_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram641_run (by decide +kernel)

private def box27686_1_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram640_right.bind (run row27686Orientation.signs 32 0x98b6967596719571862176219840974021a761a582a3849381939783a273827380739143904376a2a62184a09840213084a743a732a721a761a5a67587a380a3a27375a1a471a051a341))).map Grid.toRows)
private def box27686_1_gram642_run0 : Option (Grid 12) := box27686_1_gram642_run0Rows.map Grid.ofRows
private theorem box27686_1_gram642_run0_eq : (box27686_1_gram640_right.bind (run row27686Orientation.signs 32 0x98b6967596719571862176219840974021a761a582a3849381939783a273827380739143904376a2a62184a09840213084a743a732a721a761a5a67587a380a3a27375a1a471a051a341)) = box27686_1_gram642_run0 := by decide +kernel

private def box27686_1_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram642_run0.bind (run row27686Orientation.signs 5 0x98b69675967195718621))).map Grid.toRows)
private def box27686_1_gram642_run32 : Option (Grid 12) := box27686_1_gram642_run32Rows.map Grid.ofRows
private theorem box27686_1_gram642_run32_eq : (box27686_1_gram642_run0.bind (run row27686Orientation.signs 5 0x98b69675967195718621)) = box27686_1_gram642_run32 := by decide +kernel

private theorem box27686_1_gram642_run : box27686_1_gram640_right.bind (run row27686Orientation.signs 37 0x98b6967596719571862176219840974021a761a582a3849381939783a273827380739143904376a2a62184a09840213084a743a732a721a761a5a67587a380a3a27375a1a471a051a341) = box27686_1_gram642_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6967596719571862176219840974021a761a582a3849381939783a273827380739143904376a2a62184a09840213084a743a732a721a761a5a67587a380a3a27375a1a471a051a341 box27686_1_gram642_run0_eq (box27686_1_gram642_run32_eq)

def box27686_1_gram642 : Tree 12 := .close 37 0x98b6967596719571862176219840974021a761a582a3849381939783a273827380739143904376a2a62184a09840213084a743a732a721a761a5a67587a380a3a27375a1a471a051a341
private theorem box27686_1_gram642_checked : box27686_1_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram642_run (by decide +kernel)

def box27686_1_gram640 : Tree 12 := .split 13 0x8493503140313270984084a78493807387a1a471537143717031 1 10 (144778489252951) box27686_1_gram641 box27686_1_gram642
private theorem box27686_1_gram640_checked : box27686_1_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram638_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram640_run box27686_1_gram640_left_eq box27686_1_gram640_right_eq box27686_1_gram641_checked box27686_1_gram642_checked

def box27686_1_gram638 : Tree 12 := .split 2 0xa0515073 1 7 (-73523893501957) box27686_1_gram639 box27686_1_gram640
private theorem box27686_1_gram638_checked : box27686_1_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram638_run box27686_1_gram638_left_eq box27686_1_gram638_right_eq box27686_1_gram639_checked box27686_1_gram640_checked

def box27686_1_gram632 : Tree 12 := .split 2 0x61a575a1 3 7 (70578587032875) box27686_1_gram633 box27686_1_gram638
private theorem box27686_1_gram632_checked : box27686_1_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram624_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram632_run box27686_1_gram632_left_eq box27686_1_gram632_right_eq box27686_1_gram633_checked box27686_1_gram638_checked

def box27686_1_gram624 : Tree 12 := .split 7 0x92304351a9419541a47154717031 1 10 (132902723294452) box27686_1_gram625 box27686_1_gram632
private theorem box27686_1_gram624_checked : box27686_1_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram616_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram624_run box27686_1_gram624_left_eq box27686_1_gram624_right_eq box27686_1_gram625_checked box27686_1_gram632_checked

def box27686_1_gram616 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram617 box27686_1_gram624
theorem box27686_1_gram616_checked : box27686_1_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram615_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram616_run box27686_1_gram616_left_eq box27686_1_gram616_right_eq box27686_1_gram617_checked box27686_1_gram624_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
