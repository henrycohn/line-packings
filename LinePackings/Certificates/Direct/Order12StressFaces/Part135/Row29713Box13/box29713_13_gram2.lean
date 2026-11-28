module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.Bounds

/-! # Gram checks for row 29713 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram1_left.bind (run row29713Orientation.signs 1 0x50a7))).map Grid.toRows)
private def box29713_13_gram2_run0 : Option (Grid 12) := box29713_13_gram2_run0Rows.map Grid.ofRows
private theorem box29713_13_gram2_run0_eq : (box29713_13_gram1_left.bind (run row29713Orientation.signs 1 0x50a7)) = box29713_13_gram2_run0 := by decide +kernel

private theorem box29713_13_gram2_run : box29713_13_gram1_left.bind (run row29713Orientation.signs 1 0x50a7) = box29713_13_gram2_run0 :=
  box29713_13_gram2_run0_eq

private def box29713_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram2_run0 0 0 1 10 (73746222335493) false).map Grid.toRows)
private def box29713_13_gram2_left : Option (Grid 12) := box29713_13_gram2_leftRows.map Grid.ofRows
private theorem box29713_13_gram2_left_eq : splitChild? row29713Orientation.signs box29713_13_gram2_run0 0 0 1 10 (73746222335493) false = box29713_13_gram2_left := by decide +kernel

private def box29713_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram2_run0 0 0 1 10 (73746222335493) true).map Grid.toRows)
private def box29713_13_gram2_right : Option (Grid 12) := box29713_13_gram2_rightRows.map Grid.ofRows
private theorem box29713_13_gram2_right_eq : splitChild? row29713Orientation.signs box29713_13_gram2_run0 0 0 1 10 (73746222335493) true = box29713_13_gram2_right := by decide +kernel

private def box29713_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram2_left.bind (run row29713Orientation.signs 32 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708287a180a140a1a89171a0a47081a4a8746193708287a180a140a1a891a47096ba95bab0a9b6a581a4a874a093708287a1b0a180a140a1a891a541a93171a0a470a193708287a180a140a1a89171a0b0a9a093a451a931903191a3a193a9b190a1))).map Grid.toRows)
private def box29713_13_gram3_run0 : Option (Grid 12) := box29713_13_gram3_run0Rows.map Grid.ofRows
private theorem box29713_13_gram3_run0_eq : (box29713_13_gram2_left.bind (run row29713Orientation.signs 32 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708287a180a140a1a89171a0a47081a4a8746193708287a180a140a1a891a47096ba95bab0a9b6a581a4a874a093708287a1b0a180a140a1a891a541a93171a0a470a193708287a180a140a1a89171a0b0a9a093a451a931903191a3a193a9b190a1)) = box29713_13_gram3_run0 := by decide +kernel

private def box29713_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram3_run0.bind (run row29713Orientation.signs 32 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708287a180a140a1a89171a0a47081a4a8746193708287a180a140a1a891a47096ba))).map Grid.toRows)
private def box29713_13_gram3_run32 : Option (Grid 12) := box29713_13_gram3_run32Rows.map Grid.ofRows
private theorem box29713_13_gram3_run32_eq : (box29713_13_gram3_run0.bind (run row29713Orientation.signs 32 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708287a180a140a1a89171a0a47081a4a8746193708287a180a140a1a891a47096ba)) = box29713_13_gram3_run32 := by decide +kernel

private def box29713_13_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram3_run32.bind (run row29713Orientation.signs 32 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4))).map Grid.toRows)
private def box29713_13_gram3_run64 : Option (Grid 12) := box29713_13_gram3_run64Rows.map Grid.ofRows
private theorem box29713_13_gram3_run64_eq : (box29713_13_gram3_run32.bind (run row29713Orientation.signs 32 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4)) = box29713_13_gram3_run64 := by decide +kernel

private def box29713_13_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram3_run64.bind (run row29713Orientation.signs 5 0x61a885a6619581a4a874))).map Grid.toRows)
private def box29713_13_gram3_run96 : Option (Grid 12) := box29713_13_gram3_run96Rows.map Grid.ofRows
private theorem box29713_13_gram3_run96_eq : (box29713_13_gram3_run64.bind (run row29713Orientation.signs 5 0x61a885a6619581a4a874)) = box29713_13_gram3_run96 := by decide +kernel

private theorem box29713_13_gram3_run : box29713_13_gram2_left.bind (run row29713Orientation.signs 101 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708287a180a140a1a89171a0a47081a4a8746193708287a180a140a1a891a47096ba95bab0a9b6a581a4a874a093708287a1b0a180a140a1a891a541a93171a0a470a193708287a180a140a1a89171a0b0a9a093a451a931903191a3a193a9b190a1) = box29713_13_gram3_run96 :=
  run_from_eq row29713Orientation.signs 32 69 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708287a180a140a1a89171a0a47081a4a8746193708287a180a140a1a891a47096ba95bab0a9b6a581a4a874a093708287a1b0a180a140a1a891a541a93171a0a470a193708287a180a140a1a89171a0b0a9a093a451a931903191a3a193a9b190a1 box29713_13_gram3_run0_eq (run_from_eq row29713Orientation.signs 32 37 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708287a180a140a1a89171a0a47081a4a8746193708287a180a140a1a891a47096ba box29713_13_gram3_run32_eq (run_from_eq row29713Orientation.signs 32 5 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4 box29713_13_gram3_run64_eq (box29713_13_gram3_run96_eq)))

private def box29713_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram3_run96 0 0 5 10 (-114884006493751) false).map Grid.toRows)
private def box29713_13_gram3_left : Option (Grid 12) := box29713_13_gram3_leftRows.map Grid.ofRows
private theorem box29713_13_gram3_left_eq : splitChild? row29713Orientation.signs box29713_13_gram3_run96 0 0 5 10 (-114884006493751) false = box29713_13_gram3_left := by decide +kernel

private def box29713_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram3_run96 0 0 5 10 (-114884006493751) true).map Grid.toRows)
private def box29713_13_gram3_right : Option (Grid 12) := box29713_13_gram3_rightRows.map Grid.ofRows
private theorem box29713_13_gram3_right_eq : splitChild? row29713Orientation.signs box29713_13_gram3_run96 0 0 5 10 (-114884006493751) true = box29713_13_gram3_right := by decide +kernel

private def box29713_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram3_left.bind (run row29713Orientation.signs 16 0x9651963195ba61b961b8b186b6a5619581a4a853b891a891b68196815341a470))).map Grid.toRows)
private def box29713_13_gram4_run0 : Option (Grid 12) := box29713_13_gram4_run0Rows.map Grid.ofRows
private theorem box29713_13_gram4_run0_eq : (box29713_13_gram3_left.bind (run row29713Orientation.signs 16 0x9651963195ba61b961b8b186b6a5619581a4a853b891a891b68196815341a470)) = box29713_13_gram4_run0 := by decide +kernel

private theorem box29713_13_gram4_run : box29713_13_gram3_left.bind (run row29713Orientation.signs 16 0x9651963195ba61b961b8b186b6a5619581a4a853b891a891b68196815341a470) = box29713_13_gram4_run0 :=
  box29713_13_gram4_run0_eq

def box29713_13_gram4 : Tree 12 := .close 16 0x9651963195ba61b961b8b186b6a5619581a4a853b891a891b68196815341a470
private theorem box29713_13_gram4_checked : box29713_13_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram4_run (by decide +kernel)

private def box29713_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram3_right.bind (run row29713Orientation.signs 31 0xa1b9b18686b56195b86581a485949684a86491a38672a9b1a8b195a1b891a9519451a470764095ba60ba948676b564b5b6a5b1a5b0a595a150a1b7a0b4a0))).map Grid.toRows)
private def box29713_13_gram5_run0 : Option (Grid 12) := box29713_13_gram5_run0Rows.map Grid.ofRows
private theorem box29713_13_gram5_run0_eq : (box29713_13_gram3_right.bind (run row29713Orientation.signs 31 0xa1b9b18686b56195b86581a485949684a86491a38672a9b1a8b195a1b891a9519451a470764095ba60ba948676b564b5b6a5b1a5b0a595a150a1b7a0b4a0)) = box29713_13_gram5_run0 := by decide +kernel

private theorem box29713_13_gram5_run : box29713_13_gram3_right.bind (run row29713Orientation.signs 31 0xa1b9b18686b56195b86581a485949684a86491a38672a9b1a8b195a1b891a9519451a470764095ba60ba948676b564b5b6a5b1a5b0a595a150a1b7a0b4a0) = box29713_13_gram5_run0 :=
  box29713_13_gram5_run0_eq

def box29713_13_gram5 : Tree 12 := .close 31 0xa1b9b18686b56195b86581a485949684a86491a38672a9b1a8b195a1b891a9519451a470764095ba60ba948676b564b5b6a5b1a5b0a595a150a1b7a0b4a0
private theorem box29713_13_gram5_checked : box29713_13_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram5_run (by decide +kernel)

def box29713_13_gram3 : Tree 12 := .split 101 0x61a885a6619581a4a87440a1b891a8919681a470619581a4a874708280a140a1a8919681a470619581a4a874708243a180a140a1a8919681a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708280a140a1a891a47081a4a874708287a180a140a1a89171a0a47081a4a8746193708287a180a140a1a891a47096ba95bab0a9b6a581a4a874a093708287a1b0a180a140a1a891a541a93171a0a470a193708287a180a140a1a89171a0b0a9a093a451a931903191a3a193a9b190a1 5 10 (-114884006493751) box29713_13_gram4 box29713_13_gram5
private theorem box29713_13_gram3_checked : box29713_13_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram3_run box29713_13_gram3_left_eq box29713_13_gram3_right_eq box29713_13_gram4_checked box29713_13_gram5_checked

private theorem box29713_13_gram6_run : box29713_13_gram2_right.bind (run row29713Orientation.signs 0 0x0) = box29713_13_gram2_right :=
  run_from_zero row29713Orientation.signs 0 box29713_13_gram2_right

private def box29713_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram2_right 0 0 1 10 (94777452432205) false).map Grid.toRows)
private def box29713_13_gram6_left : Option (Grid 12) := box29713_13_gram6_leftRows.map Grid.ofRows
private theorem box29713_13_gram6_left_eq : splitChild? row29713Orientation.signs box29713_13_gram2_right 0 0 1 10 (94777452432205) false = box29713_13_gram6_left := by decide +kernel

private def box29713_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram2_right 0 0 1 10 (94777452432205) true).map Grid.toRows)
private def box29713_13_gram6_right : Option (Grid 12) := box29713_13_gram6_rightRows.map Grid.ofRows
private theorem box29713_13_gram6_right_eq : splitChild? row29713Orientation.signs box29713_13_gram2_right 0 0 1 10 (94777452432205) true = box29713_13_gram6_right := by decide +kernel

private def box29713_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram6_left.bind (run row29713Orientation.signs 9 0x87b171a0b6a5a9b1a8b1b0a1a541a931a031))).map Grid.toRows)
private def box29713_13_gram7_run0 : Option (Grid 12) := box29713_13_gram7_run0Rows.map Grid.ofRows
private theorem box29713_13_gram7_run0_eq : (box29713_13_gram6_left.bind (run row29713Orientation.signs 9 0x87b171a0b6a5a9b1a8b1b0a1a541a931a031)) = box29713_13_gram7_run0 := by decide +kernel

private theorem box29713_13_gram7_run : box29713_13_gram6_left.bind (run row29713Orientation.signs 9 0x87b171a0b6a5a9b1a8b1b0a1a541a931a031) = box29713_13_gram7_run0 :=
  box29713_13_gram7_run0_eq

private def box29713_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram7_run0 0 0 5 10 (-109305970765979) false).map Grid.toRows)
private def box29713_13_gram7_left : Option (Grid 12) := box29713_13_gram7_leftRows.map Grid.ofRows
private theorem box29713_13_gram7_left_eq : splitChild? row29713Orientation.signs box29713_13_gram7_run0 0 0 5 10 (-109305970765979) false = box29713_13_gram7_left := by decide +kernel

private def box29713_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram7_run0 0 0 5 10 (-109305970765979) true).map Grid.toRows)
private def box29713_13_gram7_right : Option (Grid 12) := box29713_13_gram7_rightRows.map Grid.ofRows
private theorem box29713_13_gram7_right_eq : splitChild? row29713Orientation.signs box29713_13_gram7_run0 0 0 5 10 (-109305970765979) true = box29713_13_gram7_right := by decide +kernel

private def box29713_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram7_left.bind (run row29713Orientation.signs 32 0x918696b5958481549463854395b28672853287b186b192b1b8919681b281928163ba83b921a7b2a664b5b7a5b3a53275a2658174765287b1b891b8615341b7a076a075a0b4a0b3a071a096ba95ba60ba52a6b6a573a543a571a561a5b0a570a5a275b06581a461a450a4a87443a150a140a1a451))).map Grid.toRows)
private def box29713_13_gram8_run0 : Option (Grid 12) := box29713_13_gram8_run0Rows.map Grid.ofRows
private theorem box29713_13_gram8_run0_eq : (box29713_13_gram7_left.bind (run row29713Orientation.signs 32 0x918696b5958481549463854395b28672853287b186b192b1b8919681b281928163ba83b921a7b2a664b5b7a5b3a53275a2658174765287b1b891b8615341b7a076a075a0b4a0b3a071a096ba95ba60ba52a6b6a573a543a571a561a5b0a570a5a275b06581a461a450a4a87443a150a140a1a451)) = box29713_13_gram8_run0 := by decide +kernel

private def box29713_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram8_run0.bind (run row29713Orientation.signs 26 0x918696b5958481549463854395b28672853287b186b192b1b8919681b281928163ba83b921a7b2a664b5b7a5b3a53275a2658174))).map Grid.toRows)
private def box29713_13_gram8_run32 : Option (Grid 12) := box29713_13_gram8_run32Rows.map Grid.ofRows
private theorem box29713_13_gram8_run32_eq : (box29713_13_gram8_run0.bind (run row29713Orientation.signs 26 0x918696b5958481549463854395b28672853287b186b192b1b8919681b281928163ba83b921a7b2a664b5b7a5b3a53275a2658174)) = box29713_13_gram8_run32 := by decide +kernel

private theorem box29713_13_gram8_run : box29713_13_gram7_left.bind (run row29713Orientation.signs 58 0x918696b5958481549463854395b28672853287b186b192b1b8919681b281928163ba83b921a7b2a664b5b7a5b3a53275a2658174765287b1b891b8615341b7a076a075a0b4a0b3a071a096ba95ba60ba52a6b6a573a543a571a561a5b0a570a5a275b06581a461a450a4a87443a150a140a1a451) = box29713_13_gram8_run32 :=
  run_from_eq row29713Orientation.signs 32 26 0x918696b5958481549463854395b28672853287b186b192b1b8919681b281928163ba83b921a7b2a664b5b7a5b3a53275a2658174765287b1b891b8615341b7a076a075a0b4a0b3a071a096ba95ba60ba52a6b6a573a543a571a561a5b0a570a5a275b06581a461a450a4a87443a150a140a1a451 box29713_13_gram8_run0_eq (box29713_13_gram8_run32_eq)

def box29713_13_gram8 : Tree 12 := .close 58 0x918696b5958481549463854395b28672853287b186b192b1b8919681b281928163ba83b921a7b2a664b5b7a5b3a53275a2658174765287b1b891b8615341b7a076a075a0b4a0b3a071a096ba95ba60ba52a6b6a573a543a571a561a5b0a570a5a275b06581a461a450a4a87443a150a140a1a451
private theorem box29713_13_gram8_checked : box29713_13_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram8_run (by decide +kernel)

private def box29713_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram7_right.bind (run row29713Orientation.signs 2 0x76a5b6a5))).map Grid.toRows)
private def box29713_13_gram9_run0 : Option (Grid 12) := box29713_13_gram9_run0Rows.map Grid.ofRows
private theorem box29713_13_gram9_run0_eq : (box29713_13_gram7_right.bind (run row29713Orientation.signs 2 0x76a5b6a5)) = box29713_13_gram9_run0 := by decide +kernel

private theorem box29713_13_gram9_run : box29713_13_gram7_right.bind (run row29713Orientation.signs 2 0x76a5b6a5) = box29713_13_gram9_run0 :=
  box29713_13_gram9_run0_eq

private def box29713_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram9_run0 0 0 1 10 (84261837383849) false).map Grid.toRows)
private def box29713_13_gram9_left : Option (Grid 12) := box29713_13_gram9_leftRows.map Grid.ofRows
private theorem box29713_13_gram9_left_eq : splitChild? row29713Orientation.signs box29713_13_gram9_run0 0 0 1 10 (84261837383849) false = box29713_13_gram9_left := by decide +kernel

private def box29713_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram9_run0 0 0 1 10 (84261837383849) true).map Grid.toRows)
private def box29713_13_gram9_right : Option (Grid 12) := box29713_13_gram9_rightRows.map Grid.ofRows
private theorem box29713_13_gram9_right_eq : splitChild? row29713Orientation.signs box29713_13_gram9_run0 0 0 1 10 (84261837383849) true = box29713_13_gram9_right := by decide +kernel

private def box29713_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram9_left.bind (run row29713Orientation.signs 32 0x94b6b496b48686b564b5b86585949684867294a1b891b4a0a470764096ba95ba60ba85a6948664b576a581a4a87491a3b09386727062a9b1a8b187b1b3a1b0a190a1b89176a0b4a0b3a0754096ba60bab1a5b0a5a9b1b0a150a140a1a451a931a03171a0))).map Grid.toRows)
private def box29713_13_gram10_run0 : Option (Grid 12) := box29713_13_gram10_run0Rows.map Grid.ofRows
private theorem box29713_13_gram10_run0_eq : (box29713_13_gram9_left.bind (run row29713Orientation.signs 32 0x94b6b496b48686b564b5b86585949684867294a1b891b4a0a470764096ba95ba60ba85a6948664b576a581a4a87491a3b09386727062a9b1a8b187b1b3a1b0a190a1b89176a0b4a0b3a0754096ba60bab1a5b0a5a9b1b0a150a140a1a451a931a03171a0)) = box29713_13_gram10_run0 := by decide +kernel

private def box29713_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram10_run0.bind (run row29713Orientation.signs 18 0x94b6b496b48686b564b5b86585949684867294a1b891b4a0a470764096ba95ba60ba85a6))).map Grid.toRows)
private def box29713_13_gram10_run32 : Option (Grid 12) := box29713_13_gram10_run32Rows.map Grid.ofRows
private theorem box29713_13_gram10_run32_eq : (box29713_13_gram10_run0.bind (run row29713Orientation.signs 18 0x94b6b496b48686b564b5b86585949684867294a1b891b4a0a470764096ba95ba60ba85a6)) = box29713_13_gram10_run32 := by decide +kernel

private theorem box29713_13_gram10_run : box29713_13_gram9_left.bind (run row29713Orientation.signs 50 0x94b6b496b48686b564b5b86585949684867294a1b891b4a0a470764096ba95ba60ba85a6948664b576a581a4a87491a3b09386727062a9b1a8b187b1b3a1b0a190a1b89176a0b4a0b3a0754096ba60bab1a5b0a5a9b1b0a150a140a1a451a931a03171a0) = box29713_13_gram10_run32 :=
  run_from_eq row29713Orientation.signs 32 18 0x94b6b496b48686b564b5b86585949684867294a1b891b4a0a470764096ba95ba60ba85a6948664b576a581a4a87491a3b09386727062a9b1a8b187b1b3a1b0a190a1b89176a0b4a0b3a0754096ba60bab1a5b0a5a9b1b0a150a140a1a451a931a03171a0 box29713_13_gram10_run0_eq (box29713_13_gram10_run32_eq)

def box29713_13_gram10 : Tree 12 := .close 50 0x94b6b496b48686b564b5b86585949684867294a1b891b4a0a470764096ba95ba60ba85a6948664b576a581a4a87491a3b09386727062a9b1a8b187b1b3a1b0a190a1b89176a0b4a0b3a0754096ba60bab1a5b0a5a9b1b0a150a140a1a451a931a03171a0
private theorem box29713_13_gram10_checked : box29713_13_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram10_run (by decide +kernel)

private def box29713_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram9_right.bind (run row29713Orientation.signs 32 0x98639643867243a1a431a470764063ba83b9b39883964396948676b564b596b49684b864836494638672706287b143a19681b7a0b4a0a470764063ba60ba948664b576a5b3a5b0a58672706287a1b3a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a874a8b143a1b0a150a140a1a451a931a031))).map Grid.toRows)
private def box29713_13_gram11_run0 : Option (Grid 12) := box29713_13_gram11_run0Rows.map Grid.ofRows
private theorem box29713_13_gram11_run0_eq : (box29713_13_gram9_right.bind (run row29713Orientation.signs 32 0x98639643867243a1a431a470764063ba83b9b39883964396948676b564b596b49684b864836494638672706287b143a19681b7a0b4a0a470764063ba60ba948664b576a5b3a5b0a58672706287a1b3a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a874a8b143a1b0a150a140a1a451a931a031)) = box29713_13_gram11_run0 := by decide +kernel

private def box29713_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram11_run0.bind (run row29713Orientation.signs 29 0x98639643867243a1a431a470764063ba83b9b39883964396948676b564b596b49684b864836494638672706287b143a19681b7a0b4a0a4707640))).map Grid.toRows)
private def box29713_13_gram11_run32 : Option (Grid 12) := box29713_13_gram11_run32Rows.map Grid.ofRows
private theorem box29713_13_gram11_run32_eq : (box29713_13_gram11_run0.bind (run row29713Orientation.signs 29 0x98639643867243a1a431a470764063ba83b9b39883964396948676b564b596b49684b864836494638672706287b143a19681b7a0b4a0a4707640)) = box29713_13_gram11_run32 := by decide +kernel

private theorem box29713_13_gram11_run : box29713_13_gram9_right.bind (run row29713Orientation.signs 61 0x98639643867243a1a431a470764063ba83b9b39883964396948676b564b596b49684b864836494638672706287b143a19681b7a0b4a0a470764063ba60ba948664b576a5b3a5b0a58672706287a1b3a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a874a8b143a1b0a150a140a1a451a931a031) = box29713_13_gram11_run32 :=
  run_from_eq row29713Orientation.signs 32 29 0x98639643867243a1a431a470764063ba83b9b39883964396948676b564b596b49684b864836494638672706287b143a19681b7a0b4a0a470764063ba60ba948664b576a5b3a5b0a58672706287a1b3a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a874a8b143a1b0a150a140a1a451a931a031 box29713_13_gram11_run0_eq (box29713_13_gram11_run32_eq)

def box29713_13_gram11 : Tree 12 := .close 61 0x98639643867243a1a431a470764063ba83b9b39883964396948676b564b596b49684b864836494638672706287b143a19681b7a0b4a0a470764063ba60ba948664b576a5b3a5b0a58672706287a1b3a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a874a8b143a1b0a150a140a1a451a931a031
private theorem box29713_13_gram11_checked : box29713_13_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram11_run (by decide +kernel)

def box29713_13_gram9 : Tree 12 := .split 2 0x76a5b6a5 1 10 (84261837383849) box29713_13_gram10 box29713_13_gram11
private theorem box29713_13_gram9_checked : box29713_13_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram9_run box29713_13_gram9_left_eq box29713_13_gram9_right_eq box29713_13_gram10_checked box29713_13_gram11_checked

def box29713_13_gram7 : Tree 12 := .split 9 0x87b171a0b6a5a9b1a8b1b0a1a541a931a031 5 10 (-109305970765979) box29713_13_gram8 box29713_13_gram9
private theorem box29713_13_gram7_checked : box29713_13_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram7_run box29713_13_gram7_left_eq box29713_13_gram7_right_eq box29713_13_gram8_checked box29713_13_gram9_checked

private def box29713_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram6_right.bind (run row29713Orientation.signs 32 0xb196b186968461839463867296b1b891968163ba83b964b576a5b3a58174b3648672b861872176a075a0b4a071a0531096ba60bab6a576a5b4a571a561a5b0a5a9b143a1b0a150a140a1a451a541a031))).map Grid.toRows)
private def box29713_13_gram12_run0 : Option (Grid 12) := box29713_13_gram12_run0Rows.map Grid.ofRows
private theorem box29713_13_gram12_run0_eq : (box29713_13_gram6_right.bind (run row29713Orientation.signs 32 0xb196b186968461839463867296b1b891968163ba83b964b576a5b3a58174b3648672b861872176a075a0b4a071a0531096ba60bab6a576a5b4a571a561a5b0a5a9b143a1b0a150a140a1a451a541a031)) = box29713_13_gram12_run0 := by decide +kernel

private def box29713_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram12_run0.bind (run row29713Orientation.signs 8 0xb196b186968461839463867296b1b891))).map Grid.toRows)
private def box29713_13_gram12_run32 : Option (Grid 12) := box29713_13_gram12_run32Rows.map Grid.ofRows
private theorem box29713_13_gram12_run32_eq : (box29713_13_gram12_run0.bind (run row29713Orientation.signs 8 0xb196b186968461839463867296b1b891)) = box29713_13_gram12_run32 := by decide +kernel

private theorem box29713_13_gram12_run : box29713_13_gram6_right.bind (run row29713Orientation.signs 40 0xb196b186968461839463867296b1b891968163ba83b964b576a5b3a58174b3648672b861872176a075a0b4a071a0531096ba60bab6a576a5b4a571a561a5b0a5a9b143a1b0a150a140a1a451a541a031) = box29713_13_gram12_run32 :=
  run_from_eq row29713Orientation.signs 32 8 0xb196b186968461839463867296b1b891968163ba83b964b576a5b3a58174b3648672b861872176a075a0b4a071a0531096ba60bab6a576a5b4a571a561a5b0a5a9b143a1b0a150a140a1a451a541a031 box29713_13_gram12_run0_eq (box29713_13_gram12_run32_eq)

def box29713_13_gram12 : Tree 12 := .close 40 0xb196b186968461839463867296b1b891968163ba83b964b576a5b3a58174b3648672b861872176a075a0b4a071a0531096ba60bab6a576a5b4a571a561a5b0a5a9b143a1b0a150a140a1a451a541a031
private theorem box29713_13_gram12_checked : box29713_13_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram12_run (by decide +kernel)

def box29713_13_gram6 : Tree 12 := .split 0 0x0 1 10 (94777452432205) box29713_13_gram7 box29713_13_gram12
private theorem box29713_13_gram6_checked : box29713_13_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram6_run box29713_13_gram6_left_eq box29713_13_gram6_right_eq box29713_13_gram7_checked box29713_13_gram12_checked

def box29713_13_gram2 : Tree 12 := .split 1 0x50a7 1 10 (73746222335493) box29713_13_gram3 box29713_13_gram6
theorem box29713_13_gram2_checked : box29713_13_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram2_run box29713_13_gram2_left_eq box29713_13_gram2_right_eq box29713_13_gram3_checked box29713_13_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
