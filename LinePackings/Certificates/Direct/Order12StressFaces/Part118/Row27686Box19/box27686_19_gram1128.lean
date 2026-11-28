module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram1128_run : box27686_19_gram1127_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1127_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1127_left

private def box27686_19_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1127_left 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1128_left : Option (Grid 12) := box27686_19_gram1128_leftRows.map Grid.ofRows
private theorem box27686_19_gram1128_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1127_left 0 0 1 7 (-81242858479229) false = box27686_19_gram1128_left := by decide +kernel

private def box27686_19_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1127_left 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1128_right : Option (Grid 12) := box27686_19_gram1128_rightRows.map Grid.ofRows
private theorem box27686_19_gram1128_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1127_left 0 0 1 7 (-81242858479229) true = box27686_19_gram1128_right := by decide +kernel

private def box27686_19_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1128_left.bind (run row27686Orientation.signs 7 0x87a3a34197314031914343717031))).map Grid.toRows)
private def box27686_19_gram1129_run0 : Option (Grid 12) := box27686_19_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1129_run0_eq : (box27686_19_gram1128_left.bind (run row27686Orientation.signs 7 0x87a3a34197314031914343717031)) = box27686_19_gram1129_run0 := by decide +kernel

private theorem box27686_19_gram1129_run : box27686_19_gram1128_left.bind (run row27686Orientation.signs 7 0x87a3a34197314031914343717031) = box27686_19_gram1129_run0 :=
  box27686_19_gram1129_run0_eq

private def box27686_19_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1129_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1129_left : Option (Grid 12) := box27686_19_gram1129_leftRows.map Grid.ofRows
private theorem box27686_19_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1129_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1129_left := by decide +kernel

private def box27686_19_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1129_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1129_right : Option (Grid 12) := box27686_19_gram1129_rightRows.map Grid.ofRows
private theorem box27686_19_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1129_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1129_right := by decide +kernel

private def box27686_19_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1129_left.bind (run row27686Orientation.signs 13 0xa94098408493a073a341984084a787a3807375a1a471a371a341))).map Grid.toRows)
private def box27686_19_gram1130_run0 : Option (Grid 12) := box27686_19_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1130_run0_eq : (box27686_19_gram1129_left.bind (run row27686Orientation.signs 13 0xa94098408493a073a341984084a787a3807375a1a471a371a341)) = box27686_19_gram1130_run0 := by decide +kernel

private theorem box27686_19_gram1130_run : box27686_19_gram1129_left.bind (run row27686Orientation.signs 13 0xa94098408493a073a341984084a787a3807375a1a471a371a341) = box27686_19_gram1130_run0 :=
  box27686_19_gram1130_run0_eq

private def box27686_19_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1130_run0 0 0 3 7 (23118172208556) false).map Grid.toRows)
private def box27686_19_gram1130_left : Option (Grid 12) := box27686_19_gram1130_leftRows.map Grid.ofRows
private theorem box27686_19_gram1130_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1130_run0 0 0 3 7 (23118172208556) false = box27686_19_gram1130_left := by decide +kernel

private def box27686_19_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1130_run0 0 0 3 7 (23118172208556) true).map Grid.toRows)
private def box27686_19_gram1130_right : Option (Grid 12) := box27686_19_gram1130_rightRows.map Grid.ofRows
private theorem box27686_19_gram1130_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1130_run0 0 0 3 7 (23118172208556) true = box27686_19_gram1130_right := by decide +kernel

private def box27686_19_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1130_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396718621762161a582737692a62192a0914061a597a387a392a38793a983a2732173a653635232709740527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1131_run0 : Option (Grid 12) := box27686_19_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1131_run0_eq : (box27686_19_gram1130_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396718621762161a582737692a62192a0914061a597a387a392a38793a983a2732173a653635232709740527391436372a3715371437170313270)) = box27686_19_gram1131_run0 := by decide +kernel

private def box27686_19_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1131_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_19_gram1131_run32 : Option (Grid 12) := box27686_19_gram1131_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1131_run32_eq : (box27686_19_gram1131_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_19_gram1131_run32 := by decide +kernel

private theorem box27686_19_gram1131_run : box27686_19_gram1130_left.bind (run row27686Orientation.signs 33 0x86b996b898b6987396718621762161a582737692a62192a0914061a597a387a392a38793a983a2732173a653635232709740527391436372a3715371437170313270) = box27686_19_gram1131_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b6987396718621762161a582737692a62192a0914061a597a387a392a38793a983a2732173a653635232709740527391436372a3715371437170313270 box27686_19_gram1131_run0_eq (box27686_19_gram1131_run32_eq)

def box27686_19_gram1131 : Tree 12 := .close 33 0x86b996b898b6987396718621762161a582737692a62192a0914061a597a387a392a38793a983a2732173a653635232709740527391436372a3715371437170313270
private theorem box27686_19_gram1131_checked : box27686_19_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1130_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1131_run (by decide +kernel)

private def box27686_19_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1130_right.bind (run row27686Orientation.signs 32 0x529696a5a693a983a3829562967182617621632186b996b896a561a5987396719571a6218621a9409740914061a597a392a390a3a9839873a273827381732173a653769296726352403192a03270a940974097a387a392a390a3a983a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1132_run0 : Option (Grid 12) := box27686_19_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1132_run0_eq : (box27686_19_gram1130_right.bind (run row27686Orientation.signs 32 0x529696a5a693a983a3829562967182617621632186b996b896a561a5987396719571a6218621a9409740914061a597a392a390a3a9839873a273827381732173a653769296726352403192a03270a940974097a387a392a390a3a983a2735273a07391436372a3715371437170313270)) = box27686_19_gram1132_run0 := by decide +kernel

private def box27686_19_gram1132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1132_run0.bind (run row27686Orientation.signs 24 0x529696a5a693a983a3829562967182617621632186b996b896a561a5987396719571a6218621a9409740914061a597a3))).map Grid.toRows)
private def box27686_19_gram1132_run32 : Option (Grid 12) := box27686_19_gram1132_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1132_run32_eq : (box27686_19_gram1132_run0.bind (run row27686Orientation.signs 24 0x529696a5a693a983a3829562967182617621632186b996b896a561a5987396719571a6218621a9409740914061a597a3)) = box27686_19_gram1132_run32 := by decide +kernel

private theorem box27686_19_gram1132_run : box27686_19_gram1130_right.bind (run row27686Orientation.signs 56 0x529696a5a693a983a3829562967182617621632186b996b896a561a5987396719571a6218621a9409740914061a597a392a390a3a9839873a273827381732173a653769296726352403192a03270a940974097a387a392a390a3a983a2735273a07391436372a3715371437170313270) = box27686_19_gram1132_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x529696a5a693a983a3829562967182617621632186b996b896a561a5987396719571a6218621a9409740914061a597a392a390a3a9839873a273827381732173a653769296726352403192a03270a940974097a387a392a390a3a983a2735273a07391436372a3715371437170313270 box27686_19_gram1132_run0_eq (box27686_19_gram1132_run32_eq)

def box27686_19_gram1132 : Tree 12 := .close 56 0x529696a5a693a983a3829562967182617621632186b996b896a561a5987396719571a6218621a9409740914061a597a392a390a3a9839873a273827381732173a653769296726352403192a03270a940974097a387a392a390a3a983a2735273a07391436372a3715371437170313270
private theorem box27686_19_gram1132_checked : box27686_19_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1130_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1132_run (by decide +kernel)

def box27686_19_gram1130 : Tree 12 := .split 13 0xa94098408493a073a341984084a787a3807375a1a471a371a341 3 7 (23118172208556) box27686_19_gram1131 box27686_19_gram1132
private theorem box27686_19_gram1130_checked : box27686_19_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1129_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1130_run box27686_19_gram1130_left_eq box27686_19_gram1130_right_eq box27686_19_gram1131_checked box27686_19_gram1132_checked

private def box27686_19_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1129_right.bind (run row27686Orientation.signs 16 0xa94090a3a051a34150315371a940984084a7a675a0738073507387a175a1a471))).map Grid.toRows)
private def box27686_19_gram1133_run0 : Option (Grid 12) := box27686_19_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1133_run0_eq : (box27686_19_gram1129_right.bind (run row27686Orientation.signs 16 0xa94090a3a051a34150315371a940984084a7a675a0738073507387a175a1a471)) = box27686_19_gram1133_run0 := by decide +kernel

private theorem box27686_19_gram1133_run : box27686_19_gram1129_right.bind (run row27686Orientation.signs 16 0xa94090a3a051a34150315371a940984084a7a675a0738073507387a175a1a471) = box27686_19_gram1133_run0 :=
  box27686_19_gram1133_run0_eq

private def box27686_19_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1133_run0 0 0 3 7 (23118172208556) false).map Grid.toRows)
private def box27686_19_gram1133_left : Option (Grid 12) := box27686_19_gram1133_leftRows.map Grid.ofRows
private theorem box27686_19_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1133_run0 0 0 3 7 (23118172208556) false = box27686_19_gram1133_left := by decide +kernel

private def box27686_19_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1133_run0 0 0 3 7 (23118172208556) true).map Grid.toRows)
private def box27686_19_gram1133_right : Option (Grid 12) := box27686_19_gram1133_rightRows.map Grid.ofRows
private theorem box27686_19_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1133_run0 0 0 3 7 (23118172208556) true = box27686_19_gram1133_right := by decide +kernel

private def box27686_19_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1133_left.bind (run row27686Orientation.signs 32 0x529696a5a6939573956296717621632192a032a0a9409740914096b861a592a390a39873a27352732173a0734031a621862132a0a940974043a761a587a390a3a273827381732173a6537692635282a1a341403192a03270a940974087a392a3a27352732173a073914363725371437170313270))).map Grid.toRows)
private def box27686_19_gram1134_run0 : Option (Grid 12) := box27686_19_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1134_run0_eq : (box27686_19_gram1133_left.bind (run row27686Orientation.signs 32 0x529696a5a6939573956296717621632192a032a0a9409740914096b861a592a390a39873a27352732173a0734031a621862132a0a940974043a761a587a390a3a273827381732173a6537692635282a1a341403192a03270a940974087a392a3a27352732173a073914363725371437170313270)) = box27686_19_gram1134_run0 := by decide +kernel

private def box27686_19_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1134_run0.bind (run row27686Orientation.signs 26 0x529696a5a6939573956296717621632192a032a0a9409740914096b861a592a390a39873a27352732173a0734031a621862132a0))).map Grid.toRows)
private def box27686_19_gram1134_run32 : Option (Grid 12) := box27686_19_gram1134_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1134_run32_eq : (box27686_19_gram1134_run0.bind (run row27686Orientation.signs 26 0x529696a5a6939573956296717621632192a032a0a9409740914096b861a592a390a39873a27352732173a0734031a621862132a0)) = box27686_19_gram1134_run32 := by decide +kernel

private theorem box27686_19_gram1134_run : box27686_19_gram1133_left.bind (run row27686Orientation.signs 58 0x529696a5a6939573956296717621632192a032a0a9409740914096b861a592a390a39873a27352732173a0734031a621862132a0a940974043a761a587a390a3a273827381732173a6537692635282a1a341403192a03270a940974087a392a3a27352732173a073914363725371437170313270) = box27686_19_gram1134_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x529696a5a6939573956296717621632192a032a0a9409740914096b861a592a390a39873a27352732173a0734031a621862132a0a940974043a761a587a390a3a273827381732173a6537692635282a1a341403192a03270a940974087a392a3a27352732173a073914363725371437170313270 box27686_19_gram1134_run0_eq (box27686_19_gram1134_run32_eq)

def box27686_19_gram1134 : Tree 12 := .close 58 0x529696a5a6939573956296717621632192a032a0a9409740914096b861a592a390a39873a27352732173a0734031a621862132a0a940974043a761a587a390a3a273827381732173a6537692635282a1a341403192a03270a940974087a392a3a27352732173a073914363725371437170313270
private theorem box27686_19_gram1134_checked : box27686_19_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1133_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1134_run (by decide +kernel)

private def box27686_19_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1133_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a653914376926352403192a03270a940974043a787a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_19_gram1135_run0 : Option (Grid 12) := box27686_19_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1135_run0_eq : (box27686_19_gram1133_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a653914376926352403192a03270a940974043a787a392a390a3a2735273a0736372537170313270)) = box27686_19_gram1135_run0 := by decide +kernel

private def box27686_19_gram1135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1135_run0.bind (run row27686Orientation.signs 8 0x98b6987396718621762186b996a561a5))).map Grid.toRows)
private def box27686_19_gram1135_run32 : Option (Grid 12) := box27686_19_gram1135_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1135_run32_eq : (box27686_19_gram1135_run0.bind (run row27686Orientation.signs 8 0x98b6987396718621762186b996a561a5)) = box27686_19_gram1135_run32 := by decide +kernel

private theorem box27686_19_gram1135_run : box27686_19_gram1133_right.bind (run row27686Orientation.signs 40 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a653914376926352403192a03270a940974043a787a392a390a3a2735273a0736372537170313270) = box27686_19_gram1135_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a653914376926352403192a03270a940974043a787a392a390a3a2735273a0736372537170313270 box27686_19_gram1135_run0_eq (box27686_19_gram1135_run32_eq)

def box27686_19_gram1135 : Tree 12 := .close 40 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a653914376926352403192a03270a940974043a787a392a390a3a2735273a0736372537170313270
private theorem box27686_19_gram1135_checked : box27686_19_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1133_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1135_run (by decide +kernel)

def box27686_19_gram1133 : Tree 12 := .split 16 0xa94090a3a051a34150315371a940984084a7a675a0738073507387a175a1a471 3 7 (23118172208556) box27686_19_gram1134 box27686_19_gram1135
private theorem box27686_19_gram1133_checked : box27686_19_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1129_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1133_run box27686_19_gram1133_left_eq box27686_19_gram1133_right_eq box27686_19_gram1134_checked box27686_19_gram1135_checked

def box27686_19_gram1129 : Tree 12 := .split 7 0x87a3a34197314031914343717031 1 10 (150100704149380) box27686_19_gram1130 box27686_19_gram1133
private theorem box27686_19_gram1129_checked : box27686_19_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1128_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1129_run box27686_19_gram1129_left_eq box27686_19_gram1129_right_eq box27686_19_gram1130_checked box27686_19_gram1133_checked

private def box27686_19_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1128_right.bind (run row27686Orientation.signs 21 0xa6536352632060525273537175a3217350735371a341503140313270914375a1a4716371537143717031))).map Grid.toRows)
private def box27686_19_gram1136_run0 : Option (Grid 12) := box27686_19_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1136_run0_eq : (box27686_19_gram1128_right.bind (run row27686Orientation.signs 21 0xa6536352632060525273537175a3217350735371a341503140313270914375a1a4716371537143717031)) = box27686_19_gram1136_run0 := by decide +kernel

private theorem box27686_19_gram1136_run : box27686_19_gram1128_right.bind (run row27686Orientation.signs 21 0xa6536352632060525273537175a3217350735371a341503140313270914375a1a4716371537143717031) = box27686_19_gram1136_run0 :=
  box27686_19_gram1136_run0_eq

private def box27686_19_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1136_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1136_left : Option (Grid 12) := box27686_19_gram1136_leftRows.map Grid.ofRows
private theorem box27686_19_gram1136_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1136_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1136_left := by decide +kernel

private def box27686_19_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1136_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1136_right : Option (Grid 12) := box27686_19_gram1136_rightRows.map Grid.ofRows
private theorem box27686_19_gram1136_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1136_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1136_right := by decide +kernel

private def box27686_19_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1136_left.bind (run row27686Orientation.signs 32 0x86b961a582739671a6217621217332a061a5a27332a0a94098409740914090a38493a27376a2a62132a0a940984061a58493a273217380738471a05197415031a62132a09840914061a587a390a3a273217384715371a341a62132a0a94084a761a587a3a273a073807387a175a1a471a371a051a341))).map Grid.toRows)
private def box27686_19_gram1137_run0 : Option (Grid 12) := box27686_19_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1137_run0_eq : (box27686_19_gram1136_left.bind (run row27686Orientation.signs 32 0x86b961a582739671a6217621217332a061a5a27332a0a94098409740914090a38493a27376a2a62132a0a940984061a58493a273217380738471a05197415031a62132a09840914061a587a390a3a273217384715371a341a62132a0a94084a761a587a3a273a073807387a175a1a471a371a051a341)) = box27686_19_gram1137_run0 := by decide +kernel

private def box27686_19_gram1137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1137_run0.bind (run row27686Orientation.signs 27 0x86b961a582739671a6217621217332a061a5a27332a0a94098409740914090a38493a27376a2a62132a0a940984061a58493a2732173))).map Grid.toRows)
private def box27686_19_gram1137_run32 : Option (Grid 12) := box27686_19_gram1137_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1137_run32_eq : (box27686_19_gram1137_run0.bind (run row27686Orientation.signs 27 0x86b961a582739671a6217621217332a061a5a27332a0a94098409740914090a38493a27376a2a62132a0a940984061a58493a2732173)) = box27686_19_gram1137_run32 := by decide +kernel

private theorem box27686_19_gram1137_run : box27686_19_gram1136_left.bind (run row27686Orientation.signs 59 0x86b961a582739671a6217621217332a061a5a27332a0a94098409740914090a38493a27376a2a62132a0a940984061a58493a273217380738471a05197415031a62132a09840914061a587a390a3a273217384715371a341a62132a0a94084a761a587a3a273a073807387a175a1a471a371a051a341) = box27686_19_gram1137_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x86b961a582739671a6217621217332a061a5a27332a0a94098409740914090a38493a27376a2a62132a0a940984061a58493a273217380738471a05197415031a62132a09840914061a587a390a3a273217384715371a341a62132a0a94084a761a587a3a273a073807387a175a1a471a371a051a341 box27686_19_gram1137_run0_eq (box27686_19_gram1137_run32_eq)

private def box27686_19_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1137_run32 0 0 3 7 (23118172208556) false).map Grid.toRows)
private def box27686_19_gram1137_left : Option (Grid 12) := box27686_19_gram1137_leftRows.map Grid.ofRows
private theorem box27686_19_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1137_run32 0 0 3 7 (23118172208556) false = box27686_19_gram1137_left := by decide +kernel

private def box27686_19_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1137_run32 0 0 3 7 (23118172208556) true).map Grid.toRows)
private def box27686_19_gram1137_right : Option (Grid 12) := box27686_19_gram1137_rightRows.map Grid.ofRows
private theorem box27686_19_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1137_run32 0 0 3 7 (23118172208556) true = box27686_19_gram1137_right := by decide +kernel

private def box27686_19_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1137_left.bind (run row27686Orientation.signs 32 0x98b696a595a3a693a9839873a382956296719571826186217621632192a032a0a940974086b996b898b661a587a392a390a39873a27382735273217396718261a051a341973150314031a62186217621327098409740914086b987a390a3a27382732173a073807391439671a37153714371826197317031))).map Grid.toRows)
private def box27686_19_gram1138_run0 : Option (Grid 12) := box27686_19_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1138_run0_eq : (box27686_19_gram1137_left.bind (run row27686Orientation.signs 32 0x98b696a595a3a693a9839873a382956296719571826186217621632192a032a0a940974086b996b898b661a587a392a390a39873a27382735273217396718261a051a341973150314031a62186217621327098409740914086b987a390a3a27382732173a073807391439671a37153714371826197317031)) = box27686_19_gram1138_run0 := by decide +kernel

private def box27686_19_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1138_run0.bind (run row27686Orientation.signs 28 0x98b696a595a3a693a9839873a382956296719571826186217621632192a032a0a940974086b996b898b661a587a392a390a39873a2738273))).map Grid.toRows)
private def box27686_19_gram1138_run32 : Option (Grid 12) := box27686_19_gram1138_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1138_run32_eq : (box27686_19_gram1138_run0.bind (run row27686Orientation.signs 28 0x98b696a595a3a693a9839873a382956296719571826186217621632192a032a0a940974086b996b898b661a587a392a390a39873a2738273)) = box27686_19_gram1138_run32 := by decide +kernel

private theorem box27686_19_gram1138_run : box27686_19_gram1137_left.bind (run row27686Orientation.signs 60 0x98b696a595a3a693a9839873a382956296719571826186217621632192a032a0a940974086b996b898b661a587a392a390a39873a27382735273217396718261a051a341973150314031a62186217621327098409740914086b987a390a3a27382732173a073807391439671a37153714371826197317031) = box27686_19_gram1138_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x98b696a595a3a693a9839873a382956296719571826186217621632192a032a0a940974086b996b898b661a587a392a390a39873a27382735273217396718261a051a341973150314031a62186217621327098409740914086b987a390a3a27382732173a073807391439671a37153714371826197317031 box27686_19_gram1138_run0_eq (box27686_19_gram1138_run32_eq)

def box27686_19_gram1138 : Tree 12 := .close 60 0x98b696a595a3a693a9839873a382956296719571826186217621632192a032a0a940974086b996b898b661a587a392a390a39873a27382735273217396718261a051a341973150314031a62186217621327098409740914086b987a390a3a27382732173a073807391439671a37153714371826197317031
private theorem box27686_19_gram1138_checked : box27686_19_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1137_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1138_run (by decide +kernel)

private def box27686_19_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1137_right.bind (run row27686Orientation.signs 32 0x8691967198618621762186b996b898b661a598738273217396718261a6218621762132709840974086b987a3a27382732173807391439671a371437182617031))).map Grid.toRows)
private def box27686_19_gram1139_run0 : Option (Grid 12) := box27686_19_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1139_run0_eq : (box27686_19_gram1137_right.bind (run row27686Orientation.signs 32 0x8691967198618621762186b996b898b661a598738273217396718261a6218621762132709840974086b987a3a27382732173807391439671a371437182617031)) = box27686_19_gram1139_run0 := by decide +kernel

private theorem box27686_19_gram1139_run : box27686_19_gram1137_right.bind (run row27686Orientation.signs 32 0x8691967198618621762186b996b898b661a598738273217396718261a6218621762132709840974086b987a3a27382732173807391439671a371437182617031) = box27686_19_gram1139_run0 :=
  box27686_19_gram1139_run0_eq

def box27686_19_gram1139 : Tree 12 := .close 32 0x8691967198618621762186b996b898b661a598738273217396718261a6218621762132709840974086b987a3a27382732173807391439671a371437182617031
private theorem box27686_19_gram1139_checked : box27686_19_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1137_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1139_run (by decide +kernel)

def box27686_19_gram1137 : Tree 12 := .split 59 0x86b961a582739671a6217621217332a061a5a27332a0a94098409740914090a38493a27376a2a62132a0a940984061a58493a273217380738471a05197415031a62132a09840914061a587a390a3a273217384715371a341a62132a0a94084a761a587a3a273a073807387a175a1a471a371a051a341 3 7 (23118172208556) box27686_19_gram1138 box27686_19_gram1139
private theorem box27686_19_gram1137_checked : box27686_19_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1136_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1137_run box27686_19_gram1137_left_eq box27686_19_gram1137_right_eq box27686_19_gram1138_checked box27686_19_gram1139_checked

private def box27686_19_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1136_right.bind (run row27686Orientation.signs 32 0x86919861862186b996b898b661a59671a62186217621914086b961a596a39873a273827321739143635282a19671a62132a0a9409840974061a597a390a38493a27352732173807376a25371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a27387a175a154a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1140_run0 : Option (Grid 12) := box27686_19_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1140_run0_eq : (box27686_19_gram1136_right.bind (run row27686Orientation.signs 32 0x86919861862186b996b898b661a59671a62186217621914086b961a596a39873a273827321739143635282a19671a62132a0a9409840974061a597a390a38493a27352732173807376a25371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a27387a175a154a1a471a051a341)) = box27686_19_gram1140_run0 := by decide +kernel

private def box27686_19_gram1140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1140_run0.bind (run row27686Orientation.signs 27 0x86919861862186b996b898b661a59671a62186217621914086b961a596a39873a273827321739143635282a19671a62132a0a9409840))).map Grid.toRows)
private def box27686_19_gram1140_run32 : Option (Grid 12) := box27686_19_gram1140_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1140_run32_eq : (box27686_19_gram1140_run0.bind (run row27686Orientation.signs 27 0x86919861862186b996b898b661a59671a62186217621914086b961a596a39873a273827321739143635282a19671a62132a0a9409840)) = box27686_19_gram1140_run32 := by decide +kernel

private theorem box27686_19_gram1140_run : box27686_19_gram1136_right.bind (run row27686Orientation.signs 59 0x86919861862186b996b898b661a59671a62186217621914086b961a596a39873a273827321739143635282a19671a62132a0a9409840974061a597a390a38493a27352732173807376a25371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a27387a175a154a1a471a051a341) = box27686_19_gram1140_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x86919861862186b996b898b661a59671a62186217621914086b961a596a39873a273827321739143635282a19671a62132a0a9409840974061a597a390a38493a27352732173807376a25371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a27387a175a154a1a471a051a341 box27686_19_gram1140_run0_eq (box27686_19_gram1140_run32_eq)

def box27686_19_gram1140 : Tree 12 := .close 59 0x86919861862186b996b898b661a59671a62186217621914086b961a596a39873a273827321739143635282a19671a62132a0a9409840974061a597a390a38493a27352732173807376a25371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a27387a175a154a1a471a051a341
private theorem box27686_19_gram1140_checked : box27686_19_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1136_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1140_run (by decide +kernel)

def box27686_19_gram1136 : Tree 12 := .split 21 0xa6536352632060525273537175a3217350735371a341503140313270914375a1a4716371537143717031 1 10 (150100704149380) box27686_19_gram1137 box27686_19_gram1140
private theorem box27686_19_gram1136_checked : box27686_19_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1128_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1136_run box27686_19_gram1136_left_eq box27686_19_gram1136_right_eq box27686_19_gram1137_checked box27686_19_gram1140_checked

def box27686_19_gram1128 : Tree 12 := .split 0 0x0 1 7 (-81242858479229) box27686_19_gram1129 box27686_19_gram1136
theorem box27686_19_gram1128_checked : box27686_19_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1127_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1128_run box27686_19_gram1128_left_eq box27686_19_gram1128_right_eq box27686_19_gram1129_checked box27686_19_gram1136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
