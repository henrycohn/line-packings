module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram627_run : box27686_25_gram603_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram603_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram603_right

private def box27686_25_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram603_right 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram627_left : Option (Grid 12) := box27686_25_gram627_leftRows.map Grid.ofRows
private theorem box27686_25_gram627_left_eq : splitChild? row27686Orientation.signs box27686_25_gram603_right 0 0 1 7 (-83839848594067) false = box27686_25_gram627_left := by decide +kernel

private def box27686_25_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram603_right 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram627_right : Option (Grid 12) := box27686_25_gram627_rightRows.map Grid.ofRows
private theorem box27686_25_gram627_right_eq : splitChild? row27686Orientation.signs box27686_25_gram603_right 0 0 1 7 (-83839848594067) true = box27686_25_gram627_right := by decide +kernel

private def box27686_25_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram627_left.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_25_gram628_run0 : Option (Grid 12) := box27686_25_gram628_run0Rows.map Grid.ofRows
private theorem box27686_25_gram628_run0_eq : (box27686_25_gram627_left.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_25_gram628_run0 := by decide +kernel

private theorem box27686_25_gram628_run : box27686_25_gram627_left.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_25_gram628_run0 :=
  box27686_25_gram628_run0_eq

private def box27686_25_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram628_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram628_left : Option (Grid 12) := box27686_25_gram628_leftRows.map Grid.ofRows
private theorem box27686_25_gram628_left_eq : splitChild? row27686Orientation.signs box27686_25_gram628_run0 0 0 1 10 (129175673960916) false = box27686_25_gram628_left := by decide +kernel

private def box27686_25_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram628_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram628_right : Option (Grid 12) := box27686_25_gram628_rightRows.map Grid.ofRows
private theorem box27686_25_gram628_right_eq : splitChild? row27686Orientation.signs box27686_25_gram628_run0 0 0 1 10 (129175673960916) true = box27686_25_gram628_right := by decide +kernel

private def box27686_25_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram628_left.bind (run row27686Orientation.signs 32 0x8741817387418493a9409840632090a38493a98352736052847154715371a041a940984084a787a380a384935273a073807350739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram629_run0 : Option (Grid 12) := box27686_25_gram629_run0Rows.map Grid.ofRows
private theorem box27686_25_gram629_run0_eq : (box27686_25_gram628_left.bind (run row27686Orientation.signs 32 0x8741817387418493a9409840632090a38493a98352736052847154715371a041a940984084a787a380a384935273a073807350739853954387a175a154a1a471a371)) = box27686_25_gram629_run0 := by decide +kernel

private def box27686_25_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram629_run0.bind (run row27686Orientation.signs 1 0x8741))).map Grid.toRows)
private def box27686_25_gram629_run32 : Option (Grid 12) := box27686_25_gram629_run32Rows.map Grid.ofRows
private theorem box27686_25_gram629_run32_eq : (box27686_25_gram629_run0.bind (run row27686Orientation.signs 1 0x8741)) = box27686_25_gram629_run32 := by decide +kernel

private theorem box27686_25_gram629_run : box27686_25_gram628_left.bind (run row27686Orientation.signs 33 0x8741817387418493a9409840632090a38493a98352736052847154715371a041a940984084a787a380a384935273a073807350739853954387a175a154a1a471a371) = box27686_25_gram629_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8741817387418493a9409840632090a38493a98352736052847154715371a041a940984084a787a380a384935273a073807350739853954387a175a154a1a471a371 box27686_25_gram629_run0_eq (box27686_25_gram629_run32_eq)

private def box27686_25_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram629_run32 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram629_left : Option (Grid 12) := box27686_25_gram629_leftRows.map Grid.ofRows
private theorem box27686_25_gram629_left_eq : splitChild? row27686Orientation.signs box27686_25_gram629_run32 0 0 3 7 (-9832174715745) false = box27686_25_gram629_left := by decide +kernel

private def box27686_25_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram629_run32 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram629_right : Option (Grid 12) := box27686_25_gram629_rightRows.map Grid.ofRows
private theorem box27686_25_gram629_right_eq : splitChild? row27686Orientation.signs box27686_25_gram629_run32 0 0 3 7 (-9832174715745) true = box27686_25_gram629_right := by decide +kernel

private def box27686_25_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram629_left.bind (run row27686Orientation.signs 32 0x926595749673975376929562968186b963b996b8b398987396a18621974061a5a675917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a371537143717031))).map Grid.toRows)
private def box27686_25_gram630_run0 : Option (Grid 12) := box27686_25_gram630_run0Rows.map Grid.ofRows
private theorem box27686_25_gram630_run0_eq : (box27686_25_gram629_left.bind (run row27686Orientation.signs 32 0x926595749673975376929562968186b963b996b8b398987396a18621974061a5a675917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a371537143717031)) = box27686_25_gram630_run0 := by decide +kernel

private def box27686_25_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram630_run0.bind (run row27686Orientation.signs 8 0x926595749673975376929562968186b9))).map Grid.toRows)
private def box27686_25_gram630_run32 : Option (Grid 12) := box27686_25_gram630_run32Rows.map Grid.ofRows
private theorem box27686_25_gram630_run32_eq : (box27686_25_gram630_run0.bind (run row27686Orientation.signs 8 0x926595749673975376929562968186b9)) = box27686_25_gram630_run32 := by decide +kernel

private theorem box27686_25_gram630_run : box27686_25_gram629_left.bind (run row27686Orientation.signs 40 0x926595749673975376929562968186b963b996b8b398987396a18621974061a5a675917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a371537143717031) = box27686_25_gram630_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x926595749673975376929562968186b963b996b8b398987396a18621974061a5a675917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a371537143717031 box27686_25_gram630_run0_eq (box27686_25_gram630_run32_eq)

def box27686_25_gram630 : Tree 12 := .close 40 0x926595749673975376929562968186b963b996b8b398987396a18621974061a5a675917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a371537143717031
private theorem box27686_25_gram630_checked : box27686_25_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram630_run (by decide +kernel)

private def box27686_25_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram629_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a596a3a69398739562635296a197318621a94096b861a5a6759574917492a3978398738273527381732173a65363528741403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a6536352a3716371437170313270))).map Grid.toRows)
private def box27686_25_gram631_run0 : Option (Grid 12) := box27686_25_gram631_run0Rows.map Grid.ofRows
private theorem box27686_25_gram631_run0_eq : (box27686_25_gram629_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a596a3a69398739562635296a197318621a94096b861a5a6759574917492a3978398738273527381732173a65363528741403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a6536352a3716371437170313270)) = box27686_25_gram631_run0 := by decide +kernel

private def box27686_25_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram631_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696a596a3a69398739562635296a197318621a94096b861a5a6759574917492a397839873))).map Grid.toRows)
private def box27686_25_gram631_run32 : Option (Grid 12) := box27686_25_gram631_run32Rows.map Grid.ofRows
private theorem box27686_25_gram631_run32_eq : (box27686_25_gram631_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696a596a3a69398739562635296a197318621a94096b861a5a6759574917492a397839873)) = box27686_25_gram631_run32 := by decide +kernel

private theorem box27686_25_gram631_run : box27686_25_gram629_right.bind (run row27686Orientation.signs 53 0x86b996b898b696a596a3a69398739562635296a197318621a94096b861a5a6759574917492a3978398738273527381732173a65363528741403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a6536352a3716371437170313270) = box27686_25_gram631_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b696a596a3a69398739562635296a197318621a94096b861a5a6759574917492a3978398738273527381732173a65363528741403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a6536352a3716371437170313270 box27686_25_gram631_run0_eq (box27686_25_gram631_run32_eq)

def box27686_25_gram631 : Tree 12 := .close 53 0x86b996b898b696a596a3a69398739562635296a197318621a94096b861a5a6759574917492a3978398738273527381732173a65363528741403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a6536352a3716371437170313270
private theorem box27686_25_gram631_checked : box27686_25_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram629_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram631_run (by decide +kernel)

def box27686_25_gram629 : Tree 12 := .split 33 0x8741817387418493a9409840632090a38493a98352736052847154715371a041a940984084a787a380a384935273a073807350739853954387a175a154a1a471a371 3 7 (-9832174715745) box27686_25_gram630 box27686_25_gram631
private theorem box27686_25_gram629_checked : box27686_25_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram628_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram629_run box27686_25_gram629_left_eq box27686_25_gram629_right_eq box27686_25_gram630_checked box27686_25_gram631_checked

private def box27686_25_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram628_right.bind (run row27686Orientation.signs 14 0x63206052847184a787a3527350739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram632_run0 : Option (Grid 12) := box27686_25_gram632_run0Rows.map Grid.ofRows
private theorem box27686_25_gram632_run0_eq : (box27686_25_gram628_right.bind (run row27686Orientation.signs 14 0x63206052847184a787a3527350739853954387a175a154a1a471a371)) = box27686_25_gram632_run0 := by decide +kernel

private theorem box27686_25_gram632_run : box27686_25_gram628_right.bind (run row27686Orientation.signs 14 0x63206052847184a787a3527350739853954387a175a154a1a471a371) = box27686_25_gram632_run0 :=
  box27686_25_gram632_run0_eq

private def box27686_25_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram632_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram632_left : Option (Grid 12) := box27686_25_gram632_leftRows.map Grid.ofRows
private theorem box27686_25_gram632_left_eq : splitChild? row27686Orientation.signs box27686_25_gram632_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram632_left := by decide +kernel

private def box27686_25_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram632_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram632_right : Option (Grid 12) := box27686_25_gram632_rightRows.map Grid.ofRows
private theorem box27686_25_gram632_right_eq : splitChild? row27686Orientation.signs box27686_25_gram632_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram632_right := by decide +kernel

private def box27686_25_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram632_left.bind (run row27686Orientation.signs 22 0x605276325031a9409840849352738073635284715371a05140313270984087a375a384938073a37143717031))).map Grid.toRows)
private def box27686_25_gram633_run0 : Option (Grid 12) := box27686_25_gram633_run0Rows.map Grid.ofRows
private theorem box27686_25_gram633_run0_eq : (box27686_25_gram632_left.bind (run row27686Orientation.signs 22 0x605276325031a9409840849352738073635284715371a05140313270984087a375a384938073a37143717031)) = box27686_25_gram633_run0 := by decide +kernel

private theorem box27686_25_gram633_run : box27686_25_gram632_left.bind (run row27686Orientation.signs 22 0x605276325031a9409840849352738073635284715371a05140313270984087a375a384938073a37143717031) = box27686_25_gram633_run0 :=
  box27686_25_gram633_run0_eq

private def box27686_25_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram633_run0 0 0 1 7 (-89510335018366) false).map Grid.toRows)
private def box27686_25_gram633_left : Option (Grid 12) := box27686_25_gram633_leftRows.map Grid.ofRows
private theorem box27686_25_gram633_left_eq : splitChild? row27686Orientation.signs box27686_25_gram633_run0 0 0 1 7 (-89510335018366) false = box27686_25_gram633_left := by decide +kernel

private def box27686_25_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram633_run0 0 0 1 7 (-89510335018366) true).map Grid.toRows)
private def box27686_25_gram633_right : Option (Grid 12) := box27686_25_gram633_rightRows.map Grid.ofRows
private theorem box27686_25_gram633_right_eq : splitChild? row27686Orientation.signs box27686_25_gram633_run0 0 0 1 7 (-89510335018366) true = box27686_25_gram633_right := by decide +kernel

private def box27686_25_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram633_left.bind (run row27686Orientation.signs 32 0x816261528132826186b9529661a59873967395738273527381732173a653769263527632957192a03270a9409740961061a597a387a375a392a390a3a983a2735273a073a6539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram634_run0 : Option (Grid 12) := box27686_25_gram634_run0Rows.map Grid.ofRows
private theorem box27686_25_gram634_run0_eq : (box27686_25_gram633_left.bind (run row27686Orientation.signs 32 0x816261528132826186b9529661a59873967395738273527381732173a653769263527632957192a03270a9409740961061a597a387a375a392a390a3a983a2735273a073a6539143635275a1a3716371537143717031)) = box27686_25_gram634_run0 := by decide +kernel

private def box27686_25_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram634_run0.bind (run row27686Orientation.signs 11 0x816261528132826186b9529661a59873967395738273))).map Grid.toRows)
private def box27686_25_gram634_run32 : Option (Grid 12) := box27686_25_gram634_run32Rows.map Grid.ofRows
private theorem box27686_25_gram634_run32_eq : (box27686_25_gram634_run0.bind (run row27686Orientation.signs 11 0x816261528132826186b9529661a59873967395738273)) = box27686_25_gram634_run32 := by decide +kernel

private theorem box27686_25_gram634_run : box27686_25_gram633_left.bind (run row27686Orientation.signs 43 0x816261528132826186b9529661a59873967395738273527381732173a653769263527632957192a03270a9409740961061a597a387a375a392a390a3a983a2735273a073a6539143635275a1a3716371537143717031) = box27686_25_gram634_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x816261528132826186b9529661a59873967395738273527381732173a653769263527632957192a03270a9409740961061a597a387a375a392a390a3a983a2735273a073a6539143635275a1a3716371537143717031 box27686_25_gram634_run0_eq (box27686_25_gram634_run32_eq)

def box27686_25_gram634 : Tree 12 := .close 43 0x816261528132826186b9529661a59873967395738273527381732173a653769263527632957192a03270a9409740961061a597a387a375a392a390a3a983a2735273a073a6539143635275a1a3716371537143717031
private theorem box27686_25_gram634_checked : box27686_25_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram633_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram634_run (by decide +kernel)

private def box27686_25_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram633_right.bind (run row27686Orientation.signs 32 0x9265957492a396839873527397539562635296716371537186217621a9409740321086b996a561a5a67575a392a3a69398739573a2738273527381732173a6539543635254715371874140313270a9409740961061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram635_run0 : Option (Grid 12) := box27686_25_gram635_run0Rows.map Grid.ofRows
private theorem box27686_25_gram635_run0_eq : (box27686_25_gram633_right.bind (run row27686Orientation.signs 32 0x9265957492a396839873527397539562635296716371537186217621a9409740321086b996a561a5a67575a392a3a69398739573a2738273527381732173a6539543635254715371874140313270a9409740961061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_25_gram635_run0 := by decide +kernel

private def box27686_25_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram635_run0.bind (run row27686Orientation.signs 30 0x9265957492a396839873527397539562635296716371537186217621a9409740321086b996a561a5a67575a392a3a69398739573a273827352738173))).map Grid.toRows)
private def box27686_25_gram635_run32 : Option (Grid 12) := box27686_25_gram635_run32Rows.map Grid.ofRows
private theorem box27686_25_gram635_run32_eq : (box27686_25_gram635_run0.bind (run row27686Orientation.signs 30 0x9265957492a396839873527397539562635296716371537186217621a9409740321086b996a561a5a67575a392a3a69398739573a273827352738173)) = box27686_25_gram635_run32 := by decide +kernel

private theorem box27686_25_gram635_run : box27686_25_gram633_right.bind (run row27686Orientation.signs 62 0x9265957492a396839873527397539562635296716371537186217621a9409740321086b996a561a5a67575a392a3a69398739573a2738273527381732173a6539543635254715371874140313270a9409740961061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_25_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x9265957492a396839873527397539562635296716371537186217621a9409740321086b996a561a5a67575a392a3a69398739573a2738273527381732173a6539543635254715371874140313270a9409740961061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_25_gram635_run0_eq (box27686_25_gram635_run32_eq)

def box27686_25_gram635 : Tree 12 := .close 62 0x9265957492a396839873527397539562635296716371537186217621a9409740321086b996a561a5a67575a392a3a69398739573a2738273527381732173a6539543635254715371874140313270a9409740961061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_25_gram635_checked : box27686_25_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram633_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram635_run (by decide +kernel)

def box27686_25_gram633 : Tree 12 := .split 22 0x605276325031a9409840849352738073635284715371a05140313270984087a375a384938073a37143717031 1 7 (-89510335018366) box27686_25_gram634 box27686_25_gram635
private theorem box27686_25_gram633_checked : box27686_25_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram632_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram633_run box27686_25_gram633_left_eq box27686_25_gram633_right_eq box27686_25_gram634_checked box27686_25_gram635_checked

private def box27686_25_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram632_right.bind (run row27686Orientation.signs 13 0x98408493527340313270a940984075a3a0738073a37143717031))).map Grid.toRows)
private def box27686_25_gram636_run0 : Option (Grid 12) := box27686_25_gram636_run0Rows.map Grid.ofRows
private theorem box27686_25_gram636_run0_eq : (box27686_25_gram632_right.bind (run row27686Orientation.signs 13 0x98408493527340313270a940984075a3a0738073a37143717031)) = box27686_25_gram636_run0 := by decide +kernel

private theorem box27686_25_gram636_run : box27686_25_gram632_right.bind (run row27686Orientation.signs 13 0x98408493527340313270a940984075a3a0738073a37143717031) = box27686_25_gram636_run0 :=
  box27686_25_gram636_run0_eq

private def box27686_25_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram636_run0 0 0 1 7 (-89510335018366) false).map Grid.toRows)
private def box27686_25_gram636_left : Option (Grid 12) := box27686_25_gram636_leftRows.map Grid.ofRows
private theorem box27686_25_gram636_left_eq : splitChild? row27686Orientation.signs box27686_25_gram636_run0 0 0 1 7 (-89510335018366) false = box27686_25_gram636_left := by decide +kernel

private def box27686_25_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram636_run0 0 0 1 7 (-89510335018366) true).map Grid.toRows)
private def box27686_25_gram636_right : Option (Grid 12) := box27686_25_gram636_rightRows.map Grid.ofRows
private theorem box27686_25_gram636_right_eq : splitChild? row27686Orientation.signs box27686_25_gram636_run0 0 0 1 7 (-89510335018366) true = box27686_25_gram636_right := by decide +kernel

private def box27686_25_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram636_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598739673827381732173a6537692635276329671862192a082703270a940974061a597a387a390a380a3a983a273827352732173a0738073a65376539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram637_run0 : Option (Grid 12) := box27686_25_gram637_run0Rows.map Grid.ofRows
private theorem box27686_25_gram637_run0_eq : (box27686_25_gram636_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598739673827381732173a6537692635276329671862192a082703270a940974061a597a387a390a380a3a983a273827352732173a0738073a65376539143635275a1a3716371537143717031)) = box27686_25_gram637_run0 := by decide +kernel

private def box27686_25_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram637_run0.bind (run row27686Orientation.signs 10 0x862186b996b861a598739673827381732173a653))).map Grid.toRows)
private def box27686_25_gram637_run32 : Option (Grid 12) := box27686_25_gram637_run32Rows.map Grid.ofRows
private theorem box27686_25_gram637_run32_eq : (box27686_25_gram637_run0.bind (run row27686Orientation.signs 10 0x862186b996b861a598739673827381732173a653)) = box27686_25_gram637_run32 := by decide +kernel

private theorem box27686_25_gram637_run : box27686_25_gram636_left.bind (run row27686Orientation.signs 42 0x862186b996b861a598739673827381732173a6537692635276329671862192a082703270a940974061a597a387a390a380a3a983a273827352732173a0738073a65376539143635275a1a3716371537143717031) = box27686_25_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862186b996b861a598739673827381732173a6537692635276329671862192a082703270a940974061a597a387a390a380a3a983a273827352732173a0738073a65376539143635275a1a3716371537143717031 box27686_25_gram637_run0_eq (box27686_25_gram637_run32_eq)

def box27686_25_gram637 : Tree 12 := .close 42 0x862186b996b861a598739673827381732173a6537692635276329671862192a082703270a940974061a597a387a390a380a3a983a273827352732173a0738073a65376539143635275a1a3716371537143717031
private theorem box27686_25_gram637_checked : box27686_25_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram637_run (by decide +kernel)

private def box27686_25_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram636_right.bind (run row27686Orientation.signs 32 0xa165a693a382618263528261a94086b996b896a586a561a5a67582a3a693987395738573a2738273527381732173a65395436352967154715371874140313270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram638_run0 : Option (Grid 12) := box27686_25_gram638_run0Rows.map Grid.ofRows
private theorem box27686_25_gram638_run0_eq : (box27686_25_gram636_right.bind (run row27686Orientation.signs 32 0xa165a693a382618263528261a94086b996b896a586a561a5a67582a3a693987395738573a2738273527381732173a65395436352967154715371874140313270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a4718471a3716371537143717031)) = box27686_25_gram638_run0 := by decide +kernel

private def box27686_25_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram638_run0.bind (run row27686Orientation.signs 23 0xa165a693a382618263528261a94086b996b896a586a561a5a67582a3a693987395738573a2738273527381732173))).map Grid.toRows)
private def box27686_25_gram638_run32 : Option (Grid 12) := box27686_25_gram638_run32Rows.map Grid.ofRows
private theorem box27686_25_gram638_run32_eq : (box27686_25_gram638_run0.bind (run row27686Orientation.signs 23 0xa165a693a382618263528261a94086b996b896a586a561a5a67582a3a693987395738573a2738273527381732173)) = box27686_25_gram638_run32 := by decide +kernel

private theorem box27686_25_gram638_run : box27686_25_gram636_right.bind (run row27686Orientation.signs 55 0xa165a693a382618263528261a94086b996b896a586a561a5a67582a3a693987395738573a2738273527381732173a65395436352967154715371874140313270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a4718471a3716371537143717031) = box27686_25_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa165a693a382618263528261a94086b996b896a586a561a5a67582a3a693987395738573a2738273527381732173a65395436352967154715371874140313270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a4718471a3716371537143717031 box27686_25_gram638_run0_eq (box27686_25_gram638_run32_eq)

def box27686_25_gram638 : Tree 12 := .close 55 0xa165a693a382618263528261a94086b996b896a586a561a5a67582a3a693987395738573a2738273527381732173a65395436352967154715371874140313270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a4718471a3716371537143717031
private theorem box27686_25_gram638_checked : box27686_25_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram638_run (by decide +kernel)

def box27686_25_gram636 : Tree 12 := .split 13 0x98408493527340313270a940984075a3a0738073a37143717031 1 7 (-89510335018366) box27686_25_gram637 box27686_25_gram638
private theorem box27686_25_gram636_checked : box27686_25_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram636_run box27686_25_gram636_left_eq box27686_25_gram636_right_eq box27686_25_gram637_checked box27686_25_gram638_checked

def box27686_25_gram632 : Tree 12 := .split 14 0x63206052847184a787a3527350739853954387a175a154a1a471a371 3 7 (-9832174715745) box27686_25_gram633 box27686_25_gram636
private theorem box27686_25_gram632_checked : box27686_25_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram628_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram632_run box27686_25_gram632_left_eq box27686_25_gram632_right_eq box27686_25_gram633_checked box27686_25_gram636_checked

def box27686_25_gram628 : Tree 12 := .split 5 0x40313270537143717031 1 10 (129175673960916) box27686_25_gram629 box27686_25_gram632
private theorem box27686_25_gram628_checked : box27686_25_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram627_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram628_run box27686_25_gram628_left_eq box27686_25_gram628_right_eq box27686_25_gram629_checked box27686_25_gram632_checked

private def box27686_25_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram627_right.bind (run row27686Orientation.signs 6 0x632040313270607243717031))).map Grid.toRows)
private def box27686_25_gram639_run0 : Option (Grid 12) := box27686_25_gram639_run0Rows.map Grid.ofRows
private theorem box27686_25_gram639_run0_eq : (box27686_25_gram627_right.bind (run row27686Orientation.signs 6 0x632040313270607243717031)) = box27686_25_gram639_run0 := by decide +kernel

private theorem box27686_25_gram639_run : box27686_25_gram627_right.bind (run row27686Orientation.signs 6 0x632040313270607243717031) = box27686_25_gram639_run0 :=
  box27686_25_gram639_run0_eq

private def box27686_25_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram639_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram639_left : Option (Grid 12) := box27686_25_gram639_leftRows.map Grid.ofRows
private theorem box27686_25_gram639_left_eq : splitChild? row27686Orientation.signs box27686_25_gram639_run0 0 0 1 10 (129175673960916) false = box27686_25_gram639_left := by decide +kernel

private def box27686_25_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram639_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram639_right : Option (Grid 12) := box27686_25_gram639_rightRows.map Grid.ofRows
private theorem box27686_25_gram639_right_eq : splitChild? row27686Orientation.signs box27686_25_gram639_run0 0 0 1 10 (129175673960916) true = box27686_25_gram639_right := by decide +kernel

private def box27686_25_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram639_left.bind (run row27686Orientation.signs 29 0x9840321021732130321021303210849321738073985395438571847154715371a9402130321084a787a375a32173a07387a175a1a471a3712130))).map Grid.toRows)
private def box27686_25_gram640_run0 : Option (Grid 12) := box27686_25_gram640_run0Rows.map Grid.ofRows
private theorem box27686_25_gram640_run0_eq : (box27686_25_gram639_left.bind (run row27686Orientation.signs 29 0x9840321021732130321021303210849321738073985395438571847154715371a9402130321084a787a375a32173a07387a175a1a471a3712130)) = box27686_25_gram640_run0 := by decide +kernel

private theorem box27686_25_gram640_run : box27686_25_gram639_left.bind (run row27686Orientation.signs 29 0x9840321021732130321021303210849321738073985395438571847154715371a9402130321084a787a375a32173a07387a175a1a471a3712130) = box27686_25_gram640_run0 :=
  box27686_25_gram640_run0_eq

private def box27686_25_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram640_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram640_left : Option (Grid 12) := box27686_25_gram640_leftRows.map Grid.ofRows
private theorem box27686_25_gram640_left_eq : splitChild? row27686Orientation.signs box27686_25_gram640_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram640_left := by decide +kernel

private def box27686_25_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram640_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram640_right : Option (Grid 12) := box27686_25_gram640_rightRows.map Grid.ofRows
private theorem box27686_25_gram640_right_eq : splitChild? row27686Orientation.signs box27686_25_gram640_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram640_right := by decide +kernel

private def box27686_25_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram640_left.bind (run row27686Orientation.signs 32 0x409898b696a586a5a69395626352321086b996b896a392a38573a27352732173635296a184716371862198409540321061a5a67590a38493a98382735273817321738073a6536352763287a184715031a9409840321090a38493a983527381732173807350736352537140312130321087a375a352732173a0739143a371537143717031))).map Grid.toRows)
private def box27686_25_gram641_run0 : Option (Grid 12) := box27686_25_gram641_run0Rows.map Grid.ofRows
private theorem box27686_25_gram641_run0_eq : (box27686_25_gram640_left.bind (run row27686Orientation.signs 32 0x409898b696a586a5a69395626352321086b996b896a392a38573a27352732173635296a184716371862198409540321061a5a67590a38493a98382735273817321738073a6536352763287a184715031a9409840321090a38493a983527381732173807350736352537140312130321087a375a352732173a0739143a371537143717031)) = box27686_25_gram641_run0 := by decide +kernel

private def box27686_25_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram641_run0.bind (run row27686Orientation.signs 32 0x409898b696a586a5a69395626352321086b996b896a392a38573a27352732173635296a184716371862198409540321061a5a67590a38493a98382735273817321738073))).map Grid.toRows)
private def box27686_25_gram641_run32 : Option (Grid 12) := box27686_25_gram641_run32Rows.map Grid.ofRows
private theorem box27686_25_gram641_run32_eq : (box27686_25_gram641_run0.bind (run row27686Orientation.signs 32 0x409898b696a586a5a69395626352321086b996b896a392a38573a27352732173635296a184716371862198409540321061a5a67590a38493a98382735273817321738073)) = box27686_25_gram641_run32 := by decide +kernel

private def box27686_25_gram641_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram641_run32.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_25_gram641_run64 : Option (Grid 12) := box27686_25_gram641_run64Rows.map Grid.ofRows
private theorem box27686_25_gram641_run64_eq : (box27686_25_gram641_run32.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_25_gram641_run64 := by decide +kernel

private theorem box27686_25_gram641_run : box27686_25_gram640_left.bind (run row27686Orientation.signs 66 0x409898b696a586a5a69395626352321086b996b896a392a38573a27352732173635296a184716371862198409540321061a5a67590a38493a98382735273817321738073a6536352763287a184715031a9409840321090a38493a983527381732173807350736352537140312130321087a375a352732173a0739143a371537143717031) = box27686_25_gram641_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x409898b696a586a5a69395626352321086b996b896a392a38573a27352732173635296a184716371862198409540321061a5a67590a38493a98382735273817321738073a6536352763287a184715031a9409840321090a38493a983527381732173807350736352537140312130321087a375a352732173a0739143a371537143717031 box27686_25_gram641_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x409898b696a586a5a69395626352321086b996b896a392a38573a27352732173635296a184716371862198409540321061a5a67590a38493a98382735273817321738073 box27686_25_gram641_run32_eq (box27686_25_gram641_run64_eq))

def box27686_25_gram641 : Tree 12 := .close 66 0x409898b696a586a5a69395626352321086b996b896a392a38573a27352732173635296a184716371862198409540321061a5a67590a38493a98382735273817321738073a6536352763287a184715031a9409840321090a38493a983527381732173807350736352537140312130321087a375a352732173a0739143a371537143717031
private theorem box27686_25_gram641_checked : box27686_25_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram641_run (by decide +kernel)

private def box27686_25_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram640_right.bind (run row27686Orientation.signs 32 0xa9659574a693a9539753956263526371321096b892a3a27352732173763296a18621a9409840321061a5a6758493a9838273817321738073a653635284715471537140319840321087a375a390a380a38493a98352732173a0739143a37143717031))).map Grid.toRows)
private def box27686_25_gram642_run0 : Option (Grid 12) := box27686_25_gram642_run0Rows.map Grid.ofRows
private theorem box27686_25_gram642_run0_eq : (box27686_25_gram640_right.bind (run row27686Orientation.signs 32 0xa9659574a693a9539753956263526371321096b892a3a27352732173763296a18621a9409840321061a5a6758493a9838273817321738073a653635284715471537140319840321087a375a390a380a38493a98352732173a0739143a37143717031)) = box27686_25_gram642_run0 := by decide +kernel

private def box27686_25_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram642_run0.bind (run row27686Orientation.signs 17 0xa9659574a693a9539753956263526371321096b892a3a27352732173763296a18621))).map Grid.toRows)
private def box27686_25_gram642_run32 : Option (Grid 12) := box27686_25_gram642_run32Rows.map Grid.ofRows
private theorem box27686_25_gram642_run32_eq : (box27686_25_gram642_run0.bind (run row27686Orientation.signs 17 0xa9659574a693a9539753956263526371321096b892a3a27352732173763296a18621)) = box27686_25_gram642_run32 := by decide +kernel

private theorem box27686_25_gram642_run : box27686_25_gram640_right.bind (run row27686Orientation.signs 49 0xa9659574a693a9539753956263526371321096b892a3a27352732173763296a18621a9409840321061a5a6758493a9838273817321738073a653635284715471537140319840321087a375a390a380a38493a98352732173a0739143a37143717031) = box27686_25_gram642_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa9659574a693a9539753956263526371321096b892a3a27352732173763296a18621a9409840321061a5a6758493a9838273817321738073a653635284715471537140319840321087a375a390a380a38493a98352732173a0739143a37143717031 box27686_25_gram642_run0_eq (box27686_25_gram642_run32_eq)

def box27686_25_gram642 : Tree 12 := .close 49 0xa9659574a693a9539753956263526371321096b892a3a27352732173763296a18621a9409840321061a5a6758493a9838273817321738073a653635284715471537140319840321087a375a390a380a38493a98352732173a0739143a37143717031
private theorem box27686_25_gram642_checked : box27686_25_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram642_run (by decide +kernel)

def box27686_25_gram640 : Tree 12 := .split 29 0x9840321021732130321021303210849321738073985395438571847154715371a9402130321084a787a375a32173a07387a175a1a471a3712130 3 7 (-9832174715745) box27686_25_gram641 box27686_25_gram642
private theorem box27686_25_gram640_checked : box27686_25_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram639_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram640_run box27686_25_gram640_left_eq box27686_25_gram640_right_eq box27686_25_gram641_checked box27686_25_gram642_checked

private def box27686_25_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram639_right.bind (run row27686Orientation.signs 5 0x32102173537175a1a471))).map Grid.toRows)
private def box27686_25_gram643_run0 : Option (Grid 12) := box27686_25_gram643_run0Rows.map Grid.ofRows
private theorem box27686_25_gram643_run0_eq : (box27686_25_gram639_right.bind (run row27686Orientation.signs 5 0x32102173537175a1a471)) = box27686_25_gram643_run0 := by decide +kernel

private theorem box27686_25_gram643_run : box27686_25_gram639_right.bind (run row27686Orientation.signs 5 0x32102173537175a1a471) = box27686_25_gram643_run0 :=
  box27686_25_gram643_run0_eq

private def box27686_25_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram643_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram643_left : Option (Grid 12) := box27686_25_gram643_leftRows.map Grid.ofRows
private theorem box27686_25_gram643_left_eq : splitChild? row27686Orientation.signs box27686_25_gram643_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram643_left := by decide +kernel

private def box27686_25_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram643_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram643_right : Option (Grid 12) := box27686_25_gram643_rightRows.map Grid.ofRows
private theorem box27686_25_gram643_right_eq : splitChild? row27686Orientation.signs box27686_25_gram643_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram643_right := by decide +kernel

private def box27686_25_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram643_left.bind (run row27686Orientation.signs 21 0xa94090a3527321736352a940321090a352732173a94040312130321075a32173a073a371537143717031))).map Grid.toRows)
private def box27686_25_gram644_run0 : Option (Grid 12) := box27686_25_gram644_run0Rows.map Grid.ofRows
private theorem box27686_25_gram644_run0_eq : (box27686_25_gram643_left.bind (run row27686Orientation.signs 21 0xa94090a3527321736352a940321090a352732173a94040312130321075a32173a073a371537143717031)) = box27686_25_gram644_run0 := by decide +kernel

private theorem box27686_25_gram644_run : box27686_25_gram643_left.bind (run row27686Orientation.signs 21 0xa94090a3527321736352a940321090a352732173a94040312130321075a32173a073a371537143717031) = box27686_25_gram644_run0 :=
  box27686_25_gram644_run0_eq

private def box27686_25_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram644_run0 0 0 1 7 (-78169362169768) false).map Grid.toRows)
private def box27686_25_gram644_left : Option (Grid 12) := box27686_25_gram644_leftRows.map Grid.ofRows
private theorem box27686_25_gram644_left_eq : splitChild? row27686Orientation.signs box27686_25_gram644_run0 0 0 1 7 (-78169362169768) false = box27686_25_gram644_left := by decide +kernel

private def box27686_25_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram644_run0 0 0 1 7 (-78169362169768) true).map Grid.toRows)
private def box27686_25_gram644_right : Option (Grid 12) := box27686_25_gram644_rightRows.map Grid.ofRows
private theorem box27686_25_gram644_right_eq : splitChild? row27686Orientation.signs box27686_25_gram644_run0 0 0 1 7 (-78169362169768) true = box27686_25_gram644_right := by decide +kernel

private def box27686_25_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram644_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a2735273954395626352967154715371974197317621a9409140321061a575a392a390a3a27352732173a073a653765391436352763275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_25_gram645_run0 : Option (Grid 12) := box27686_25_gram645_run0Rows.map Grid.ofRows
private theorem box27686_25_gram645_run0_eq : (box27686_25_gram644_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a2735273954395626352967154715371974197317621a9409140321061a575a392a390a3a27352732173a073a653765391436352763275a1a471a3715371437170313210)) = box27686_25_gram645_run0 := by decide +kernel

private def box27686_25_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram645_run0.bind (run row27686Orientation.signs 7 0x529696a5a67592a3a693a2735273))).map Grid.toRows)
private def box27686_25_gram645_run32 : Option (Grid 12) := box27686_25_gram645_run32Rows.map Grid.ofRows
private theorem box27686_25_gram645_run32_eq : (box27686_25_gram645_run0.bind (run row27686Orientation.signs 7 0x529696a5a67592a3a693a2735273)) = box27686_25_gram645_run32 := by decide +kernel

private theorem box27686_25_gram645_run : box27686_25_gram644_left.bind (run row27686Orientation.signs 39 0x529696a5a67592a3a693a2735273954395626352967154715371974197317621a9409140321061a575a392a390a3a27352732173a073a653765391436352763275a1a471a3715371437170313210) = box27686_25_gram645_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x529696a5a67592a3a693a2735273954395626352967154715371974197317621a9409140321061a575a392a390a3a27352732173a073a653765391436352763275a1a471a3715371437170313210 box27686_25_gram645_run0_eq (box27686_25_gram645_run32_eq)

def box27686_25_gram645 : Tree 12 := .close 39 0x529696a5a67592a3a693a2735273954395626352967154715371974197317621a9409140321061a575a392a390a3a27352732173a073a653765391436352763275a1a471a3715371437170313210
private theorem box27686_25_gram645_checked : box27686_25_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram644_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram645_run (by decide +kernel)

private def box27686_25_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram644_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693954363525471a9409610321061a5957497a375a3a27352732173a073a653914390436072763275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram646_run0 : Option (Grid 12) := box27686_25_gram646_run0Rows.map Grid.ofRows
private theorem box27686_25_gram646_run0_eq : (box27686_25_gram644_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693954363525471a9409610321061a5957497a375a3a27352732173a073a653914390436072763275a1a4715471a3716371537143717031)) = box27686_25_gram646_run0 := by decide +kernel

private theorem box27686_25_gram646_run : box27686_25_gram644_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693954363525471a9409610321061a5957497a375a3a27352732173a073a653914390436072763275a1a4715471a3716371537143717031) = box27686_25_gram646_run0 :=
  box27686_25_gram646_run0_eq

def box27686_25_gram646 : Tree 12 := .close 32 0x529696a5a67592a3a693954363525471a9409610321061a5957497a375a3a27352732173a073a653914390436072763275a1a4715471a3716371537143717031
private theorem box27686_25_gram646_checked : box27686_25_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram644_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram646_run (by decide +kernel)

def box27686_25_gram644 : Tree 12 := .split 21 0xa94090a3527321736352a940321090a352732173a94040312130321075a32173a073a371537143717031 1 7 (-78169362169768) box27686_25_gram645 box27686_25_gram646
private theorem box27686_25_gram644_checked : box27686_25_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram643_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram644_run box27686_25_gram644_left_eq box27686_25_gram644_right_eq box27686_25_gram645_checked box27686_25_gram646_checked

private def box27686_25_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram643_right.bind (run row27686Orientation.signs 32 0x8493a27381732173a9409840321061a590a384932173847187a1a9409840321090a3849321738073a6537653635284714031a940321087a352732173a073a37143717031))).map Grid.toRows)
private def box27686_25_gram647_run0 : Option (Grid 12) := box27686_25_gram647_run0Rows.map Grid.ofRows
private theorem box27686_25_gram647_run0_eq : (box27686_25_gram643_right.bind (run row27686Orientation.signs 32 0x8493a27381732173a9409840321061a590a384932173847187a1a9409840321090a3849321738073a6537653635284714031a940321087a352732173a073a37143717031)) = box27686_25_gram647_run0 := by decide +kernel

private def box27686_25_gram647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram647_run0.bind (run row27686Orientation.signs 2 0x8493a273))).map Grid.toRows)
private def box27686_25_gram647_run32 : Option (Grid 12) := box27686_25_gram647_run32Rows.map Grid.ofRows
private theorem box27686_25_gram647_run32_eq : (box27686_25_gram647_run0.bind (run row27686Orientation.signs 2 0x8493a273)) = box27686_25_gram647_run32 := by decide +kernel

private theorem box27686_25_gram647_run : box27686_25_gram643_right.bind (run row27686Orientation.signs 34 0x8493a27381732173a9409840321061a590a384932173847187a1a9409840321090a3849321738073a6537653635284714031a940321087a352732173a073a37143717031) = box27686_25_gram647_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8493a27381732173a9409840321061a590a384932173847187a1a9409840321090a3849321738073a6537653635284714031a940321087a352732173a073a37143717031 box27686_25_gram647_run0_eq (box27686_25_gram647_run32_eq)

private def box27686_25_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram647_run32 0 0 1 7 (-78169362169768) false).map Grid.toRows)
private def box27686_25_gram647_left : Option (Grid 12) := box27686_25_gram647_leftRows.map Grid.ofRows
private theorem box27686_25_gram647_left_eq : splitChild? row27686Orientation.signs box27686_25_gram647_run32 0 0 1 7 (-78169362169768) false = box27686_25_gram647_left := by decide +kernel

private def box27686_25_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram647_run32 0 0 1 7 (-78169362169768) true).map Grid.toRows)
private def box27686_25_gram647_right : Option (Grid 12) := box27686_25_gram647_rightRows.map Grid.ofRows
private theorem box27686_25_gram647_right_eq : splitChild? row27686Orientation.signs box27686_25_gram647_run32 0 0 1 7 (-78169362169768) true = box27686_25_gram647_right := by decide +kernel

private def box27686_25_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram647_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a983987352739543956263529671547153719731762192a0a94098409740321061a575a392a390a3a983a27352732173a073807376539143763275a1a4718471a371537143717031a6213210))).map Grid.toRows)
private def box27686_25_gram648_run0 : Option (Grid 12) := box27686_25_gram648_run0Rows.map Grid.ofRows
private theorem box27686_25_gram648_run0_eq : (box27686_25_gram647_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a983987352739543956263529671547153719731762192a0a94098409740321061a575a392a390a3a983a27352732173a073807376539143763275a1a4718471a371537143717031a6213210)) = box27686_25_gram648_run0 := by decide +kernel

private def box27686_25_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram648_run0.bind (run row27686Orientation.signs 10 0x529696a592a3a693a98398735273954395626352))).map Grid.toRows)
private def box27686_25_gram648_run32 : Option (Grid 12) := box27686_25_gram648_run32Rows.map Grid.ofRows
private theorem box27686_25_gram648_run32_eq : (box27686_25_gram648_run0.bind (run row27686Orientation.signs 10 0x529696a592a3a693a98398735273954395626352)) = box27686_25_gram648_run32 := by decide +kernel

private theorem box27686_25_gram648_run : box27686_25_gram647_left.bind (run row27686Orientation.signs 42 0x529696a592a3a693a983987352739543956263529671547153719731762192a0a94098409740321061a575a392a390a3a983a27352732173a073807376539143763275a1a4718471a371537143717031a6213210) = box27686_25_gram648_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x529696a592a3a693a983987352739543956263529671547153719731762192a0a94098409740321061a575a392a390a3a983a27352732173a073807376539143763275a1a4718471a371537143717031a6213210 box27686_25_gram648_run0_eq (box27686_25_gram648_run32_eq)

def box27686_25_gram648 : Tree 12 := .close 42 0x529696a592a3a693a983987352739543956263529671547153719731762192a0a94098409740321061a575a392a390a3a983a27352732173a073807376539143763275a1a4718471a371537143717031a6213210
private theorem box27686_25_gram648_checked : box27686_25_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram647_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram648_run (by decide +kernel)

private def box27686_25_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram647_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a27352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210))).map Grid.toRows)
private def box27686_25_gram649_run0 : Option (Grid 12) := box27686_25_gram649_run0Rows.map Grid.ofRows
private theorem box27686_25_gram649_run0_eq : (box27686_25_gram647_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a27352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210)) = box27686_25_gram649_run0 := by decide +kernel

private def box27686_25_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram649_run0.bind (run row27686Orientation.signs 8 0x529696a592a3a693a273527395439562))).map Grid.toRows)
private def box27686_25_gram649_run32 : Option (Grid 12) := box27686_25_gram649_run32Rows.map Grid.ofRows
private theorem box27686_25_gram649_run32_eq : (box27686_25_gram649_run0.bind (run row27686Orientation.signs 8 0x529696a592a3a693a273527395439562)) = box27686_25_gram649_run32 := by decide +kernel

private theorem box27686_25_gram649_run : box27686_25_gram647_right.bind (run row27686Orientation.signs 40 0x529696a592a3a693a27352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210) = box27686_25_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x529696a592a3a693a27352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210 box27686_25_gram649_run0_eq (box27686_25_gram649_run32_eq)

def box27686_25_gram649 : Tree 12 := .close 40 0x529696a592a3a693a27352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210
private theorem box27686_25_gram649_checked : box27686_25_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram649_run (by decide +kernel)

def box27686_25_gram647 : Tree 12 := .split 34 0x8493a27381732173a9409840321061a590a384932173847187a1a9409840321090a3849321738073a6537653635284714031a940321087a352732173a073a37143717031 1 7 (-78169362169768) box27686_25_gram648 box27686_25_gram649
private theorem box27686_25_gram647_checked : box27686_25_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram647_run box27686_25_gram647_left_eq box27686_25_gram647_right_eq box27686_25_gram648_checked box27686_25_gram649_checked

def box27686_25_gram643 : Tree 12 := .split 5 0x32102173537175a1a471 3 7 (-9832174715745) box27686_25_gram644 box27686_25_gram647
private theorem box27686_25_gram643_checked : box27686_25_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram639_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram643_run box27686_25_gram643_left_eq box27686_25_gram643_right_eq box27686_25_gram644_checked box27686_25_gram647_checked

def box27686_25_gram639 : Tree 12 := .split 6 0x632040313270607243717031 1 10 (129175673960916) box27686_25_gram640 box27686_25_gram643
private theorem box27686_25_gram639_checked : box27686_25_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram627_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram639_run box27686_25_gram639_left_eq box27686_25_gram639_right_eq box27686_25_gram640_checked box27686_25_gram643_checked

def box27686_25_gram627 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram628 box27686_25_gram639
theorem box27686_25_gram627_checked : box27686_25_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram603_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram627_run box27686_25_gram627_left_eq box27686_25_gram627_right_eq box27686_25_gram628_checked box27686_25_gram639_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
