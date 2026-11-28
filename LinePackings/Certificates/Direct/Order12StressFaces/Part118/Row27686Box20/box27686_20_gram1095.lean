module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1079_right.bind (run row27686Orientation.signs 3 0x547176517031))).map Grid.toRows)
private def box27686_20_gram1095_run0 : Option (Grid 12) := box27686_20_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1095_run0_eq : (box27686_20_gram1079_right.bind (run row27686Orientation.signs 3 0x547176517031)) = box27686_20_gram1095_run0 := by decide +kernel

private theorem box27686_20_gram1095_run : box27686_20_gram1079_right.bind (run row27686Orientation.signs 3 0x547176517031) = box27686_20_gram1095_run0 :=
  box27686_20_gram1095_run0_eq

private def box27686_20_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1095_run0 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram1095_left : Option (Grid 12) := box27686_20_gram1095_leftRows.map Grid.ofRows
private theorem box27686_20_gram1095_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1095_run0 0 0 1 10 (104582511931712) false = box27686_20_gram1095_left := by decide +kernel

private def box27686_20_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1095_run0 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram1095_right : Option (Grid 12) := box27686_20_gram1095_rightRows.map Grid.ofRows
private theorem box27686_20_gram1095_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1095_run0 0 0 1 10 (104582511931712) true = box27686_20_gram1095_right := by decide +kernel

private def box27686_20_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1095_left.bind (run row27686Orientation.signs 4 0x547175a154a1a471))).map Grid.toRows)
private def box27686_20_gram1096_run0 : Option (Grid 12) := box27686_20_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1096_run0_eq : (box27686_20_gram1095_left.bind (run row27686Orientation.signs 4 0x547175a154a1a471)) = box27686_20_gram1096_run0 := by decide +kernel

private theorem box27686_20_gram1096_run : box27686_20_gram1095_left.bind (run row27686Orientation.signs 4 0x547175a154a1a471) = box27686_20_gram1096_run0 :=
  box27686_20_gram1096_run0_eq

private def box27686_20_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1096_run0 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram1096_left : Option (Grid 12) := box27686_20_gram1096_leftRows.map Grid.ofRows
private theorem box27686_20_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1096_run0 0 0 3 7 (94807086472966) false = box27686_20_gram1096_left := by decide +kernel

private def box27686_20_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1096_run0 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram1096_right : Option (Grid 12) := box27686_20_gram1096_rightRows.map Grid.ofRows
private theorem box27686_20_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1096_run0 0 0 3 7 (94807086472966) true = box27686_20_gram1096_right := by decide +kernel

private def box27686_20_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1096_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175978386717621984096b88675617585738173807387a184a18671762184a08490983061a581738073a6537653635287a19541527381732173914387a1405150313270632043a787a3a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_20_gram1097_run0 : Option (Grid 12) := box27686_20_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1097_run0_eq : (box27686_20_gram1096_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175978386717621984096b88675617585738173807387a184a18671762184a08490983061a581738073a6537653635287a19541527381732173914387a1405150313270632043a787a3a0735073a0726072a371537170313270)) = box27686_20_gram1097_run0 := by decide +kernel

private def box27686_20_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1097_run0.bind (run row27686Orientation.signs 20 0x70627681608186b996b898b696756175978386717621984096b88675617585738173807387a184a1))).map Grid.toRows)
private def box27686_20_gram1097_run32 : Option (Grid 12) := box27686_20_gram1097_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1097_run32_eq : (box27686_20_gram1097_run0.bind (run row27686Orientation.signs 20 0x70627681608186b996b898b696756175978386717621984096b88675617585738173807387a184a1)) = box27686_20_gram1097_run32 := by decide +kernel

private theorem box27686_20_gram1097_run : box27686_20_gram1096_left.bind (run row27686Orientation.signs 52 0x70627681608186b996b898b696756175978386717621984096b88675617585738173807387a184a18671762184a08490983061a581738073a6537653635287a19541527381732173914387a1405150313270632043a787a3a0735073a0726072a371537170313270) = box27686_20_gram1097_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x70627681608186b996b898b696756175978386717621984096b88675617585738173807387a184a18671762184a08490983061a581738073a6537653635287a19541527381732173914387a1405150313270632043a787a3a0735073a0726072a371537170313270 box27686_20_gram1097_run0_eq (box27686_20_gram1097_run32_eq)

def box27686_20_gram1097 : Tree 12 := .close 52 0x70627681608186b996b898b696756175978386717621984096b88675617585738173807387a184a18671762184a08490983061a581738073a6537653635287a19541527381732173914387a1405150313270632043a787a3a0735073a0726072a371537170313270
private theorem box27686_20_gram1097_checked : box27686_20_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1096_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1097_run (by decide +kernel)

private def box27686_20_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1096_right.bind (run row27686Orientation.signs 12 0x6320a2735273817387a14051503132705073607253717031))).map Grid.toRows)
private def box27686_20_gram1098_run0 : Option (Grid 12) := box27686_20_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1098_run0_eq : (box27686_20_gram1096_right.bind (run row27686Orientation.signs 12 0x6320a2735273817387a14051503132705073607253717031)) = box27686_20_gram1098_run0 := by decide +kernel

private theorem box27686_20_gram1098_run : box27686_20_gram1096_right.bind (run row27686Orientation.signs 12 0x6320a2735273817387a14051503132705073607253717031) = box27686_20_gram1098_run0 :=
  box27686_20_gram1098_run0_eq

private def box27686_20_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1098_run0 0 0 1 7 (-30132632654784) false).map Grid.toRows)
private def box27686_20_gram1098_left : Option (Grid 12) := box27686_20_gram1098_leftRows.map Grid.ofRows
private theorem box27686_20_gram1098_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1098_run0 0 0 1 7 (-30132632654784) false = box27686_20_gram1098_left := by decide +kernel

private def box27686_20_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1098_run0 0 0 1 7 (-30132632654784) true).map Grid.toRows)
private def box27686_20_gram1098_right : Option (Grid 12) := box27686_20_gram1098_rightRows.map Grid.ofRows
private theorem box27686_20_gram1098_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1098_run0 0 0 1 7 (-30132632654784) true = box27686_20_gram1098_right := by decide +kernel

private def box27686_20_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1098_left.bind (run row27686Orientation.signs 32 0x649096806480861086b996b864a596758675617598439543a6718671647154715371437140519541762184a021a08490983043a761a58573a2732173a0738073a6537653a0726072635287a175a1a4715471a371537197317031))).map Grid.toRows)
private def box27686_20_gram1099_run0 : Option (Grid 12) := box27686_20_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1099_run0_eq : (box27686_20_gram1098_left.bind (run row27686Orientation.signs 32 0x649096806480861086b996b864a596758675617598439543a6718671647154715371437140519541762184a021a08490983043a761a58573a2732173a0738073a6537653a0726072635287a175a1a4715471a371537197317031)) = box27686_20_gram1099_run0 := by decide +kernel

private def box27686_20_gram1099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1099_run0.bind (run row27686Orientation.signs 13 0x649096806480861086b996b864a596758675617598439543a671))).map Grid.toRows)
private def box27686_20_gram1099_run32 : Option (Grid 12) := box27686_20_gram1099_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1099_run32_eq : (box27686_20_gram1099_run0.bind (run row27686Orientation.signs 13 0x649096806480861086b996b864a596758675617598439543a671)) = box27686_20_gram1099_run32 := by decide +kernel

private theorem box27686_20_gram1099_run : box27686_20_gram1098_left.bind (run row27686Orientation.signs 45 0x649096806480861086b996b864a596758675617598439543a6718671647154715371437140519541762184a021a08490983043a761a58573a2732173a0738073a6537653a0726072635287a175a1a4715471a371537197317031) = box27686_20_gram1099_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x649096806480861086b996b864a596758675617598439543a6718671647154715371437140519541762184a021a08490983043a761a58573a2732173a0738073a6537653a0726072635287a175a1a4715471a371537197317031 box27686_20_gram1099_run0_eq (box27686_20_gram1099_run32_eq)

def box27686_20_gram1099 : Tree 12 := .close 45 0x649096806480861086b996b864a596758675617598439543a6718671647154715371437140519541762184a021a08490983043a761a58573a2732173a0738073a6537653a0726072635287a175a1a4715471a371537197317031
private theorem box27686_20_gram1099_checked : box27686_20_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1098_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1099_run (by decide +kernel)

private def box27686_20_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1098_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978395417621984096b821a786a561a58573a27321738073a6539143635287a1547153714051503198a084a03270a94043a787a352738173a0738073a07287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_20_gram1100_run0 : Option (Grid 12) := box27686_20_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1100_run0_eq : (box27686_20_gram1098_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978395417621984096b821a786a561a58573a27321738073a6539143635287a1547153714051503198a084a03270a94043a787a352738173a0738073a07287a175a1a4715471a371537143717031)) = box27686_20_gram1100_run0 := by decide +kernel

private def box27686_20_gram1100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1100_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967586756375978395417621984096b821a786a5))).map Grid.toRows)
private def box27686_20_gram1100_run32 : Option (Grid 12) := box27686_20_gram1100_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1100_run32_eq : (box27686_20_gram1100_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967586756375978395417621984096b821a786a5)) = box27686_20_gram1100_run32 := by decide +kernel

private theorem box27686_20_gram1100_run : box27686_20_gram1098_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b6967586756375978395417621984096b821a786a561a58573a27321738073a6539143635287a1547153714051503198a084a03270a94043a787a352738173a0738073a07287a175a1a4715471a371537143717031) = box27686_20_gram1100_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967586756375978395417621984096b821a786a561a58573a27321738073a6539143635287a1547153714051503198a084a03270a94043a787a352738173a0738073a07287a175a1a4715471a371537143717031 box27686_20_gram1100_run0_eq (box27686_20_gram1100_run32_eq)

def box27686_20_gram1100 : Tree 12 := .close 46 0x63b996b8b39898b6967586756375978395417621984096b821a786a561a58573a27321738073a6539143635287a1547153714051503198a084a03270a94043a787a352738173a0738073a07287a175a1a4715471a371537143717031
private theorem box27686_20_gram1100_checked : box27686_20_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1098_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1100_run (by decide +kernel)

def box27686_20_gram1098 : Tree 12 := .split 12 0x6320a2735273817387a14051503132705073607253717031 1 7 (-30132632654784) box27686_20_gram1099 box27686_20_gram1100
private theorem box27686_20_gram1098_checked : box27686_20_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1096_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1098_run box27686_20_gram1098_left_eq box27686_20_gram1098_right_eq box27686_20_gram1099_checked box27686_20_gram1100_checked

def box27686_20_gram1096 : Tree 12 := .split 4 0x547175a154a1a471 3 7 (94807086472966) box27686_20_gram1097 box27686_20_gram1098
private theorem box27686_20_gram1096_checked : box27686_20_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1095_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1096_run box27686_20_gram1096_left_eq box27686_20_gram1096_right_eq box27686_20_gram1097_checked box27686_20_gram1098_checked

private def box27686_20_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1095_right.bind (run row27686Orientation.signs 6 0x84714051507375a154a1a471))).map Grid.toRows)
private def box27686_20_gram1101_run0 : Option (Grid 12) := box27686_20_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1101_run0_eq : (box27686_20_gram1095_right.bind (run row27686Orientation.signs 6 0x84714051507375a154a1a471)) = box27686_20_gram1101_run0 := by decide +kernel

private theorem box27686_20_gram1101_run : box27686_20_gram1095_right.bind (run row27686Orientation.signs 6 0x84714051507375a154a1a471) = box27686_20_gram1101_run0 :=
  box27686_20_gram1101_run0_eq

private def box27686_20_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1101_run0 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram1101_left : Option (Grid 12) := box27686_20_gram1101_leftRows.map Grid.ofRows
private theorem box27686_20_gram1101_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1101_run0 0 0 3 7 (94807086472966) false = box27686_20_gram1101_left := by decide +kernel

private def box27686_20_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1101_run0 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram1101_right : Option (Grid 12) := box27686_20_gram1101_rightRows.map Grid.ofRows
private theorem box27686_20_gram1101_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1101_run0 0 0 3 7 (94807086472966) true = box27686_20_gram1101_right := by decide +kernel

private def box27686_20_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1101_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984096b88675617585418621762184a0984061a5817380739753765387a140519541a62184a021a761a58573a2738273817321738073a6539143635287a150a14051503132709740632043a787a35273a073a0726072a371537170313270))).map Grid.toRows)
private def box27686_20_gram1102_run0 : Option (Grid 12) := box27686_20_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1102_run0_eq : (box27686_20_gram1101_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984096b88675617585418621762184a0984061a5817380739753765387a140519541a62184a021a761a58573a2738273817321738073a6539143635287a150a14051503132709740632043a787a35273a073a0726072a371537170313270)) = box27686_20_gram1102_run0 := by decide +kernel

private def box27686_20_gram1102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1102_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967586717621984096b88675617585418621762184a0984061a5817380739753765387a1))).map Grid.toRows)
private def box27686_20_gram1102_run32 : Option (Grid 12) := box27686_20_gram1102_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1102_run32_eq : (box27686_20_gram1102_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967586717621984096b88675617585418621762184a0984061a5817380739753765387a1)) = box27686_20_gram1102_run32 := by decide +kernel

private theorem box27686_20_gram1102_run : box27686_20_gram1101_left.bind (run row27686Orientation.signs 53 0x86b996b898b6967586717621984096b88675617585418621762184a0984061a5817380739753765387a140519541a62184a021a761a58573a2738273817321738073a6539143635287a150a14051503132709740632043a787a35273a073a0726072a371537170313270) = box27686_20_gram1102_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b6967586717621984096b88675617585418621762184a0984061a5817380739753765387a140519541a62184a021a761a58573a2738273817321738073a6539143635287a150a14051503132709740632043a787a35273a073a0726072a371537170313270 box27686_20_gram1102_run0_eq (box27686_20_gram1102_run32_eq)

def box27686_20_gram1102 : Tree 12 := .close 53 0x86b996b898b6967586717621984096b88675617585418621762184a0984061a5817380739753765387a140519541a62184a021a761a58573a2738273817321738073a6539143635287a150a14051503132709740632043a787a35273a073a0726072a371537170313270
private theorem box27686_20_gram1102_checked : box27686_20_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1101_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1102_run (by decide +kernel)

private def box27686_20_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1101_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867176219840213096b8867561758573817387a186718541762184a0984021a761a5a65376536352405184a032a021306320a27352738073975350a140519541327032a787a3a07350739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1103_run0 : Option (Grid 12) := box27686_20_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1103_run0_eq : (box27686_20_gram1101_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867176219840213096b8867561758573817387a186718541762184a0984021a761a5a65376536352405184a032a021306320a27352738073975350a140519541327032a787a3a07350739143a0726072a371537143717031)) = box27686_20_gram1103_run0 := by decide +kernel

private def box27686_20_gram1103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1103_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b696756375867176219840213096b8867561758573817387a186718541))).map Grid.toRows)
private def box27686_20_gram1103_run32 : Option (Grid 12) := box27686_20_gram1103_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1103_run32_eq : (box27686_20_gram1103_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b696756375867176219840213096b8867561758573817387a186718541)) = box27686_20_gram1103_run32 := by decide +kernel

private theorem box27686_20_gram1103_run : box27686_20_gram1101_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b696756375867176219840213096b8867561758573817387a186718541762184a0984021a761a5a65376536352405184a032a021306320a27352738073975350a140519541327032a787a3a07350739143a0726072a371537143717031) = box27686_20_gram1103_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b696756375867176219840213096b8867561758573817387a186718541762184a0984021a761a5a65376536352405184a032a021306320a27352738073975350a140519541327032a787a3a07350739143a0726072a371537143717031 box27686_20_gram1103_run0_eq (box27686_20_gram1103_run32_eq)

def box27686_20_gram1103 : Tree 12 := .close 50 0x63b996b8b39898b696756375867176219840213096b8867561758573817387a186718541762184a0984021a761a5a65376536352405184a032a021306320a27352738073975350a140519541327032a787a3a07350739143a0726072a371537143717031
private theorem box27686_20_gram1103_checked : box27686_20_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1101_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1103_run (by decide +kernel)

def box27686_20_gram1101 : Tree 12 := .split 6 0x84714051507375a154a1a471 3 7 (94807086472966) box27686_20_gram1102 box27686_20_gram1103
private theorem box27686_20_gram1101_checked : box27686_20_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1095_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1101_run box27686_20_gram1101_left_eq box27686_20_gram1101_right_eq box27686_20_gram1102_checked box27686_20_gram1103_checked

def box27686_20_gram1095 : Tree 12 := .split 3 0x547176517031 1 10 (104582511931712) box27686_20_gram1096 box27686_20_gram1101
theorem box27686_20_gram1095_checked : box27686_20_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1079_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1095_run box27686_20_gram1095_left_eq box27686_20_gram1095_right_eq box27686_20_gram1096_checked box27686_20_gram1101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
