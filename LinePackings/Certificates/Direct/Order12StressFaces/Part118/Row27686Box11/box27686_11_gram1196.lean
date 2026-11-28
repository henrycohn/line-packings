module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1134_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_11_gram1196_run0 : Option (Grid 12) := box27686_11_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1196_run0_eq : (box27686_11_gram1134_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_11_gram1196_run0 := by decide +kernel

private theorem box27686_11_gram1196_run : box27686_11_gram1134_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_11_gram1196_run0 :=
  box27686_11_gram1196_run0_eq

private def box27686_11_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1196_run0 0 0 1 7 (-87058485720075) false).map Grid.toRows)
private def box27686_11_gram1196_left : Option (Grid 12) := box27686_11_gram1196_leftRows.map Grid.ofRows
private theorem box27686_11_gram1196_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1196_run0 0 0 1 7 (-87058485720075) false = box27686_11_gram1196_left := by decide +kernel

private def box27686_11_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1196_run0 0 0 1 7 (-87058485720075) true).map Grid.toRows)
private def box27686_11_gram1196_right : Option (Grid 12) := box27686_11_gram1196_rightRows.map Grid.ofRows
private theorem box27686_11_gram1196_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1196_run0 0 0 1 7 (-87058485720075) true = box27686_11_gram1196_right := by decide +kernel

private def box27686_11_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1196_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531))).map Grid.toRows)
private def box27686_11_gram1197_run0 : Option (Grid 12) := box27686_11_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1197_run0_eq : (box27686_11_gram1196_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531)) = box27686_11_gram1197_run0 := by decide +kernel

private theorem box27686_11_gram1197_run : box27686_11_gram1196_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531) = box27686_11_gram1197_run0 :=
  box27686_11_gram1197_run0_eq

def box27686_11_gram1197 : Tree 12 := .close 4 0x71a5a17571327531
private theorem box27686_11_gram1197_checked : box27686_11_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1196_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1197_run (by decide +kernel)

private theorem box27686_11_gram1198_run : box27686_11_gram1196_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1196_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1196_right

private def box27686_11_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1196_right 0 0 3 7 (157973268202217) false).map Grid.toRows)
private def box27686_11_gram1198_left : Option (Grid 12) := box27686_11_gram1198_leftRows.map Grid.ofRows
private theorem box27686_11_gram1198_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1196_right 0 0 3 7 (157973268202217) false = box27686_11_gram1198_left := by decide +kernel

private def box27686_11_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1196_right 0 0 3 7 (157973268202217) true).map Grid.toRows)
private def box27686_11_gram1198_right : Option (Grid 12) := box27686_11_gram1198_rightRows.map Grid.ofRows
private theorem box27686_11_gram1198_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1196_right 0 0 3 7 (157973268202217) true = box27686_11_gram1198_right := by decide +kernel

private theorem box27686_11_gram1199_run : box27686_11_gram1198_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1198_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1198_left

private def box27686_11_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1198_left 0 0 1 10 (159384271114961) false).map Grid.toRows)
private def box27686_11_gram1199_left : Option (Grid 12) := box27686_11_gram1199_leftRows.map Grid.ofRows
private theorem box27686_11_gram1199_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1198_left 0 0 1 10 (159384271114961) false = box27686_11_gram1199_left := by decide +kernel

private def box27686_11_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1198_left 0 0 1 10 (159384271114961) true).map Grid.toRows)
private def box27686_11_gram1199_right : Option (Grid 12) := box27686_11_gram1199_rightRows.map Grid.ofRows
private theorem box27686_11_gram1199_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1198_left 0 0 1 10 (159384271114961) true = box27686_11_gram1199_right := by decide +kernel

private def box27686_11_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1199_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_11_gram1200_run0 : Option (Grid 12) := box27686_11_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1200_run0_eq : (box27686_11_gram1199_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_11_gram1200_run0 := by decide +kernel

private theorem box27686_11_gram1200_run : box27686_11_gram1199_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_11_gram1200_run0 :=
  box27686_11_gram1200_run0_eq

private def box27686_11_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1200_run0 0 0 1 7 (-53291037219796) false).map Grid.toRows)
private def box27686_11_gram1200_left : Option (Grid 12) := box27686_11_gram1200_leftRows.map Grid.ofRows
private theorem box27686_11_gram1200_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1200_run0 0 0 1 7 (-53291037219796) false = box27686_11_gram1200_left := by decide +kernel

private def box27686_11_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1200_run0 0 0 1 7 (-53291037219796) true).map Grid.toRows)
private def box27686_11_gram1200_right : Option (Grid 12) := box27686_11_gram1200_rightRows.map Grid.ofRows
private theorem box27686_11_gram1200_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1200_run0 0 0 1 7 (-53291037219796) true = box27686_11_gram1200_right := by decide +kernel

private def box27686_11_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1200_left.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531))).map Grid.toRows)
private def box27686_11_gram1201_run0 : Option (Grid 12) := box27686_11_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1201_run0_eq : (box27686_11_gram1200_left.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531)) = box27686_11_gram1201_run0 := by decide +kernel

private theorem box27686_11_gram1201_run : box27686_11_gram1200_left.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531) = box27686_11_gram1201_run0 :=
  box27686_11_gram1201_run0_eq

def box27686_11_gram1201 : Tree 12 := .close 7 0xa751753171a575a1753171a57531
private theorem box27686_11_gram1201_checked : box27686_11_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1200_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1201_run (by decide +kernel)

private theorem box27686_11_gram1202_run : box27686_11_gram1200_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1200_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1200_right

private def box27686_11_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1200_right 0 0 3 7 (133957653013271) false).map Grid.toRows)
private def box27686_11_gram1202_left : Option (Grid 12) := box27686_11_gram1202_leftRows.map Grid.ofRows
private theorem box27686_11_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1200_right 0 0 3 7 (133957653013271) false = box27686_11_gram1202_left := by decide +kernel

private def box27686_11_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1200_right 0 0 3 7 (133957653013271) true).map Grid.toRows)
private def box27686_11_gram1202_right : Option (Grid 12) := box27686_11_gram1202_rightRows.map Grid.ofRows
private theorem box27686_11_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1200_right 0 0 3 7 (133957653013271) true = box27686_11_gram1202_right := by decide +kernel

private def box27686_11_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1202_left.bind (run row27686Orientation.signs 4 0x3210213032a7a371))).map Grid.toRows)
private def box27686_11_gram1203_run0 : Option (Grid 12) := box27686_11_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1203_run0_eq : (box27686_11_gram1202_left.bind (run row27686Orientation.signs 4 0x3210213032a7a371)) = box27686_11_gram1203_run0 := by decide +kernel

private theorem box27686_11_gram1203_run : box27686_11_gram1202_left.bind (run row27686Orientation.signs 4 0x3210213032a7a371) = box27686_11_gram1203_run0 :=
  box27686_11_gram1203_run0_eq

private def box27686_11_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1203_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram1203_left : Option (Grid 12) := box27686_11_gram1203_leftRows.map Grid.ofRows
private theorem box27686_11_gram1203_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1203_run0 0 0 1 10 (136074157382387) false = box27686_11_gram1203_left := by decide +kernel

private def box27686_11_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1203_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram1203_right : Option (Grid 12) := box27686_11_gram1203_rightRows.map Grid.ofRows
private theorem box27686_11_gram1203_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1203_run0 0 0 1 10 (136074157382387) true = box27686_11_gram1203_right := by decide +kernel

private theorem box27686_11_gram1204_run : box27686_11_gram1203_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1203_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1203_left

private def box27686_11_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1203_left 0 0 1 7 (-36407312969656) false).map Grid.toRows)
private def box27686_11_gram1204_left : Option (Grid 12) := box27686_11_gram1204_leftRows.map Grid.ofRows
private theorem box27686_11_gram1204_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1203_left 0 0 1 7 (-36407312969656) false = box27686_11_gram1204_left := by decide +kernel

private def box27686_11_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1203_left 0 0 1 7 (-36407312969656) true).map Grid.toRows)
private def box27686_11_gram1204_right : Option (Grid 12) := box27686_11_gram1204_rightRows.map Grid.ofRows
private theorem box27686_11_gram1204_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1203_left 0 0 1 7 (-36407312969656) true = box27686_11_gram1204_right := by decide +kernel

private def box27686_11_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1204_left.bind (run row27686Orientation.signs 22 0x32102130a0514051503132709230607254715371a27170515431213032a7a273507375a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1205_run0 : Option (Grid 12) := box27686_11_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1205_run0_eq : (box27686_11_gram1204_left.bind (run row27686Orientation.signs 22 0x32102130a0514051503132709230607254715371a27170515431213032a7a273507375a1a471a37143717031)) = box27686_11_gram1205_run0 := by decide +kernel

private theorem box27686_11_gram1205_run : box27686_11_gram1204_left.bind (run row27686Orientation.signs 22 0x32102130a0514051503132709230607254715371a27170515431213032a7a273507375a1a471a37143717031) = box27686_11_gram1205_run0 :=
  box27686_11_gram1205_run0_eq

private def box27686_11_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1205_run0 0 0 3 7 (121949845418798) false).map Grid.toRows)
private def box27686_11_gram1205_left : Option (Grid 12) := box27686_11_gram1205_leftRows.map Grid.ofRows
private theorem box27686_11_gram1205_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1205_run0 0 0 3 7 (121949845418798) false = box27686_11_gram1205_left := by decide +kernel

private def box27686_11_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1205_run0 0 0 3 7 (121949845418798) true).map Grid.toRows)
private def box27686_11_gram1205_right : Option (Grid 12) := box27686_11_gram1205_rightRows.map Grid.ofRows
private theorem box27686_11_gram1205_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1205_run0 0 0 3 7 (121949845418798) true = box27686_11_gram1205_right := by decide +kernel

private def box27686_11_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1205_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_11_gram1206_run0 : Option (Grid 12) := box27686_11_gram1206_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1206_run0_eq : (box27686_11_gram1205_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_11_gram1206_run0 := by decide +kernel

private theorem box27686_11_gram1206_run : box27686_11_gram1205_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_11_gram1206_run0 :=
  box27686_11_gram1206_run0_eq

private def box27686_11_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1206_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1206_left : Option (Grid 12) := box27686_11_gram1206_leftRows.map Grid.ofRows
private theorem box27686_11_gram1206_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1206_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1206_left := by decide +kernel

private def box27686_11_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1206_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1206_right : Option (Grid 12) := box27686_11_gram1206_rightRows.map Grid.ofRows
private theorem box27686_11_gram1206_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1206_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1206_right := by decide +kernel

private def box27686_11_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1206_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586217621984061a576929672a62192a08490a980984061a5a621615252a19571a271923184a082a0849021309753a051954150313270a94052738073914387a1547153717051403143a787a376a275a1a471a371a271a051))).map Grid.toRows)
private def box27686_11_gram1207_run0 : Option (Grid 12) := box27686_11_gram1207_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1207_run0_eq : (box27686_11_gram1206_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586217621984061a576929672a62192a08490a980984061a5a621615252a19571a271923184a082a0849021309753a051954150313270a94052738073914387a1547153717051403143a787a376a275a1a471a371a271a051)) = box27686_11_gram1207_run0 := by decide +kernel

private def box27686_11_gram1207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1207_run0.bind (run row27686Orientation.signs 16 0x86b996b898b6967586217621984061a576929672a62192a08490a980984061a5))).map Grid.toRows)
private def box27686_11_gram1207_run32 : Option (Grid 12) := box27686_11_gram1207_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1207_run32_eq : (box27686_11_gram1207_run0.bind (run row27686Orientation.signs 16 0x86b996b898b6967586217621984061a576929672a62192a08490a980984061a5)) = box27686_11_gram1207_run32 := by decide +kernel

private theorem box27686_11_gram1207_run : box27686_11_gram1206_left.bind (run row27686Orientation.signs 48 0x86b996b898b6967586217621984061a576929672a62192a08490a980984061a5a621615252a19571a271923184a082a0849021309753a051954150313270a94052738073914387a1547153717051403143a787a376a275a1a471a371a271a051) = box27686_11_gram1207_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b6967586217621984061a576929672a62192a08490a980984061a5a621615252a19571a271923184a082a0849021309753a051954150313270a94052738073914387a1547153717051403143a787a376a275a1a471a371a271a051 box27686_11_gram1207_run0_eq (box27686_11_gram1207_run32_eq)

def box27686_11_gram1207 : Tree 12 := .close 48 0x86b996b898b6967586217621984061a576929672a62192a08490a980984061a5a621615252a19571a271923184a082a0849021309753a051954150313270a94052738073914387a1547153717051403143a787a376a275a1a471a371a271a051
private theorem box27686_11_gram1207_checked : box27686_11_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1206_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1207_run (by decide +kernel)

private def box27686_11_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1206_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_11_gram1208_run0 : Option (Grid 12) := box27686_11_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1208_run0_eq : (box27686_11_gram1206_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_11_gram1208_run0 := by decide +kernel

private theorem box27686_11_gram1208_run : box27686_11_gram1206_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_11_gram1208_run0 :=
  box27686_11_gram1208_run0_eq

def box27686_11_gram1208 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_11_gram1208_checked : box27686_11_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1206_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1208_run (by decide +kernel)

def box27686_11_gram1206 : Tree 12 := .split 5 0x2130327032a7a3717031 1 10 (124419100516100) box27686_11_gram1207 box27686_11_gram1208
private theorem box27686_11_gram1206_checked : box27686_11_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1205_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1206_run box27686_11_gram1206_left_eq box27686_11_gram1206_right_eq box27686_11_gram1207_checked box27686_11_gram1208_checked

private def box27686_11_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1205_right.bind (run row27686Orientation.signs 32 0x98b686a5967598a3a9838573a382a372a671a27187618261762182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021307620321043a7a073a37261529571a27152714051543152315031602184a0849032708230213084a732a7a07380739143a372a3715371437132719731873175317031))).map Grid.toRows)
private def box27686_11_gram1209_run0 : Option (Grid 12) := box27686_11_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1209_run0_eq : (box27686_11_gram1205_right.bind (run row27686Orientation.signs 32 0x98b686a5967598a3a9838573a382a372a671a27187618261762182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021307620321043a7a073a37261529571a27152714051543152315031602184a0849032708230213084a732a7a07380739143a372a3715371437132719731873175317031)) = box27686_11_gram1209_run0 := by decide +kernel

private def box27686_11_gram1209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1209_run0.bind (run row27686Orientation.signs 32 0x98b686a5967598a3a9838573a382a372a671a27187618261762182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021307620))).map Grid.toRows)
private def box27686_11_gram1209_run32 : Option (Grid 12) := box27686_11_gram1209_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1209_run32_eq : (box27686_11_gram1209_run0.bind (run row27686Orientation.signs 32 0x98b686a5967598a3a9838573a382a372a671a27187618261762182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021307620)) = box27686_11_gram1209_run32 := by decide +kernel

private def box27686_11_gram1209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1209_run32.bind (run row27686Orientation.signs 4 0x98b686a5967598a3))).map Grid.toRows)
private def box27686_11_gram1209_run64 : Option (Grid 12) := box27686_11_gram1209_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1209_run64_eq : (box27686_11_gram1209_run32.bind (run row27686Orientation.signs 4 0x98b686a5967598a3)) = box27686_11_gram1209_run64 := by decide +kernel

private theorem box27686_11_gram1209_run : box27686_11_gram1205_right.bind (run row27686Orientation.signs 68 0x98b686a5967598a3a9838573a382a372a671a27187618261762182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021307620321043a7a073a37261529571a27152714051543152315031602184a0849032708230213084a732a7a07380739143a372a3715371437132719731873175317031) = box27686_11_gram1209_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x98b686a5967598a3a9838573a382a372a671a27187618261762182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021307620321043a7a073a37261529571a27152714051543152315031602184a0849032708230213084a732a7a07380739143a372a3715371437132719731873175317031 box27686_11_gram1209_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x98b686a5967598a3a9838573a382a372a671a27187618261762182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021307620 box27686_11_gram1209_run32_eq (box27686_11_gram1209_run64_eq))

def box27686_11_gram1209 : Tree 12 := .close 68 0x98b686a5967598a3a9838573a382a372a671a27187618261762182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021307620321043a7a073a37261529571a27152714051543152315031602184a0849032708230213084a732a7a07380739143a372a3715371437132719731873175317031
private theorem box27686_11_gram1209_checked : box27686_11_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1205_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1209_run (by decide +kernel)

def box27686_11_gram1205 : Tree 12 := .split 22 0x32102130a0514051503132709230607254715371a27170515431213032a7a273507375a1a471a37143717031 3 7 (121949845418798) box27686_11_gram1206 box27686_11_gram1209
private theorem box27686_11_gram1205_checked : box27686_11_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1204_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1205_run box27686_11_gram1205_left_eq box27686_11_gram1205_right_eq box27686_11_gram1206_checked box27686_11_gram1209_checked

private def box27686_11_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1204_right.bind (run row27686Orientation.signs 14 0x32a7a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_11_gram1210_run0 : Option (Grid 12) := box27686_11_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1210_run0_eq : (box27686_11_gram1204_right.bind (run row27686Orientation.signs 14 0x32a7a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_11_gram1210_run0 := by decide +kernel

private theorem box27686_11_gram1210_run : box27686_11_gram1204_right.bind (run row27686Orientation.signs 14 0x32a7a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_11_gram1210_run0 :=
  box27686_11_gram1210_run0_eq

def box27686_11_gram1210 : Tree 12 := .close 14 0x32a7a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_11_gram1210_checked : box27686_11_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1204_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1210_run (by decide +kernel)

def box27686_11_gram1204 : Tree 12 := .split 0 0x0 1 7 (-36407312969656) box27686_11_gram1205 box27686_11_gram1210
private theorem box27686_11_gram1204_checked : box27686_11_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1203_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1204_run box27686_11_gram1204_left_eq box27686_11_gram1204_right_eq box27686_11_gram1205_checked box27686_11_gram1210_checked

private def box27686_11_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1203_right.bind (run row27686Orientation.signs 9 0x32a7a3515341213043a732a7a27354a1a351))).map Grid.toRows)
private def box27686_11_gram1211_run0 : Option (Grid 12) := box27686_11_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1211_run0_eq : (box27686_11_gram1203_right.bind (run row27686Orientation.signs 9 0x32a7a3515341213043a732a7a27354a1a351)) = box27686_11_gram1211_run0 := by decide +kernel

private theorem box27686_11_gram1211_run : box27686_11_gram1203_right.bind (run row27686Orientation.signs 9 0x32a7a3515341213043a732a7a27354a1a351) = box27686_11_gram1211_run0 :=
  box27686_11_gram1211_run0_eq

private def box27686_11_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1211_run0 0 0 1 7 (-36407312969656) false).map Grid.toRows)
private def box27686_11_gram1211_left : Option (Grid 12) := box27686_11_gram1211_leftRows.map Grid.ofRows
private theorem box27686_11_gram1211_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1211_run0 0 0 1 7 (-36407312969656) false = box27686_11_gram1211_left := by decide +kernel

private def box27686_11_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1211_run0 0 0 1 7 (-36407312969656) true).map Grid.toRows)
private def box27686_11_gram1211_right : Option (Grid 12) := box27686_11_gram1211_rightRows.map Grid.ofRows
private theorem box27686_11_gram1211_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1211_run0 0 0 1 7 (-36407312969656) true = box27686_11_gram1211_right := by decide +kernel

private def box27686_11_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1211_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_11_gram1212_run0 : Option (Grid 12) := box27686_11_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1212_run0_eq : (box27686_11_gram1211_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_11_gram1212_run0 := by decide +kernel

private theorem box27686_11_gram1212_run : box27686_11_gram1211_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_11_gram1212_run0 :=
  box27686_11_gram1212_run0_eq

def box27686_11_gram1212 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_11_gram1212_checked : box27686_11_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1211_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1212_run (by decide +kernel)

private def box27686_11_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1211_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_11_gram1213_run0 : Option (Grid 12) := box27686_11_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1213_run0_eq : (box27686_11_gram1211_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_11_gram1213_run0 := by decide +kernel

private theorem box27686_11_gram1213_run : box27686_11_gram1211_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_11_gram1213_run0 :=
  box27686_11_gram1213_run0_eq

def box27686_11_gram1213 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_11_gram1213_checked : box27686_11_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1211_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1213_run (by decide +kernel)

def box27686_11_gram1211 : Tree 12 := .split 9 0x32a7a3515341213043a732a7a27354a1a351 1 7 (-36407312969656) box27686_11_gram1212 box27686_11_gram1213
private theorem box27686_11_gram1211_checked : box27686_11_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1203_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1211_run box27686_11_gram1211_left_eq box27686_11_gram1211_right_eq box27686_11_gram1212_checked box27686_11_gram1213_checked

def box27686_11_gram1203 : Tree 12 := .split 4 0x3210213032a7a371 1 10 (136074157382387) box27686_11_gram1204 box27686_11_gram1211
private theorem box27686_11_gram1203_checked : box27686_11_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1202_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1203_run box27686_11_gram1203_left_eq box27686_11_gram1203_right_eq box27686_11_gram1204_checked box27686_11_gram1211_checked

private def box27686_11_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1202_right.bind (run row27686Orientation.signs 32 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a0739043a372a45140315421a3214321439042302130321042a732a752a1a271a451543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a271a32143902130321032a7a2714031a3212130321043a732a7a372a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371))).map Grid.toRows)
private def box27686_11_gram1214_run0 : Option (Grid 12) := box27686_11_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1214_run0_eq : (box27686_11_gram1202_right.bind (run row27686Orientation.signs 32 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a0739043a372a45140315421a3214321439042302130321042a732a752a1a271a451543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a271a32143902130321032a7a2714031a3212130321043a732a7a372a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371)) = box27686_11_gram1214_run0 := by decide +kernel

private def box27686_11_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1214_run0.bind (run row27686Orientation.signs 32 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a0739043a372a45140315421a3214321439042302130321042a732a752a1a271a451543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7))).map Grid.toRows)
private def box27686_11_gram1214_run32 : Option (Grid 12) := box27686_11_gram1214_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1214_run32_eq : (box27686_11_gram1214_run0.bind (run row27686Orientation.signs 32 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a0739043a372a45140315421a3214321439042302130321042a732a752a1a271a451543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7)) = box27686_11_gram1214_run32 := by decide +kernel

private def box27686_11_gram1214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1214_run32.bind (run row27686Orientation.signs 20 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a073))).map Grid.toRows)
private def box27686_11_gram1214_run64 : Option (Grid 12) := box27686_11_gram1214_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1214_run64_eq : (box27686_11_gram1214_run32.bind (run row27686Orientation.signs 20 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a073)) = box27686_11_gram1214_run64 := by decide +kernel

private theorem box27686_11_gram1214_run : box27686_11_gram1202_right.bind (run row27686Orientation.signs 84 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a0739043a372a45140315421a3214321439042302130321042a732a752a1a271a451543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a271a32143902130321032a7a2714031a3212130321043a732a7a372a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371) = box27686_11_gram1214_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a0739043a372a45140315421a3214321439042302130321042a732a752a1a271a451543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a271a32143902130321032a7a2714031a3212130321043a732a7a372a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371 box27686_11_gram1214_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a0739043a372a45140315421a3214321439042302130321042a732a752a1a271a451543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7 box27686_11_gram1214_run32_eq (box27686_11_gram1214_run64_eq))

def box27686_11_gram1214 : Tree 12 := .close 84 0xa0727042a0327032a251a2413241523142314031a3214321439042302130321042a732a7a273a0739043a372a45140315421a3214321439042302130321042a732a752a1a271a451543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a271a32143902130321032a7a2714031a3212130321043a732a7a372a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371
private theorem box27686_11_gram1214_checked : box27686_11_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1202_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1214_run (by decide +kernel)

def box27686_11_gram1202 : Tree 12 := .split 0 0x0 3 7 (133957653013271) box27686_11_gram1203 box27686_11_gram1214
private theorem box27686_11_gram1202_checked : box27686_11_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1200_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1202_run box27686_11_gram1202_left_eq box27686_11_gram1202_right_eq box27686_11_gram1203_checked box27686_11_gram1214_checked

def box27686_11_gram1200 : Tree 12 := .split 1 0x54a1 1 7 (-53291037219796) box27686_11_gram1201 box27686_11_gram1202
private theorem box27686_11_gram1200_checked : box27686_11_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1199_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1200_run box27686_11_gram1200_left_eq box27686_11_gram1200_right_eq box27686_11_gram1201_checked box27686_11_gram1202_checked

private def box27686_11_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1199_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_11_gram1215_run0 : Option (Grid 12) := box27686_11_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1215_run0_eq : (box27686_11_gram1199_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_11_gram1215_run0 := by decide +kernel

private theorem box27686_11_gram1215_run : box27686_11_gram1199_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_11_gram1215_run0 :=
  box27686_11_gram1215_run0_eq

def box27686_11_gram1215 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_11_gram1215_checked : box27686_11_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1199_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1215_run (by decide +kernel)

def box27686_11_gram1199 : Tree 12 := .split 0 0x0 1 10 (159384271114961) box27686_11_gram1200 box27686_11_gram1215
private theorem box27686_11_gram1199_checked : box27686_11_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1198_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1199_run box27686_11_gram1199_left_eq box27686_11_gram1199_right_eq box27686_11_gram1200_checked box27686_11_gram1215_checked

private def box27686_11_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1198_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_11_gram1216_run0 : Option (Grid 12) := box27686_11_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1216_run0_eq : (box27686_11_gram1198_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_11_gram1216_run0 := by decide +kernel

private theorem box27686_11_gram1216_run : box27686_11_gram1198_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_11_gram1216_run0 :=
  box27686_11_gram1216_run0_eq

def box27686_11_gram1216 : Tree 12 := .close 1 0x7043
private theorem box27686_11_gram1216_checked : box27686_11_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1198_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1216_run (by decide +kernel)

def box27686_11_gram1198 : Tree 12 := .split 0 0x0 3 7 (157973268202217) box27686_11_gram1199 box27686_11_gram1216
private theorem box27686_11_gram1198_checked : box27686_11_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1196_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1198_run box27686_11_gram1198_left_eq box27686_11_gram1198_right_eq box27686_11_gram1199_checked box27686_11_gram1216_checked

def box27686_11_gram1196 : Tree 12 := .split 1 0x61a5 1 7 (-87058485720075) box27686_11_gram1197 box27686_11_gram1198
theorem box27686_11_gram1196_checked : box27686_11_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1134_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1196_run box27686_11_gram1196_left_eq box27686_11_gram1196_right_eq box27686_11_gram1197_checked box27686_11_gram1198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
