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
private def box27686_19_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1031_right.bind (run row27686Orientation.signs 3 0x547176517031))).map Grid.toRows)
private def box27686_19_gram1043_run0 : Option (Grid 12) := box27686_19_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1043_run0_eq : (box27686_19_gram1031_right.bind (run row27686Orientation.signs 3 0x547176517031)) = box27686_19_gram1043_run0 := by decide +kernel

private theorem box27686_19_gram1043_run : box27686_19_gram1031_right.bind (run row27686Orientation.signs 3 0x547176517031) = box27686_19_gram1043_run0 :=
  box27686_19_gram1043_run0_eq

private def box27686_19_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1043_run0 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram1043_left : Option (Grid 12) := box27686_19_gram1043_leftRows.map Grid.ofRows
private theorem box27686_19_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1043_run0 0 0 1 10 (104195473702612) false = box27686_19_gram1043_left := by decide +kernel

private def box27686_19_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1043_run0 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram1043_right : Option (Grid 12) := box27686_19_gram1043_rightRows.map Grid.ofRows
private theorem box27686_19_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1043_run0 0 0 1 10 (104195473702612) true = box27686_19_gram1043_right := by decide +kernel

private def box27686_19_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1043_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_19_gram1044_run0 : Option (Grid 12) := box27686_19_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1044_run0_eq : (box27686_19_gram1043_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_19_gram1044_run0 := by decide +kernel

private theorem box27686_19_gram1044_run : box27686_19_gram1043_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_19_gram1044_run0 :=
  box27686_19_gram1044_run0_eq

private def box27686_19_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1044_run0 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram1044_left : Option (Grid 12) := box27686_19_gram1044_leftRows.map Grid.ofRows
private theorem box27686_19_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1044_run0 0 0 3 7 (94484908982472) false = box27686_19_gram1044_left := by decide +kernel

private def box27686_19_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1044_run0 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram1044_right : Option (Grid 12) := box27686_19_gram1044_rightRows.map Grid.ofRows
private theorem box27686_19_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1044_run0 0 0 3 7 (94484908982472) true = box27686_19_gram1044_right := by decide +kernel

private def box27686_19_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1044_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175978386717621984096b88675617584a186719541762184a0983061a585738273817321738073a65376539143635287a140515031849032709830632043a752738173a07380735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_19_gram1045_run0 : Option (Grid 12) := box27686_19_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1045_run0_eq : (box27686_19_gram1044_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175978386717621984096b88675617584a186719541762184a0983061a585738273817321738073a65376539143635287a140515031849032709830632043a752738173a07380735073a0726072a371537170313270)) = box27686_19_gram1045_run0 := by decide +kernel

private def box27686_19_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1045_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b696756175978386717621984096b88675617584a186719541))).map Grid.toRows)
private def box27686_19_gram1045_run32 : Option (Grid 12) := box27686_19_gram1045_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1045_run32_eq : (box27686_19_gram1045_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b696756175978386717621984096b88675617584a186719541)) = box27686_19_gram1045_run32 := by decide +kernel

private theorem box27686_19_gram1045_run : box27686_19_gram1044_left.bind (run row27686Orientation.signs 48 0x826186b996b898b696756175978386717621984096b88675617584a186719541762184a0983061a585738273817321738073a65376539143635287a140515031849032709830632043a752738173a07380735073a0726072a371537170313270) = box27686_19_gram1045_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826186b996b898b696756175978386717621984096b88675617584a186719541762184a0983061a585738273817321738073a65376539143635287a140515031849032709830632043a752738173a07380735073a0726072a371537170313270 box27686_19_gram1045_run0_eq (box27686_19_gram1045_run32_eq)

def box27686_19_gram1045 : Tree 12 := .close 48 0x826186b996b898b696756175978386717621984096b88675617584a186719541762184a0983061a585738273817321738073a65376539143635287a140515031849032709830632043a752738173a07380735073a0726072a371537170313270
private theorem box27686_19_gram1045_checked : box27686_19_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1044_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1045_run (by decide +kernel)

private def box27686_19_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1044_right.bind (run row27686Orientation.signs 9 0x632052734051503132705073607253717031))).map Grid.toRows)
private def box27686_19_gram1046_run0 : Option (Grid 12) := box27686_19_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1046_run0_eq : (box27686_19_gram1044_right.bind (run row27686Orientation.signs 9 0x632052734051503132705073607253717031)) = box27686_19_gram1046_run0 := by decide +kernel

private theorem box27686_19_gram1046_run : box27686_19_gram1044_right.bind (run row27686Orientation.signs 9 0x632052734051503132705073607253717031) = box27686_19_gram1046_run0 :=
  box27686_19_gram1046_run0_eq

private def box27686_19_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1046_run0 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram1046_left : Option (Grid 12) := box27686_19_gram1046_leftRows.map Grid.ofRows
private theorem box27686_19_gram1046_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1046_run0 0 0 1 7 (-29599474226615) false = box27686_19_gram1046_left := by decide +kernel

private def box27686_19_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1046_run0 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram1046_right : Option (Grid 12) := box27686_19_gram1046_rightRows.map Grid.ofRows
private theorem box27686_19_gram1046_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1046_run0 0 0 1 7 (-29599474226615) true = box27686_19_gram1046_right := by decide +kernel

private def box27686_19_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1046_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386738573975398439543537143719541762184a0983043a761a587a32173a0738073a65376539143635275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_19_gram1047_run0 : Option (Grid 12) := box27686_19_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1047_run0_eq : (box27686_19_gram1046_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386738573975398439543537143719541762184a0983043a761a587a32173a0738073a65376539143635275a1a4715471a3716371537143717031)) = box27686_19_gram1047_run0 := by decide +kernel

private def box27686_19_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1047_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_19_gram1047_run32 : Option (Grid 12) := box27686_19_gram1047_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1047_run32_eq : (box27686_19_gram1047_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_19_gram1047_run32 := by decide +kernel

private theorem box27686_19_gram1047_run : box27686_19_gram1046_left.bind (run row27686Orientation.signs 35 0x86b996b898b696758675978386738573975398439543537143719541762184a0983043a761a587a32173a0738073a65376539143635275a1a4715471a3716371537143717031) = box27686_19_gram1047_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b696758675978386738573975398439543537143719541762184a0983043a761a587a32173a0738073a65376539143635275a1a4715471a3716371537143717031 box27686_19_gram1047_run0_eq (box27686_19_gram1047_run32_eq)

def box27686_19_gram1047 : Tree 12 := .close 35 0x86b996b898b696758675978386738573975398439543537143719541762184a0983043a761a587a32173a0738073a65376539143635275a1a4715471a3716371537143717031
private theorem box27686_19_gram1047_checked : box27686_19_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1046_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1047_run (by decide +kernel)

private def box27686_19_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1046_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675867561759783857381738073537195418621762198a021a0a94061a587a3a27382732173a0738073a65376539143a072635287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_19_gram1048_run0 : Option (Grid 12) := box27686_19_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1048_run0_eq : (box27686_19_gram1046_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675867561759783857381738073537195418621762198a021a0a94061a587a3a27382732173a0738073a65376539143a072635287a175a1a4715471a371537143717031)) = box27686_19_gram1048_run0 := by decide +kernel

private def box27686_19_gram1048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1048_run0.bind (run row27686Orientation.signs 7 0x70627681608186b996b896758675))).map Grid.toRows)
private def box27686_19_gram1048_run32 : Option (Grid 12) := box27686_19_gram1048_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1048_run32_eq : (box27686_19_gram1048_run0.bind (run row27686Orientation.signs 7 0x70627681608186b996b896758675)) = box27686_19_gram1048_run32 := by decide +kernel

private theorem box27686_19_gram1048_run : box27686_19_gram1046_right.bind (run row27686Orientation.signs 39 0x70627681608186b996b89675867561759783857381738073537195418621762198a021a0a94061a587a3a27382732173a0738073a65376539143a072635287a175a1a4715471a371537143717031) = box27686_19_gram1048_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x70627681608186b996b89675867561759783857381738073537195418621762198a021a0a94061a587a3a27382732173a0738073a65376539143a072635287a175a1a4715471a371537143717031 box27686_19_gram1048_run0_eq (box27686_19_gram1048_run32_eq)

def box27686_19_gram1048 : Tree 12 := .close 39 0x70627681608186b996b89675867561759783857381738073537195418621762198a021a0a94061a587a3a27382732173a0738073a65376539143a072635287a175a1a4715471a371537143717031
private theorem box27686_19_gram1048_checked : box27686_19_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1046_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1048_run (by decide +kernel)

def box27686_19_gram1046 : Tree 12 := .split 9 0x632052734051503132705073607253717031 1 7 (-29599474226615) box27686_19_gram1047 box27686_19_gram1048
private theorem box27686_19_gram1046_checked : box27686_19_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1044_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1046_run box27686_19_gram1046_left_eq box27686_19_gram1046_right_eq box27686_19_gram1047_checked box27686_19_gram1048_checked

def box27686_19_gram1044 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (94484908982472) box27686_19_gram1045 box27686_19_gram1046
private theorem box27686_19_gram1044_checked : box27686_19_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1043_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1044_run box27686_19_gram1044_left_eq box27686_19_gram1044_right_eq box27686_19_gram1045_checked box27686_19_gram1046_checked

private def box27686_19_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1043_right.bind (run row27686Orientation.signs 8 0x403184a743a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram1049_run0 : Option (Grid 12) := box27686_19_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1049_run0_eq : (box27686_19_gram1043_right.bind (run row27686Orientation.signs 8 0x403184a743a787a375a154a1a471a371)) = box27686_19_gram1049_run0 := by decide +kernel

private theorem box27686_19_gram1049_run : box27686_19_gram1043_right.bind (run row27686Orientation.signs 8 0x403184a743a787a375a154a1a471a371) = box27686_19_gram1049_run0 :=
  box27686_19_gram1049_run0_eq

private def box27686_19_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1049_run0 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram1049_left : Option (Grid 12) := box27686_19_gram1049_leftRows.map Grid.ofRows
private theorem box27686_19_gram1049_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1049_run0 0 0 3 7 (94484908982472) false = box27686_19_gram1049_left := by decide +kernel

private def box27686_19_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1049_run0 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram1049_right : Option (Grid 12) := box27686_19_gram1049_rightRows.map Grid.ofRows
private theorem box27686_19_gram1049_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1049_run0 0 0 3 7 (94484908982472) true = box27686_19_gram1049_right := by decide +kernel

private def box27686_19_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1049_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984096b886756175978385738173975387a186719541762184a0984061a521738073a6537653914363524051503184a03270632043a787a35273a07380735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_19_gram1050_run0 : Option (Grid 12) := box27686_19_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1050_run0_eq : (box27686_19_gram1049_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984096b886756175978385738173975387a186719541762184a0984061a521738073a6537653914363524051503184a03270632043a787a35273a07380735073a0726072a371537170313270)) = box27686_19_gram1050_run0 := by decide +kernel

private def box27686_19_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1050_run0.bind (run row27686Orientation.signs 12 0x86b996b898b6967586717621984096b88675617597838573))).map Grid.toRows)
private def box27686_19_gram1050_run32 : Option (Grid 12) := box27686_19_gram1050_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1050_run32_eq : (box27686_19_gram1050_run0.bind (run row27686Orientation.signs 12 0x86b996b898b6967586717621984096b88675617597838573)) = box27686_19_gram1050_run32 := by decide +kernel

private theorem box27686_19_gram1050_run : box27686_19_gram1049_left.bind (run row27686Orientation.signs 44 0x86b996b898b6967586717621984096b886756175978385738173975387a186719541762184a0984061a521738073a6537653914363524051503184a03270632043a787a35273a07380735073a0726072a371537170313270) = box27686_19_gram1050_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b6967586717621984096b886756175978385738173975387a186719541762184a0984061a521738073a6537653914363524051503184a03270632043a787a35273a07380735073a0726072a371537170313270 box27686_19_gram1050_run0_eq (box27686_19_gram1050_run32_eq)

def box27686_19_gram1050 : Tree 12 := .close 44 0x86b996b898b6967586717621984096b886756175978385738173975387a186719541762184a0984061a521738073a6537653914363524051503184a03270632043a787a35273a07380735073a0726072a371537170313270
private theorem box27686_19_gram1050_checked : box27686_19_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1049_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1050_run (by decide +kernel)

private def box27686_19_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1049_right.bind (run row27686Orientation.signs 32 0xa09898b69675807386718761762186b996b89675867561758573867185417621a9409840213021a761a59753a6537653635287a14051954184a032a0a273527381738073914350a14051503132709740632043a732a787a3a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_19_gram1051_run0 : Option (Grid 12) := box27686_19_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1051_run0_eq : (box27686_19_gram1049_right.bind (run row27686Orientation.signs 32 0xa09898b69675807386718761762186b996b89675867561758573867185417621a9409840213021a761a59753a6537653635287a14051954184a032a0a273527381738073914350a14051503132709740632043a732a787a3a0735073a0726072a371537170313270)) = box27686_19_gram1051_run0 := by decide +kernel

private def box27686_19_gram1051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1051_run0.bind (run row27686Orientation.signs 20 0xa09898b69675807386718761762186b996b89675867561758573867185417621a9409840213021a7))).map Grid.toRows)
private def box27686_19_gram1051_run32 : Option (Grid 12) := box27686_19_gram1051_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1051_run32_eq : (box27686_19_gram1051_run0.bind (run row27686Orientation.signs 20 0xa09898b69675807386718761762186b996b89675867561758573867185417621a9409840213021a7)) = box27686_19_gram1051_run32 := by decide +kernel

private theorem box27686_19_gram1051_run : box27686_19_gram1049_right.bind (run row27686Orientation.signs 52 0xa09898b69675807386718761762186b996b89675867561758573867185417621a9409840213021a761a59753a6537653635287a14051954184a032a0a273527381738073914350a14051503132709740632043a732a787a3a0735073a0726072a371537170313270) = box27686_19_gram1051_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa09898b69675807386718761762186b996b89675867561758573867185417621a9409840213021a761a59753a6537653635287a14051954184a032a0a273527381738073914350a14051503132709740632043a732a787a3a0735073a0726072a371537170313270 box27686_19_gram1051_run0_eq (box27686_19_gram1051_run32_eq)

def box27686_19_gram1051 : Tree 12 := .close 52 0xa09898b69675807386718761762186b996b89675867561758573867185417621a9409840213021a761a59753a6537653635287a14051954184a032a0a273527381738073914350a14051503132709740632043a732a787a3a0735073a0726072a371537170313270
private theorem box27686_19_gram1051_checked : box27686_19_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1049_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1051_run (by decide +kernel)

def box27686_19_gram1049 : Tree 12 := .split 8 0x403184a743a787a375a154a1a471a371 3 7 (94484908982472) box27686_19_gram1050 box27686_19_gram1051
private theorem box27686_19_gram1049_checked : box27686_19_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1043_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1049_run box27686_19_gram1049_left_eq box27686_19_gram1049_right_eq box27686_19_gram1050_checked box27686_19_gram1051_checked

def box27686_19_gram1043 : Tree 12 := .split 3 0x547176517031 1 10 (104195473702612) box27686_19_gram1044 box27686_19_gram1049
theorem box27686_19_gram1043_checked : box27686_19_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1031_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1043_run box27686_19_gram1043_left_eq box27686_19_gram1043_right_eq box27686_19_gram1044_checked box27686_19_gram1049_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
