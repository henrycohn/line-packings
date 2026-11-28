module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram984_right.bind (run row27686Orientation.signs 2 0x9230a031))).map Grid.toRows)
private def box27686_14_gram1084_run0 : Option (Grid 12) := box27686_14_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1084_run0_eq : (box27686_14_gram984_right.bind (run row27686Orientation.signs 2 0x9230a031)) = box27686_14_gram1084_run0 := by decide +kernel

private theorem box27686_14_gram1084_run : box27686_14_gram984_right.bind (run row27686Orientation.signs 2 0x9230a031) = box27686_14_gram1084_run0 :=
  box27686_14_gram1084_run0_eq

private def box27686_14_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1084_run0 0 0 3 7 (39037442363796) false).map Grid.toRows)
private def box27686_14_gram1084_left : Option (Grid 12) := box27686_14_gram1084_leftRows.map Grid.ofRows
private theorem box27686_14_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1084_run0 0 0 3 7 (39037442363796) false = box27686_14_gram1084_left := by decide +kernel

private def box27686_14_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1084_run0 0 0 3 7 (39037442363796) true).map Grid.toRows)
private def box27686_14_gram1084_right : Option (Grid 12) := box27686_14_gram1084_rightRows.map Grid.ofRows
private theorem box27686_14_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1084_run0 0 0 3 7 (39037442363796) true = box27686_14_gram1084_right := by decide +kernel

private def box27686_14_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1084_left.bind (run row27686Orientation.signs 32 0x32a0a940a273a0726052a03170315031403132a043a7a2735273a173637232a075a371a350a3a273a07287a1a471a3715371a031703132a075a371a3a273a173a072a3717031))).map Grid.toRows)
private def box27686_14_gram1085_run0 : Option (Grid 12) := box27686_14_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1085_run0_eq : (box27686_14_gram1084_left.bind (run row27686Orientation.signs 32 0x32a0a940a273a0726052a03170315031403132a043a7a2735273a173637232a075a371a350a3a273a07287a1a471a3715371a031703132a075a371a3a273a173a072a3717031)) = box27686_14_gram1085_run0 := by decide +kernel

private def box27686_14_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1085_run0.bind (run row27686Orientation.signs 3 0x32a0a940a273))).map Grid.toRows)
private def box27686_14_gram1085_run32 : Option (Grid 12) := box27686_14_gram1085_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1085_run32_eq : (box27686_14_gram1085_run0.bind (run row27686Orientation.signs 3 0x32a0a940a273)) = box27686_14_gram1085_run32 := by decide +kernel

private theorem box27686_14_gram1085_run : box27686_14_gram1084_left.bind (run row27686Orientation.signs 35 0x32a0a940a273a0726052a03170315031403132a043a7a2735273a173637232a075a371a350a3a273a07287a1a471a3715371a031703132a075a371a3a273a173a072a3717031) = box27686_14_gram1085_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x32a0a940a273a0726052a03170315031403132a043a7a2735273a173637232a075a371a350a3a273a07287a1a471a3715371a031703132a075a371a3a273a173a072a3717031 box27686_14_gram1085_run0_eq (box27686_14_gram1085_run32_eq)

private def box27686_14_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1085_run32 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram1085_left : Option (Grid 12) := box27686_14_gram1085_leftRows.map Grid.ofRows
private theorem box27686_14_gram1085_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1085_run32 0 0 3 7 (27071641644031) false = box27686_14_gram1085_left := by decide +kernel

private def box27686_14_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1085_run32 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram1085_right : Option (Grid 12) := box27686_14_gram1085_rightRows.map Grid.ofRows
private theorem box27686_14_gram1085_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1085_run32 0 0 3 7 (27071641644031) true = box27686_14_gram1085_right := by decide +kernel

private def box27686_14_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1085_left.bind (run row27686Orientation.signs 32 0x605460a36493a653645364926352a63264325471537143714231a0315031403132a063b943a742a7b37596a375a392a352a371a321a3b783a2735273a173a073635287a1a371637153714371a031703196a032a0a940a675b375b79497a375a352a381a371a390a3b783a2735273a173a073a37153717031))).map Grid.toRows)
private def box27686_14_gram1086_run0 : Option (Grid 12) := box27686_14_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1086_run0_eq : (box27686_14_gram1085_left.bind (run row27686Orientation.signs 32 0x605460a36493a653645364926352a63264325471537143714231a0315031403132a063b943a742a7b37596a375a392a352a371a321a3b783a2735273a173a073635287a1a371637153714371a031703196a032a0a940a675b375b79497a375a352a381a371a390a3b783a2735273a173a073a37153717031)) = box27686_14_gram1086_run0 := by decide +kernel

private def box27686_14_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1086_run0.bind (run row27686Orientation.signs 28 0x605460a36493a653645364926352a63264325471537143714231a0315031403132a063b943a742a7b37596a375a392a352a371a321a3b783))).map Grid.toRows)
private def box27686_14_gram1086_run32 : Option (Grid 12) := box27686_14_gram1086_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1086_run32_eq : (box27686_14_gram1086_run0.bind (run row27686Orientation.signs 28 0x605460a36493a653645364926352a63264325471537143714231a0315031403132a063b943a742a7b37596a375a392a352a371a321a3b783)) = box27686_14_gram1086_run32 := by decide +kernel

private theorem box27686_14_gram1086_run : box27686_14_gram1085_left.bind (run row27686Orientation.signs 60 0x605460a36493a653645364926352a63264325471537143714231a0315031403132a063b943a742a7b37596a375a392a352a371a321a3b783a2735273a173a073635287a1a371637153714371a031703196a032a0a940a675b375b79497a375a352a381a371a390a3b783a2735273a173a073a37153717031) = box27686_14_gram1086_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x605460a36493a653645364926352a63264325471537143714231a0315031403132a063b943a742a7b37596a375a392a352a371a321a3b783a2735273a173a073635287a1a371637153714371a031703196a032a0a940a675b375b79497a375a352a381a371a390a3b783a2735273a173a073a37153717031 box27686_14_gram1086_run0_eq (box27686_14_gram1086_run32_eq)

def box27686_14_gram1086 : Tree 12 := .close 60 0x605460a36493a653645364926352a63264325471537143714231a0315031403132a063b943a742a7b37596a375a392a352a371a321a3b783a2735273a173a073635287a1a371637153714371a031703196a032a0a940a675b375b79497a375a352a381a371a390a3b783a2735273a173a073a37153717031
private theorem box27686_14_gram1086_checked : box27686_14_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1085_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1086_run (by decide +kernel)

private def box27686_14_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1085_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a0318621762132a0a94098409140617597a387a375a371a321a390a380a3a273827321738073914381a28471a3714031762132a0a94043a781a761a571a321a390a3a2738273a1732173a65376a2a072635287a1a471a37153714371a0317031403132a0a94084a743a781a7a67587a375a371a390a3a2735273a173a072a3717031))).map Grid.toRows)
private def box27686_14_gram1087_run0 : Option (Grid 12) := box27686_14_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1087_run0_eq : (box27686_14_gram1085_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a0318621762132a0a94098409140617597a387a375a371a321a390a380a3a273827321738073914381a28471a3714031762132a0a94043a781a761a571a321a390a3a2738273a1732173a65376a2a072635287a1a471a37153714371a0317031403132a0a94084a743a781a7a67587a375a371a390a3a2735273a173a072a3717031)) = box27686_14_gram1087_run0 := by decide +kernel

private def box27686_14_gram1087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1087_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a0318621762132a0a94098409140617597a387a375a371a321a390a380a3a273827321738073914381a28471a3714031762132a0a94043a781a761a571a321a390a3))).map Grid.toRows)
private def box27686_14_gram1087_run32 : Option (Grid 12) := box27686_14_gram1087_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1087_run32_eq : (box27686_14_gram1087_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a0318621762132a0a94098409140617597a387a375a371a321a390a380a3a273827321738073914381a28471a3714031762132a0a94043a781a761a571a321a390a3)) = box27686_14_gram1087_run32 := by decide +kernel

private def box27686_14_gram1087_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1087_run32.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a031))).map Grid.toRows)
private def box27686_14_gram1087_run64 : Option (Grid 12) := box27686_14_gram1087_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1087_run64_eq : (box27686_14_gram1087_run32.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a031)) = box27686_14_gram1087_run64 := by decide +kernel

private theorem box27686_14_gram1087_run : box27686_14_gram1085_right.bind (run row27686Orientation.signs 93 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a0318621762132a0a94098409140617597a387a375a371a321a390a380a3a273827321738073914381a28471a3714031762132a0a94043a781a761a571a321a390a3a2738273a1732173a65376a2a072635287a1a471a37153714371a0317031403132a0a94084a743a781a7a67587a375a371a390a3a2735273a173a072a3717031) = box27686_14_gram1087_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a0318621762132a0a94098409140617597a387a375a371a321a390a380a3a273827321738073914381a28471a3714031762132a0a94043a781a761a571a321a390a3a2738273a1732173a65376a2a072635287a1a471a37153714371a0317031403132a0a94084a743a781a7a67587a375a371a390a3a2735273a173a072a3717031 box27686_14_gram1087_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a0318621762132a0a94098409140617597a387a375a371a321a390a380a3a273827321738073914381a28471a3714031762132a0a94043a781a761a571a321a390a3 box27686_14_gram1087_run32_eq (box27686_14_gram1087_run64_eq))

def box27686_14_gram1087 : Tree 12 := .close 93 0x63b996b8b39898b696719741862176219840914086b996b898b66375617597a321a390a380a3a27382732173914381a29671847143719741a0318621762132a0a94098409140617597a387a375a371a321a390a380a3a273827321738073914381a28471a3714031762132a0a94043a781a761a571a321a390a3a2738273a1732173a65376a2a072635287a1a471a37153714371a0317031403132a0a94084a743a781a7a67587a375a371a390a3a2735273a173a072a3717031
private theorem box27686_14_gram1087_checked : box27686_14_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1085_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1087_run (by decide +kernel)

def box27686_14_gram1085 : Tree 12 := .split 35 0x32a0a940a273a0726052a03170315031403132a043a7a2735273a173637232a075a371a350a3a273a07287a1a471a3715371a031703132a075a371a3a273a173a072a3717031 3 7 (27071641644031) box27686_14_gram1086 box27686_14_gram1087
private theorem box27686_14_gram1085_checked : box27686_14_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1084_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1085_run box27686_14_gram1085_left_eq box27686_14_gram1085_right_eq box27686_14_gram1086_checked box27686_14_gram1087_checked

private def box27686_14_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1084_right.bind (run row27686Orientation.signs 12 0xa273327070a2a072a371a031703171a5a17575a3a273a371))).map Grid.toRows)
private def box27686_14_gram1088_run0 : Option (Grid 12) := box27686_14_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1088_run0_eq : (box27686_14_gram1084_right.bind (run row27686Orientation.signs 12 0xa273327070a2a072a371a031703171a5a17575a3a273a371)) = box27686_14_gram1088_run0 := by decide +kernel

private theorem box27686_14_gram1088_run : box27686_14_gram1084_right.bind (run row27686Orientation.signs 12 0xa273327070a2a072a371a031703171a5a17575a3a273a371) = box27686_14_gram1088_run0 :=
  box27686_14_gram1088_run0_eq

private def box27686_14_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1088_run0 0 0 1 7 (-46534198248149) false).map Grid.toRows)
private def box27686_14_gram1088_left : Option (Grid 12) := box27686_14_gram1088_leftRows.map Grid.ofRows
private theorem box27686_14_gram1088_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1088_run0 0 0 1 7 (-46534198248149) false = box27686_14_gram1088_left := by decide +kernel

private def box27686_14_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1088_run0 0 0 1 7 (-46534198248149) true).map Grid.toRows)
private def box27686_14_gram1088_right : Option (Grid 12) := box27686_14_gram1088_rightRows.map Grid.ofRows
private theorem box27686_14_gram1088_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1088_run0 0 0 1 7 (-46534198248149) true = box27686_14_gram1088_right := by decide +kernel

private def box27686_14_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1088_left.bind (run row27686Orientation.signs 1 0x6372))).map Grid.toRows)
private def box27686_14_gram1089_run0 : Option (Grid 12) := box27686_14_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1089_run0_eq : (box27686_14_gram1088_left.bind (run row27686Orientation.signs 1 0x6372)) = box27686_14_gram1089_run0 := by decide +kernel

private theorem box27686_14_gram1089_run : box27686_14_gram1088_left.bind (run row27686Orientation.signs 1 0x6372) = box27686_14_gram1089_run0 :=
  box27686_14_gram1089_run0_eq

private def box27686_14_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1089_run0 0 0 1 10 (174401907143195) false).map Grid.toRows)
private def box27686_14_gram1089_left : Option (Grid 12) := box27686_14_gram1089_leftRows.map Grid.ofRows
private theorem box27686_14_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1089_run0 0 0 1 10 (174401907143195) false = box27686_14_gram1089_left := by decide +kernel

private def box27686_14_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1089_run0 0 0 1 10 (174401907143195) true).map Grid.toRows)
private def box27686_14_gram1089_right : Option (Grid 12) := box27686_14_gram1089_rightRows.map Grid.ofRows
private theorem box27686_14_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1089_run0 0 0 1 10 (174401907143195) true = box27686_14_gram1089_right := by decide +kernel

private def box27686_14_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1089_left.bind (run row27686Orientation.signs 5 0x43a7a67587a175a1a471))).map Grid.toRows)
private def box27686_14_gram1090_run0 : Option (Grid 12) := box27686_14_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1090_run0_eq : (box27686_14_gram1089_left.bind (run row27686Orientation.signs 5 0x43a7a67587a175a1a471)) = box27686_14_gram1090_run0 := by decide +kernel

private theorem box27686_14_gram1090_run : box27686_14_gram1089_left.bind (run row27686Orientation.signs 5 0x43a7a67587a175a1a471) = box27686_14_gram1090_run0 :=
  box27686_14_gram1090_run0_eq

private def box27686_14_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1090_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram1090_left : Option (Grid 12) := box27686_14_gram1090_leftRows.map Grid.ofRows
private theorem box27686_14_gram1090_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1090_run0 0 0 3 7 (51003243083561) false = box27686_14_gram1090_left := by decide +kernel

private def box27686_14_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1090_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram1090_right : Option (Grid 12) := box27686_14_gram1090_rightRows.map Grid.ofRows
private theorem box27686_14_gram1090_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1090_run0 0 0 3 7 (51003243083561) true = box27686_14_gram1090_right := by decide +kernel

private def box27686_14_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1090_left.bind (run row27686Orientation.signs 32 0x61a5a65161a581a287a1a651a62161a58273217381a2a62132a061a5a2738273a62132a0a94061a5a62121a761a590a3a273217332a0a940a273914376a2a031403132a084a743a787a3a273a072a37143717031))).map Grid.toRows)
private def box27686_14_gram1091_run0 : Option (Grid 12) := box27686_14_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1091_run0_eq : (box27686_14_gram1090_left.bind (run row27686Orientation.signs 32 0x61a5a65161a581a287a1a651a62161a58273217381a2a62132a061a5a2738273a62132a0a94061a5a62121a761a590a3a273217332a0a940a273914376a2a031403132a084a743a787a3a273a072a37143717031)) = box27686_14_gram1091_run0 := by decide +kernel

private def box27686_14_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1091_run0.bind (run row27686Orientation.signs 10 0x61a5a65161a581a287a1a651a62161a582732173))).map Grid.toRows)
private def box27686_14_gram1091_run32 : Option (Grid 12) := box27686_14_gram1091_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1091_run32_eq : (box27686_14_gram1091_run0.bind (run row27686Orientation.signs 10 0x61a5a65161a581a287a1a651a62161a582732173)) = box27686_14_gram1091_run32 := by decide +kernel

private theorem box27686_14_gram1091_run : box27686_14_gram1090_left.bind (run row27686Orientation.signs 42 0x61a5a65161a581a287a1a651a62161a58273217381a2a62132a061a5a2738273a62132a0a94061a5a62121a761a590a3a273217332a0a940a273914376a2a031403132a084a743a787a3a273a072a37143717031) = box27686_14_gram1091_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a65161a581a287a1a651a62161a58273217381a2a62132a061a5a2738273a62132a0a94061a5a62121a761a590a3a273217332a0a940a273914376a2a031403132a084a743a787a3a273a072a37143717031 box27686_14_gram1091_run0_eq (box27686_14_gram1091_run32_eq)

private def box27686_14_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1091_run32 0 0 1 7 (-57016906231431) false).map Grid.toRows)
private def box27686_14_gram1091_left : Option (Grid 12) := box27686_14_gram1091_leftRows.map Grid.ofRows
private theorem box27686_14_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1091_run32 0 0 1 7 (-57016906231431) false = box27686_14_gram1091_left := by decide +kernel

private def box27686_14_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1091_run32 0 0 1 7 (-57016906231431) true).map Grid.toRows)
private def box27686_14_gram1091_right : Option (Grid 12) := box27686_14_gram1091_rightRows.map Grid.ofRows
private theorem box27686_14_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1091_run32 0 0 1 7 (-57016906231431) true = box27686_14_gram1091_right := by decide +kernel

private def box27686_14_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1091_left.bind (run row27686Orientation.signs 24 0x86b996b898b696719741862176219840914081a721a797a387a390a380a3a273217380739143a0728471a37143717031))).map Grid.toRows)
private def box27686_14_gram1092_run0 : Option (Grid 12) := box27686_14_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1092_run0_eq : (box27686_14_gram1091_left.bind (run row27686Orientation.signs 24 0x86b996b898b696719741862176219840914081a721a797a387a390a380a3a273217380739143a0728471a37143717031)) = box27686_14_gram1092_run0 := by decide +kernel

private theorem box27686_14_gram1092_run : box27686_14_gram1091_left.bind (run row27686Orientation.signs 24 0x86b996b898b696719741862176219840914081a721a797a387a390a380a3a273217380739143a0728471a37143717031) = box27686_14_gram1092_run0 :=
  box27686_14_gram1092_run0_eq

def box27686_14_gram1092 : Tree 12 := .close 24 0x86b996b898b696719741862176219840914081a721a797a387a390a380a3a273217380739143a0728471a37143717031
private theorem box27686_14_gram1092_checked : box27686_14_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1091_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1092_run (by decide +kernel)

private def box27686_14_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1091_right.bind (run row27686Orientation.signs 32 0x63a996b898b66375763296719731a62186217621632132a0a9409840914063b981a721a7b37563756175b79497a387a375a321a390a380a3b783a2739143a07287a19671a4718471a371537143719741973170317621))).map Grid.toRows)
private def box27686_14_gram1093_run0 : Option (Grid 12) := box27686_14_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1093_run0_eq : (box27686_14_gram1091_right.bind (run row27686Orientation.signs 32 0x63a996b898b66375763296719731a62186217621632132a0a9409840914063b981a721a7b37563756175b79497a387a375a321a390a380a3b783a2739143a07287a19671a4718471a371537143719741973170317621)) = box27686_14_gram1093_run0 := by decide +kernel

private def box27686_14_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1093_run0.bind (run row27686Orientation.signs 11 0x63a996b898b66375763296719731a621862176216321))).map Grid.toRows)
private def box27686_14_gram1093_run32 : Option (Grid 12) := box27686_14_gram1093_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1093_run32_eq : (box27686_14_gram1093_run0.bind (run row27686Orientation.signs 11 0x63a996b898b66375763296719731a621862176216321)) = box27686_14_gram1093_run32 := by decide +kernel

private theorem box27686_14_gram1093_run : box27686_14_gram1091_right.bind (run row27686Orientation.signs 43 0x63a996b898b66375763296719731a62186217621632132a0a9409840914063b981a721a7b37563756175b79497a387a375a321a390a380a3b783a2739143a07287a19671a4718471a371537143719741973170317621) = box27686_14_gram1093_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63a996b898b66375763296719731a62186217621632132a0a9409840914063b981a721a7b37563756175b79497a387a375a321a390a380a3b783a2739143a07287a19671a4718471a371537143719741973170317621 box27686_14_gram1093_run0_eq (box27686_14_gram1093_run32_eq)

def box27686_14_gram1093 : Tree 12 := .close 43 0x63a996b898b66375763296719731a62186217621632132a0a9409840914063b981a721a7b37563756175b79497a387a375a321a390a380a3b783a2739143a07287a19671a4718471a371537143719741973170317621
private theorem box27686_14_gram1093_checked : box27686_14_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1091_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1093_run (by decide +kernel)

def box27686_14_gram1091 : Tree 12 := .split 42 0x61a5a65161a581a287a1a651a62161a58273217381a2a62132a061a5a2738273a62132a0a94061a5a62121a761a590a3a273217332a0a940a273914376a2a031403132a084a743a787a3a273a072a37143717031 1 7 (-57016906231431) box27686_14_gram1092 box27686_14_gram1093
private theorem box27686_14_gram1091_checked : box27686_14_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1090_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1091_run box27686_14_gram1091_left_eq box27686_14_gram1091_right_eq box27686_14_gram1092_checked box27686_14_gram1093_checked

private def box27686_14_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1090_right.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a5a62121a761a5a2738273217332a0a27376a232a0a940a273a031403132a043a787a3a273a072a3717031))).map Grid.toRows)
private def box27686_14_gram1094_run0 : Option (Grid 12) := box27686_14_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1094_run0_eq : (box27686_14_gram1090_right.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a5a62121a761a5a2738273217332a0a27376a232a0a940a273a031403132a043a787a3a273a072a3717031)) = box27686_14_gram1094_run0 := by decide +kernel

private theorem box27686_14_gram1094_run : box27686_14_gram1090_right.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a5a62121a761a5a2738273217332a0a27376a232a0a940a273a031403132a043a787a3a273a072a3717031) = box27686_14_gram1094_run0 :=
  box27686_14_gram1094_run0_eq

private def box27686_14_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1094_run0 0 0 1 7 (-57016906231431) false).map Grid.toRows)
private def box27686_14_gram1094_left : Option (Grid 12) := box27686_14_gram1094_leftRows.map Grid.ofRows
private theorem box27686_14_gram1094_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1094_run0 0 0 1 7 (-57016906231431) false = box27686_14_gram1094_left := by decide +kernel

private def box27686_14_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1094_run0 0 0 1 7 (-57016906231431) true).map Grid.toRows)
private def box27686_14_gram1094_right : Option (Grid 12) := box27686_14_gram1094_rightRows.map Grid.ofRows
private theorem box27686_14_gram1094_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1094_run0 0 0 1 7 (-57016906231431) true = box27686_14_gram1094_right := by decide +kernel

private def box27686_14_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1094_left.bind (run row27686Orientation.signs 32 0xa283a273a382a37282612130321086b996b821a798b66175a273827381a29671974197318621762132a098402130321084a732a721a7617587a381a390a380a3a2732173a07380739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_14_gram1095_run0 : Option (Grid 12) := box27686_14_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1095_run0_eq : (box27686_14_gram1094_left.bind (run row27686Orientation.signs 32 0xa283a273a382a37282612130321086b996b821a798b66175a273827381a29671974197318621762132a098402130321084a732a721a7617587a381a390a380a3a2732173a07380739143a07275a1a471a371437170317621)) = box27686_14_gram1095_run0 := by decide +kernel

private def box27686_14_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1095_run0.bind (run row27686Orientation.signs 12 0xa283a273a382a37282612130321086b996b821a798b66175))).map Grid.toRows)
private def box27686_14_gram1095_run32 : Option (Grid 12) := box27686_14_gram1095_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1095_run32_eq : (box27686_14_gram1095_run0.bind (run row27686Orientation.signs 12 0xa283a273a382a37282612130321086b996b821a798b66175)) = box27686_14_gram1095_run32 := by decide +kernel

private theorem box27686_14_gram1095_run : box27686_14_gram1094_left.bind (run row27686Orientation.signs 44 0xa283a273a382a37282612130321086b996b821a798b66175a273827381a29671974197318621762132a098402130321084a732a721a7617587a381a390a380a3a2732173a07380739143a07275a1a471a371437170317621) = box27686_14_gram1095_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa283a273a382a37282612130321086b996b821a798b66175a273827381a29671974197318621762132a098402130321084a732a721a7617587a381a390a380a3a2732173a07380739143a07275a1a471a371437170317621 box27686_14_gram1095_run0_eq (box27686_14_gram1095_run32_eq)

def box27686_14_gram1095 : Tree 12 := .close 44 0xa283a273a382a37282612130321086b996b821a798b66175a273827381a29671974197318621762132a098402130321084a732a721a7617587a381a390a380a3a2732173a07380739143a07275a1a471a371437170317621
private theorem box27686_14_gram1095_checked : box27686_14_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1094_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1095_run (by decide +kernel)

private def box27686_14_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1094_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_14_gram1096_run0 : Option (Grid 12) := box27686_14_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1096_run0_eq : (box27686_14_gram1094_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_14_gram1096_run0 := by decide +kernel

private theorem box27686_14_gram1096_run : box27686_14_gram1094_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_14_gram1096_run0 :=
  box27686_14_gram1096_run0_eq

def box27686_14_gram1096 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_14_gram1096_checked : box27686_14_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1094_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1096_run (by decide +kernel)

def box27686_14_gram1094 : Tree 12 := .split 26 0x61a5a62161a5a62161a5a62121a761a5a2738273217332a0a27376a232a0a940a273a031403132a043a787a3a273a072a3717031 1 7 (-57016906231431) box27686_14_gram1095 box27686_14_gram1096
private theorem box27686_14_gram1094_checked : box27686_14_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1090_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1094_run box27686_14_gram1094_left_eq box27686_14_gram1094_right_eq box27686_14_gram1095_checked box27686_14_gram1096_checked

def box27686_14_gram1090 : Tree 12 := .split 5 0x43a7a67587a175a1a471 3 7 (51003243083561) box27686_14_gram1091 box27686_14_gram1094
private theorem box27686_14_gram1090_checked : box27686_14_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1089_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1090_run box27686_14_gram1090_left_eq box27686_14_gram1090_right_eq box27686_14_gram1091_checked box27686_14_gram1094_checked

private def box27686_14_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1089_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_14_gram1097_run0 : Option (Grid 12) := box27686_14_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1097_run0_eq : (box27686_14_gram1089_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_14_gram1097_run0 := by decide +kernel

private theorem box27686_14_gram1097_run : box27686_14_gram1089_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_14_gram1097_run0 :=
  box27686_14_gram1097_run0_eq

def box27686_14_gram1097 : Tree 12 := .close 1 0xa531
private theorem box27686_14_gram1097_checked : box27686_14_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1089_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1097_run (by decide +kernel)

def box27686_14_gram1089 : Tree 12 := .split 1 0x6372 1 10 (174401907143195) box27686_14_gram1090 box27686_14_gram1097
private theorem box27686_14_gram1089_checked : box27686_14_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1088_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1089_run box27686_14_gram1089_left_eq box27686_14_gram1089_right_eq box27686_14_gram1090_checked box27686_14_gram1097_checked

private def box27686_14_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1088_right.bind (run row27686Orientation.signs 26 0x21a721a3a273a37273a1a231a321321021a7a17575a321a3a27373a1a371537132a071a5a17575a3a273a072a3715371703132a0))).map Grid.toRows)
private def box27686_14_gram1098_run0 : Option (Grid 12) := box27686_14_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1098_run0_eq : (box27686_14_gram1088_right.bind (run row27686Orientation.signs 26 0x21a721a3a273a37273a1a231a321321021a7a17575a321a3a27373a1a371537132a071a5a17575a3a273a072a3715371703132a0)) = box27686_14_gram1098_run0 := by decide +kernel

private theorem box27686_14_gram1098_run : box27686_14_gram1088_right.bind (run row27686Orientation.signs 26 0x21a721a3a273a37273a1a231a321321021a7a17575a321a3a27373a1a371537132a071a5a17575a3a273a072a3715371703132a0) = box27686_14_gram1098_run0 :=
  box27686_14_gram1098_run0_eq

def box27686_14_gram1098 : Tree 12 := .close 26 0x21a721a3a273a37273a1a231a321321021a7a17575a321a3a27373a1a371537132a071a5a17575a3a273a072a3715371703132a0
private theorem box27686_14_gram1098_checked : box27686_14_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1088_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1098_run (by decide +kernel)

def box27686_14_gram1088 : Tree 12 := .split 12 0xa273327070a2a072a371a031703171a5a17575a3a273a371 1 7 (-46534198248149) box27686_14_gram1089 box27686_14_gram1098
private theorem box27686_14_gram1088_checked : box27686_14_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1084_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1088_run box27686_14_gram1088_left_eq box27686_14_gram1088_right_eq box27686_14_gram1089_checked box27686_14_gram1098_checked

def box27686_14_gram1084 : Tree 12 := .split 2 0x9230a031 3 7 (39037442363796) box27686_14_gram1085 box27686_14_gram1088
theorem box27686_14_gram1084_checked : box27686_14_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram984_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1084_run box27686_14_gram1084_left_eq box27686_14_gram1084_right_eq box27686_14_gram1085_checked box27686_14_gram1088_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
