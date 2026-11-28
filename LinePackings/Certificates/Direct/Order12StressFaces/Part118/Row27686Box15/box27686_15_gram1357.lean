module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1356_left.bind (run row27686Orientation.signs 14 0x60212130321021303210a27321303210923021308471327187317531))).map Grid.toRows)
private def box27686_15_gram1357_run0 : Option (Grid 12) := box27686_15_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1357_run0_eq : (box27686_15_gram1356_left.bind (run row27686Orientation.signs 14 0x60212130321021303210a27321303210923021308471327187317531)) = box27686_15_gram1357_run0 := by decide +kernel

private theorem box27686_15_gram1357_run : box27686_15_gram1356_left.bind (run row27686Orientation.signs 14 0x60212130321021303210a27321303210923021308471327187317531) = box27686_15_gram1357_run0 :=
  box27686_15_gram1357_run0_eq

private def box27686_15_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1357_run0 0 0 3 7 (135033378750147) false).map Grid.toRows)
private def box27686_15_gram1357_left : Option (Grid 12) := box27686_15_gram1357_leftRows.map Grid.ofRows
private theorem box27686_15_gram1357_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1357_run0 0 0 3 7 (135033378750147) false = box27686_15_gram1357_left := by decide +kernel

private def box27686_15_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1357_run0 0 0 3 7 (135033378750147) true).map Grid.toRows)
private def box27686_15_gram1357_right : Option (Grid 12) := box27686_15_gram1357_rightRows.map Grid.ofRows
private theorem box27686_15_gram1357_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1357_run0 0 0 3 7 (135033378750147) true = box27686_15_gram1357_right := by decide +kernel

private def box27686_15_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1357_left.bind (run row27686Orientation.signs 2 0x82737031))).map Grid.toRows)
private def box27686_15_gram1358_run0 : Option (Grid 12) := box27686_15_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1358_run0_eq : (box27686_15_gram1357_left.bind (run row27686Orientation.signs 2 0x82737031)) = box27686_15_gram1358_run0 := by decide +kernel

private theorem box27686_15_gram1358_run : box27686_15_gram1357_left.bind (run row27686Orientation.signs 2 0x82737031) = box27686_15_gram1358_run0 :=
  box27686_15_gram1358_run0_eq

private def box27686_15_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1358_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram1358_left : Option (Grid 12) := box27686_15_gram1358_leftRows.map Grid.ofRows
private theorem box27686_15_gram1358_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1358_run0 0 0 1 10 (91084123580941) false = box27686_15_gram1358_left := by decide +kernel

private def box27686_15_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1358_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram1358_right : Option (Grid 12) := box27686_15_gram1358_rightRows.map Grid.ofRows
private theorem box27686_15_gram1358_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1358_run0 0 0 1 10 (91084123580941) true = box27686_15_gram1358_right := by decide +kernel

private def box27686_15_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1358_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984084a781a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_15_gram1359_run0 : Option (Grid 12) := box27686_15_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1359_run0_eq : (box27686_15_gram1358_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984084a781a7807387a282a1a471a271)) = box27686_15_gram1359_run0 := by decide +kernel

private theorem box27686_15_gram1359_run : box27686_15_gram1358_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984084a781a7807387a282a1a471a271) = box27686_15_gram1359_run0 :=
  box27686_15_gram1359_run0_eq

def box27686_15_gram1359 : Tree 12 := .close 12 0x8174817387a18490984084a781a7807387a282a1a471a271
private theorem box27686_15_gram1359_checked : box27686_15_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1358_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1359_run (by decide +kernel)

private def box27686_15_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1358_right.bind (run row27686Orientation.signs 18 0x807387a1408192318490984084a79173817387a1a0518073507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_15_gram1360_run0 : Option (Grid 12) := box27686_15_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1360_run0_eq : (box27686_15_gram1358_right.bind (run row27686Orientation.signs 18 0x807387a1408192318490984084a79173817387a1a0518073507387a275a182a1a471a271)) = box27686_15_gram1360_run0 := by decide +kernel

private theorem box27686_15_gram1360_run : box27686_15_gram1358_right.bind (run row27686Orientation.signs 18 0x807387a1408192318490984084a79173817387a1a0518073507387a275a182a1a471a271) = box27686_15_gram1360_run0 :=
  box27686_15_gram1360_run0_eq

private def box27686_15_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1360_run0 0 0 1 7 (-69512040913378) false).map Grid.toRows)
private def box27686_15_gram1360_left : Option (Grid 12) := box27686_15_gram1360_leftRows.map Grid.ofRows
private theorem box27686_15_gram1360_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1360_run0 0 0 1 7 (-69512040913378) false = box27686_15_gram1360_left := by decide +kernel

private def box27686_15_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1360_run0 0 0 1 7 (-69512040913378) true).map Grid.toRows)
private def box27686_15_gram1360_right : Option (Grid 12) := box27686_15_gram1360_rightRows.map Grid.ofRows
private theorem box27686_15_gram1360_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1360_run0 0 0 1 7 (-69512040913378) true = box27686_15_gram1360_right := by decide +kernel

private def box27686_15_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1360_left.bind (run row27686Orientation.signs 5 0x8174817387a184909840))).map Grid.toRows)
private def box27686_15_gram1361_run0 : Option (Grid 12) := box27686_15_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1361_run0_eq : (box27686_15_gram1360_left.bind (run row27686Orientation.signs 5 0x8174817387a184909840)) = box27686_15_gram1361_run0 := by decide +kernel

private theorem box27686_15_gram1361_run : box27686_15_gram1360_left.bind (run row27686Orientation.signs 5 0x8174817387a184909840) = box27686_15_gram1361_run0 :=
  box27686_15_gram1361_run0_eq

def box27686_15_gram1361 : Tree 12 := .close 5 0x8174817387a184909840
private theorem box27686_15_gram1361_checked : box27686_15_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1360_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1361_run (by decide +kernel)

private def box27686_15_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1360_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5a685a174b783b183b792b162b28186718261a6217621a48086b996b8b39886756175967285719741862176218490984061a5b193917380737692967287a14081a62184a092a08490a98096b8b39885a797838173a0737692615287a140815271a32184a092a08490a9809840862084a78173a073807375a170814081a471a371a2718271973187317031))).map Grid.toRows)
private def box27686_15_gram1362_run0 : Option (Grid 12) := box27686_15_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1362_run0_eq : (box27686_15_gram1360_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5a685a174b783b183b792b162b28186718261a6217621a48086b996b8b39886756175967285719741862176218490984061a5b193917380737692967287a14081a62184a092a08490a98096b8b39885a797838173a0737692615287a140815271a32184a092a08490a9809840862084a78173a073807375a170814081a471a371a2718271973187317031)) = box27686_15_gram1362_run0 := by decide +kernel

private def box27686_15_gram1362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1362_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5a685a174b783b183b792b162b28186718261a6217621a48086b996b8b39886756175967285719741862176218490984061a5b193917380737692967287a14081a62184a092a08490a980))).map Grid.toRows)
private def box27686_15_gram1362_run32 : Option (Grid 12) := box27686_15_gram1362_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1362_run32_eq : (box27686_15_gram1362_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5a685a174b783b183b792b162b28186718261a6217621a48086b996b8b39886756175967285719741862176218490984061a5b193917380737692967287a14081a62184a092a08490a980)) = box27686_15_gram1362_run32 := by decide +kernel

private def box27686_15_gram1362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1362_run32.bind (run row27686Orientation.signs 8 0x81b6b17661a5a685a174b783b183b792))).map Grid.toRows)
private def box27686_15_gram1362_run64 : Option (Grid 12) := box27686_15_gram1362_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1362_run64_eq : (box27686_15_gram1362_run32.bind (run row27686Orientation.signs 8 0x81b6b17661a5a685a174b783b183b792)) = box27686_15_gram1362_run64 := by decide +kernel

private theorem box27686_15_gram1362_run : box27686_15_gram1360_right.bind (run row27686Orientation.signs 72 0x81b6b17661a5a685a174b783b183b792b162b28186718261a6217621a48086b996b8b39886756175967285719741862176218490984061a5b193917380737692967287a14081a62184a092a08490a98096b8b39885a797838173a0737692615287a140815271a32184a092a08490a9809840862084a78173a073807375a170814081a471a371a2718271973187317031) = box27686_15_gram1362_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x81b6b17661a5a685a174b783b183b792b162b28186718261a6217621a48086b996b8b39886756175967285719741862176218490984061a5b193917380737692967287a14081a62184a092a08490a98096b8b39885a797838173a0737692615287a140815271a32184a092a08490a9809840862084a78173a073807375a170814081a471a371a2718271973187317031 box27686_15_gram1362_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x81b6b17661a5a685a174b783b183b792b162b28186718261a6217621a48086b996b8b39886756175967285719741862176218490984061a5b193917380737692967287a14081a62184a092a08490a980 box27686_15_gram1362_run32_eq (box27686_15_gram1362_run64_eq))

def box27686_15_gram1362 : Tree 12 := .close 72 0x81b6b17661a5a685a174b783b183b792b162b28186718261a6217621a48086b996b8b39886756175967285719741862176218490984061a5b193917380737692967287a14081a62184a092a08490a98096b8b39885a797838173a0737692615287a140815271a32184a092a08490a9809840862084a78173a073807375a170814081a471a371a2718271973187317031
private theorem box27686_15_gram1362_checked : box27686_15_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1360_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1362_run (by decide +kernel)

def box27686_15_gram1360 : Tree 12 := .split 18 0x807387a1408192318490984084a79173817387a1a0518073507387a275a182a1a471a271 1 7 (-69512040913378) box27686_15_gram1361 box27686_15_gram1362
private theorem box27686_15_gram1360_checked : box27686_15_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1358_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1360_run box27686_15_gram1360_left_eq box27686_15_gram1360_right_eq box27686_15_gram1361_checked box27686_15_gram1362_checked

def box27686_15_gram1358 : Tree 12 := .split 2 0x82737031 1 10 (91084123580941) box27686_15_gram1359 box27686_15_gram1360
private theorem box27686_15_gram1358_checked : box27686_15_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1357_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1358_run box27686_15_gram1358_left_eq box27686_15_gram1358_right_eq box27686_15_gram1359_checked box27686_15_gram1360_checked

private def box27686_15_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1357_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_15_gram1363_run0 : Option (Grid 12) := box27686_15_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1363_run0_eq : (box27686_15_gram1357_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_15_gram1363_run0 := by decide +kernel

private theorem box27686_15_gram1363_run : box27686_15_gram1357_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_15_gram1363_run0 :=
  box27686_15_gram1363_run0_eq

def box27686_15_gram1363 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_15_gram1363_checked : box27686_15_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1357_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1363_run (by decide +kernel)

def box27686_15_gram1357 : Tree 12 := .split 14 0x60212130321021303210a27321303210923021308471327187317531 3 7 (135033378750147) box27686_15_gram1358 box27686_15_gram1363
theorem box27686_15_gram1357_checked : box27686_15_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1356_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1357_run box27686_15_gram1357_left_eq box27686_15_gram1357_right_eq box27686_15_gram1358_checked box27686_15_gram1363_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
