module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram850_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_4_gram904_run0 : Option (Grid 12) := box27686_4_gram904_run0Rows.map Grid.ofRows
private theorem box27686_4_gram904_run0_eq : (box27686_4_gram850_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_4_gram904_run0 := by decide +kernel

private theorem box27686_4_gram904_run : box27686_4_gram850_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_4_gram904_run0 :=
  box27686_4_gram904_run0_eq

private def box27686_4_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram904_run0 0 0 1 7 (-89687122861637) false).map Grid.toRows)
private def box27686_4_gram904_left : Option (Grid 12) := box27686_4_gram904_leftRows.map Grid.ofRows
private theorem box27686_4_gram904_left_eq : splitChild? row27686Orientation.signs box27686_4_gram904_run0 0 0 1 7 (-89687122861637) false = box27686_4_gram904_left := by decide +kernel

private def box27686_4_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram904_run0 0 0 1 7 (-89687122861637) true).map Grid.toRows)
private def box27686_4_gram904_right : Option (Grid 12) := box27686_4_gram904_rightRows.map Grid.ofRows
private theorem box27686_4_gram904_right_eq : splitChild? row27686Orientation.signs box27686_4_gram904_run0 0 0 1 7 (-89687122861637) true = box27686_4_gram904_right := by decide +kernel

private def box27686_4_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram904_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_4_gram905_run0 : Option (Grid 12) := box27686_4_gram905_run0Rows.map Grid.ofRows
private theorem box27686_4_gram905_run0_eq : (box27686_4_gram904_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_4_gram905_run0 := by decide +kernel

private theorem box27686_4_gram905_run : box27686_4_gram904_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_4_gram905_run0 :=
  box27686_4_gram905_run0_eq

def box27686_4_gram905 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_4_gram905_checked : box27686_4_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram904_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram905_run (by decide +kernel)

private theorem box27686_4_gram906_run : box27686_4_gram904_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram904_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram904_right

private def box27686_4_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram904_right 0 0 3 7 (156297468538858) false).map Grid.toRows)
private def box27686_4_gram906_left : Option (Grid 12) := box27686_4_gram906_leftRows.map Grid.ofRows
private theorem box27686_4_gram906_left_eq : splitChild? row27686Orientation.signs box27686_4_gram904_right 0 0 3 7 (156297468538858) false = box27686_4_gram906_left := by decide +kernel

private def box27686_4_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram904_right 0 0 3 7 (156297468538858) true).map Grid.toRows)
private def box27686_4_gram906_right : Option (Grid 12) := box27686_4_gram906_rightRows.map Grid.ofRows
private theorem box27686_4_gram906_right_eq : splitChild? row27686Orientation.signs box27686_4_gram904_right 0 0 3 7 (156297468538858) true = box27686_4_gram906_right := by decide +kernel

private theorem box27686_4_gram907_run : box27686_4_gram906_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram906_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram906_left

private def box27686_4_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram906_left 0 0 1 10 (157471987160355) false).map Grid.toRows)
private def box27686_4_gram907_left : Option (Grid 12) := box27686_4_gram907_leftRows.map Grid.ofRows
private theorem box27686_4_gram907_left_eq : splitChild? row27686Orientation.signs box27686_4_gram906_left 0 0 1 10 (157471987160355) false = box27686_4_gram907_left := by decide +kernel

private def box27686_4_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram906_left 0 0 1 10 (157471987160355) true).map Grid.toRows)
private def box27686_4_gram907_right : Option (Grid 12) := box27686_4_gram907_rightRows.map Grid.ofRows
private theorem box27686_4_gram907_right_eq : splitChild? row27686Orientation.signs box27686_4_gram906_left 0 0 1 10 (157471987160355) true = box27686_4_gram907_right := by decide +kernel

private theorem box27686_4_gram908_run : box27686_4_gram907_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram907_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram907_left

private def box27686_4_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram907_left 0 0 1 7 (-52720326392762) false).map Grid.toRows)
private def box27686_4_gram908_left : Option (Grid 12) := box27686_4_gram908_leftRows.map Grid.ofRows
private theorem box27686_4_gram908_left_eq : splitChild? row27686Orientation.signs box27686_4_gram907_left 0 0 1 7 (-52720326392762) false = box27686_4_gram908_left := by decide +kernel

private def box27686_4_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram907_left 0 0 1 7 (-52720326392762) true).map Grid.toRows)
private def box27686_4_gram908_right : Option (Grid 12) := box27686_4_gram908_rightRows.map Grid.ofRows
private theorem box27686_4_gram908_right_eq : splitChild? row27686Orientation.signs box27686_4_gram907_left 0 0 1 7 (-52720326392762) true = box27686_4_gram908_right := by decide +kernel

private def box27686_4_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram908_left.bind (run row27686Orientation.signs 10 0x602121303210213032109230213075a132717531))).map Grid.toRows)
private def box27686_4_gram909_run0 : Option (Grid 12) := box27686_4_gram909_run0Rows.map Grid.ofRows
private theorem box27686_4_gram909_run0_eq : (box27686_4_gram908_left.bind (run row27686Orientation.signs 10 0x602121303210213032109230213075a132717531)) = box27686_4_gram909_run0 := by decide +kernel

private theorem box27686_4_gram909_run : box27686_4_gram908_left.bind (run row27686Orientation.signs 10 0x602121303210213032109230213075a132717531) = box27686_4_gram909_run0 :=
  box27686_4_gram909_run0_eq

private def box27686_4_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram909_run0 0 0 3 7 (132090466355364) false).map Grid.toRows)
private def box27686_4_gram909_left : Option (Grid 12) := box27686_4_gram909_leftRows.map Grid.ofRows
private theorem box27686_4_gram909_left_eq : splitChild? row27686Orientation.signs box27686_4_gram909_run0 0 0 3 7 (132090466355364) false = box27686_4_gram909_left := by decide +kernel

private def box27686_4_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram909_run0 0 0 3 7 (132090466355364) true).map Grid.toRows)
private def box27686_4_gram909_right : Option (Grid 12) := box27686_4_gram909_rightRows.map Grid.ofRows
private theorem box27686_4_gram909_right_eq : splitChild? row27686Orientation.signs box27686_4_gram909_run0 0 0 3 7 (132090466355364) true = box27686_4_gram909_right := by decide +kernel

private def box27686_4_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram909_left.bind (run row27686Orientation.signs 5 0x9830a273807350737031))).map Grid.toRows)
private def box27686_4_gram910_run0 : Option (Grid 12) := box27686_4_gram910_run0Rows.map Grid.ofRows
private theorem box27686_4_gram910_run0_eq : (box27686_4_gram909_left.bind (run row27686Orientation.signs 5 0x9830a273807350737031)) = box27686_4_gram910_run0 := by decide +kernel

private theorem box27686_4_gram910_run : box27686_4_gram909_left.bind (run row27686Orientation.signs 5 0x9830a273807350737031) = box27686_4_gram910_run0 :=
  box27686_4_gram910_run0_eq

private def box27686_4_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram910_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram910_left : Option (Grid 12) := box27686_4_gram910_leftRows.map Grid.ofRows
private theorem box27686_4_gram910_left_eq : splitChild? row27686Orientation.signs box27686_4_gram910_run0 0 0 1 10 (133852244287610) false = box27686_4_gram910_left := by decide +kernel

private def box27686_4_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram910_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram910_right : Option (Grid 12) := box27686_4_gram910_rightRows.map Grid.ofRows
private theorem box27686_4_gram910_right_eq : splitChild? row27686Orientation.signs box27686_4_gram910_run0 0 0 1 10 (133852244287610) true = box27686_4_gram910_right := by decide +kernel

private def box27686_4_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram910_left.bind (run row27686Orientation.signs 22 0x42a1a451543143a7a451543143a7a451543143a7a451a351435154315471537143a775a1a471a271a051a941))).map Grid.toRows)
private def box27686_4_gram911_run0 : Option (Grid 12) := box27686_4_gram911_run0Rows.map Grid.ofRows
private theorem box27686_4_gram911_run0_eq : (box27686_4_gram910_left.bind (run row27686Orientation.signs 22 0x42a1a451543143a7a451543143a7a451543143a7a451a351435154315471537143a775a1a471a271a051a941)) = box27686_4_gram911_run0 := by decide +kernel

private theorem box27686_4_gram911_run : box27686_4_gram910_left.bind (run row27686Orientation.signs 22 0x42a1a451543143a7a451543143a7a451543143a7a451a351435154315471537143a775a1a471a271a051a941) = box27686_4_gram911_run0 :=
  box27686_4_gram911_run0_eq

private def box27686_4_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram911_run0 0 0 1 7 (-71203724627200) false).map Grid.toRows)
private def box27686_4_gram911_left : Option (Grid 12) := box27686_4_gram911_leftRows.map Grid.ofRows
private theorem box27686_4_gram911_left_eq : splitChild? row27686Orientation.signs box27686_4_gram911_run0 0 0 1 7 (-71203724627200) false = box27686_4_gram911_left := by decide +kernel

private def box27686_4_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram911_run0 0 0 1 7 (-71203724627200) true).map Grid.toRows)
private def box27686_4_gram911_right : Option (Grid 12) := box27686_4_gram911_rightRows.map Grid.ofRows
private theorem box27686_4_gram911_right_eq : splitChild? row27686Orientation.signs box27686_4_gram911_run0 0 0 1 7 (-71203724627200) true = box27686_4_gram911_right := by decide +kernel

private def box27686_4_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram911_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_4_gram912_run0 : Option (Grid 12) := box27686_4_gram912_run0Rows.map Grid.ofRows
private theorem box27686_4_gram912_run0_eq : (box27686_4_gram911_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_4_gram912_run0 := by decide +kernel

private theorem box27686_4_gram912_run : box27686_4_gram911_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_4_gram912_run0 :=
  box27686_4_gram912_run0_eq

def box27686_4_gram912 : Tree 12 := .close 2 0xa7517531
private theorem box27686_4_gram912_checked : box27686_4_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram911_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram912_run (by decide +kernel)

private def box27686_4_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram911_right.bind (run row27686Orientation.signs 32 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490a480984085a743a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a4906320a37587a3a983a07360725471537143517051403198a0a940a375a0736472a37275a154a1a471a371637153714371a271427170314031))).map Grid.toRows)
private def box27686_4_gram913_run0 : Option (Grid 12) := box27686_4_gram913_run0Rows.map Grid.ofRows
private theorem box27686_4_gram913_run0_eq : (box27686_4_gram911_right.bind (run row27686Orientation.signs 32 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490a480984085a743a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a4906320a37587a3a983a07360725471537143517051403198a0a940a375a0736472a37275a154a1a471a371637153714371a271427170314031)) = box27686_4_gram913_run0 := by decide +kernel

private def box27686_4_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram913_run0.bind (run row27686Orientation.signs 32 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490a480984085a743a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351))).map Grid.toRows)
private def box27686_4_gram913_run32 : Option (Grid 12) := box27686_4_gram913_run32Rows.map Grid.ofRows
private theorem box27686_4_gram913_run32_eq : (box27686_4_gram913_run0.bind (run row27686Orientation.signs 32 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490a480984085a743a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351)) = box27686_4_gram913_run32 := by decide +kernel

private def box27686_4_gram913_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram913_run32.bind (run row27686Orientation.signs 32 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490))).map Grid.toRows)
private def box27686_4_gram913_run64 : Option (Grid 12) := box27686_4_gram913_run64Rows.map Grid.ofRows
private theorem box27686_4_gram913_run64_eq : (box27686_4_gram913_run32.bind (run row27686Orientation.signs 32 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490)) = box27686_4_gram913_run64 := by decide +kernel

private def box27686_4_gram913_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram913_run64.bind (run row27686Orientation.signs 23 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741))).map Grid.toRows)
private def box27686_4_gram913_run96 : Option (Grid 12) := box27686_4_gram913_run96Rows.map Grid.ofRows
private theorem box27686_4_gram913_run96_eq : (box27686_4_gram913_run64.bind (run row27686Orientation.signs 23 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741)) = box27686_4_gram913_run96 := by decide +kernel

private theorem box27686_4_gram913_run : box27686_4_gram911_right.bind (run row27686Orientation.signs 119 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490a480984085a743a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a4906320a37587a3a983a07360725471537143517051403198a0a940a375a0736472a37275a154a1a471a371637153714371a271427170314031) = box27686_4_gram913_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490a480984085a743a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a4906320a37587a3a983a07360725471537143517051403198a0a940a375a0736472a37275a154a1a471a371637153714371a271427170314031 box27686_4_gram913_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490a480984085a743a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351 box27686_4_gram913_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490 box27686_4_gram913_run64_eq (box27686_4_gram913_run96_eq)))

def box27686_4_gram913 : Tree 12 := .close 119 0x21655274618275a154714271754182402130321086b954a782a742a771a5a1742174819391438043967276428741403184a092a08490a980a480a940984043a742a781939783645391438043a35153415431403184a08490a480984043a787a5854380435431403184a082a08490a480984085a743a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a4906320a37587a3a983a07360725471537143517051403198a0a940a375a0736472a37275a154a1a471a371637153714371a271427170314031
private theorem box27686_4_gram913_checked : box27686_4_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram911_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram913_run (by decide +kernel)

def box27686_4_gram911 : Tree 12 := .split 22 0x42a1a451543143a7a451543143a7a451543143a7a451a351435154315471537143a775a1a471a271a051a941 1 7 (-71203724627200) box27686_4_gram912 box27686_4_gram913
private theorem box27686_4_gram911_checked : box27686_4_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram910_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram911_run box27686_4_gram911_left_eq box27686_4_gram911_right_eq box27686_4_gram912_checked box27686_4_gram913_checked

private def box27686_4_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram910_right.bind (run row27686Orientation.signs 2 0x753171a5))).map Grid.toRows)
private def box27686_4_gram914_run0 : Option (Grid 12) := box27686_4_gram914_run0Rows.map Grid.ofRows
private theorem box27686_4_gram914_run0_eq : (box27686_4_gram910_right.bind (run row27686Orientation.signs 2 0x753171a5)) = box27686_4_gram914_run0 := by decide +kernel

private theorem box27686_4_gram914_run : box27686_4_gram910_right.bind (run row27686Orientation.signs 2 0x753171a5) = box27686_4_gram914_run0 :=
  box27686_4_gram914_run0_eq

def box27686_4_gram914 : Tree 12 := .close 2 0x753171a5
private theorem box27686_4_gram914_checked : box27686_4_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram914_run (by decide +kernel)

def box27686_4_gram910 : Tree 12 := .split 5 0x9830a273807350737031 1 10 (133852244287610) box27686_4_gram911 box27686_4_gram914
private theorem box27686_4_gram910_checked : box27686_4_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram909_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram910_run box27686_4_gram910_left_eq box27686_4_gram910_right_eq box27686_4_gram911_checked box27686_4_gram914_checked

private def box27686_4_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram909_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_4_gram915_run0 : Option (Grid 12) := box27686_4_gram915_run0Rows.map Grid.ofRows
private theorem box27686_4_gram915_run0_eq : (box27686_4_gram909_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_4_gram915_run0 := by decide +kernel

private theorem box27686_4_gram915_run : box27686_4_gram909_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_4_gram915_run0 :=
  box27686_4_gram915_run0_eq

def box27686_4_gram915 : Tree 12 := .close 2 0xa1757531
private theorem box27686_4_gram915_checked : box27686_4_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram909_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram915_run (by decide +kernel)

def box27686_4_gram909 : Tree 12 := .split 10 0x602121303210213032109230213075a132717531 3 7 (132090466355364) box27686_4_gram910 box27686_4_gram915
private theorem box27686_4_gram909_checked : box27686_4_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram908_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram909_run box27686_4_gram909_left_eq box27686_4_gram909_right_eq box27686_4_gram910_checked box27686_4_gram915_checked

private theorem box27686_4_gram916_run : box27686_4_gram908_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram908_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram908_right

private def box27686_4_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram908_right 0 0 3 7 (132090466355364) false).map Grid.toRows)
private def box27686_4_gram916_left : Option (Grid 12) := box27686_4_gram916_leftRows.map Grid.ofRows
private theorem box27686_4_gram916_left_eq : splitChild? row27686Orientation.signs box27686_4_gram908_right 0 0 3 7 (132090466355364) false = box27686_4_gram916_left := by decide +kernel

private def box27686_4_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram908_right 0 0 3 7 (132090466355364) true).map Grid.toRows)
private def box27686_4_gram916_right : Option (Grid 12) := box27686_4_gram916_rightRows.map Grid.ofRows
private theorem box27686_4_gram916_right_eq : splitChild? row27686Orientation.signs box27686_4_gram908_right 0 0 3 7 (132090466355364) true = box27686_4_gram916_right := by decide +kernel

private theorem box27686_4_gram917_run : box27686_4_gram916_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram916_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram916_left

private def box27686_4_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram916_left 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram917_left : Option (Grid 12) := box27686_4_gram917_leftRows.map Grid.ofRows
private theorem box27686_4_gram917_left_eq : splitChild? row27686Orientation.signs box27686_4_gram916_left 0 0 1 10 (133852244287610) false = box27686_4_gram917_left := by decide +kernel

private def box27686_4_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram916_left 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram917_right : Option (Grid 12) := box27686_4_gram917_rightRows.map Grid.ofRows
private theorem box27686_4_gram917_right_eq : splitChild? row27686Orientation.signs box27686_4_gram916_left 0 0 1 10 (133852244287610) true = box27686_4_gram917_right := by decide +kernel

private theorem box27686_4_gram918_run : box27686_4_gram917_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram917_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram917_left

private def box27686_4_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram917_left 0 0 1 7 (-34236928158324) false).map Grid.toRows)
private def box27686_4_gram918_left : Option (Grid 12) := box27686_4_gram918_leftRows.map Grid.ofRows
private theorem box27686_4_gram918_left_eq : splitChild? row27686Orientation.signs box27686_4_gram917_left 0 0 1 7 (-34236928158324) false = box27686_4_gram918_left := by decide +kernel

private def box27686_4_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram917_left 0 0 1 7 (-34236928158324) true).map Grid.toRows)
private def box27686_4_gram918_right : Option (Grid 12) := box27686_4_gram918_rightRows.map Grid.ofRows
private theorem box27686_4_gram918_right_eq : splitChild? row27686Orientation.signs box27686_4_gram917_left 0 0 1 7 (-34236928158324) true = box27686_4_gram918_right := by decide +kernel

private def box27686_4_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram918_left.bind (run row27686Orientation.signs 15 0xa2713270923021303210a0517051213032a7a273507375a1a471a3717031))).map Grid.toRows)
private def box27686_4_gram919_run0 : Option (Grid 12) := box27686_4_gram919_run0Rows.map Grid.ofRows
private theorem box27686_4_gram919_run0_eq : (box27686_4_gram918_left.bind (run row27686Orientation.signs 15 0xa2713270923021303210a0517051213032a7a273507375a1a471a3717031)) = box27686_4_gram919_run0 := by decide +kernel

private theorem box27686_4_gram919_run : box27686_4_gram918_left.bind (run row27686Orientation.signs 15 0xa2713270923021303210a0517051213032a7a273507375a1a471a3717031) = box27686_4_gram919_run0 :=
  box27686_4_gram919_run0_eq

private def box27686_4_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram919_run0 0 0 3 7 (119986965263617) false).map Grid.toRows)
private def box27686_4_gram919_left : Option (Grid 12) := box27686_4_gram919_leftRows.map Grid.ofRows
private theorem box27686_4_gram919_left_eq : splitChild? row27686Orientation.signs box27686_4_gram919_run0 0 0 3 7 (119986965263617) false = box27686_4_gram919_left := by decide +kernel

private def box27686_4_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram919_run0 0 0 3 7 (119986965263617) true).map Grid.toRows)
private def box27686_4_gram919_right : Option (Grid 12) := box27686_4_gram919_rightRows.map Grid.ofRows
private theorem box27686_4_gram919_right_eq : splitChild? row27686Orientation.signs box27686_4_gram919_run0 0 0 3 7 (119986965263617) true = box27686_4_gram919_right := by decide +kernel

private def box27686_4_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram919_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270))).map Grid.toRows)
private def box27686_4_gram920_run0 : Option (Grid 12) := box27686_4_gram920_run0Rows.map Grid.ofRows
private theorem box27686_4_gram920_run0_eq : (box27686_4_gram919_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270)) = box27686_4_gram920_run0 := by decide +kernel

private theorem box27686_4_gram920_run : box27686_4_gram919_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270) = box27686_4_gram920_run0 :=
  box27686_4_gram920_run0_eq

private def box27686_4_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram920_run0 0 0 1 10 (122042372851237) false).map Grid.toRows)
private def box27686_4_gram920_left : Option (Grid 12) := box27686_4_gram920_leftRows.map Grid.ofRows
private theorem box27686_4_gram920_left_eq : splitChild? row27686Orientation.signs box27686_4_gram920_run0 0 0 1 10 (122042372851237) false = box27686_4_gram920_left := by decide +kernel

private def box27686_4_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram920_run0 0 0 1 10 (122042372851237) true).map Grid.toRows)
private def box27686_4_gram920_right : Option (Grid 12) := box27686_4_gram920_rightRows.map Grid.ofRows
private theorem box27686_4_gram920_right_eq : splitChild? row27686Orientation.signs box27686_4_gram920_run0 0 0 1 10 (122042372851237) true = box27686_4_gram920_right := by decide +kernel

private def box27686_4_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram920_left.bind (run row27686Orientation.signs 32 0x42a781937692408184a092a08490a980a480a94091749783807387a14081873184a08490819391749783807387a181939174978387a181939174978387a1a2718731403121308193a0515031327091749783914353717051983084a743a7807387a175a1a471a371))).map Grid.toRows)
private def box27686_4_gram921_run0 : Option (Grid 12) := box27686_4_gram921_run0Rows.map Grid.ofRows
private theorem box27686_4_gram921_run0_eq : (box27686_4_gram920_left.bind (run row27686Orientation.signs 32 0x42a781937692408184a092a08490a980a480a94091749783807387a14081873184a08490819391749783807387a181939174978387a181939174978387a1a2718731403121308193a0515031327091749783914353717051983084a743a7807387a175a1a471a371)) = box27686_4_gram921_run0 := by decide +kernel

private def box27686_4_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram921_run0.bind (run row27686Orientation.signs 20 0x42a781937692408184a092a08490a980a480a94091749783807387a14081873184a0849081939174))).map Grid.toRows)
private def box27686_4_gram921_run32 : Option (Grid 12) := box27686_4_gram921_run32Rows.map Grid.ofRows
private theorem box27686_4_gram921_run32_eq : (box27686_4_gram921_run0.bind (run row27686Orientation.signs 20 0x42a781937692408184a092a08490a980a480a94091749783807387a14081873184a0849081939174)) = box27686_4_gram921_run32 := by decide +kernel

private theorem box27686_4_gram921_run : box27686_4_gram920_left.bind (run row27686Orientation.signs 52 0x42a781937692408184a092a08490a980a480a94091749783807387a14081873184a08490819391749783807387a181939174978387a181939174978387a1a2718731403121308193a0515031327091749783914353717051983084a743a7807387a175a1a471a371) = box27686_4_gram921_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x42a781937692408184a092a08490a980a480a94091749783807387a14081873184a08490819391749783807387a181939174978387a181939174978387a1a2718731403121308193a0515031327091749783914353717051983084a743a7807387a175a1a471a371 box27686_4_gram921_run0_eq (box27686_4_gram921_run32_eq)

private def box27686_4_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram921_run32 0 0 1 7 (-43478627275543) false).map Grid.toRows)
private def box27686_4_gram921_left : Option (Grid 12) := box27686_4_gram921_leftRows.map Grid.ofRows
private theorem box27686_4_gram921_left_eq : splitChild? row27686Orientation.signs box27686_4_gram921_run32 0 0 1 7 (-43478627275543) false = box27686_4_gram921_left := by decide +kernel

private def box27686_4_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram921_run32 0 0 1 7 (-43478627275543) true).map Grid.toRows)
private def box27686_4_gram921_right : Option (Grid 12) := box27686_4_gram921_rightRows.map Grid.ofRows
private theorem box27686_4_gram921_right_eq : splitChild? row27686Orientation.signs box27686_4_gram921_run32 0 0 1 7 (-43478627275543) true = box27686_4_gram921_right := by decide +kernel

private def box27686_4_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram921_left.bind (run row27686Orientation.signs 32 0x81626152864252a18271527182a021a0648086b9a0842174a073807396726472607287a175a14081a4718471a371a271427197418741703192a042a08490a9809840))).map Grid.toRows)
private def box27686_4_gram922_run0 : Option (Grid 12) := box27686_4_gram922_run0Rows.map Grid.ofRows
private theorem box27686_4_gram922_run0_eq : (box27686_4_gram921_left.bind (run row27686Orientation.signs 32 0x81626152864252a18271527182a021a0648086b9a0842174a073807396726472607287a175a14081a4718471a371a271427197418741703192a042a08490a9809840)) = box27686_4_gram922_run0 := by decide +kernel

private def box27686_4_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram922_run0.bind (run row27686Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27686_4_gram922_run32 : Option (Grid 12) := box27686_4_gram922_run32Rows.map Grid.ofRows
private theorem box27686_4_gram922_run32_eq : (box27686_4_gram922_run0.bind (run row27686Orientation.signs 1 0x8162)) = box27686_4_gram922_run32 := by decide +kernel

private theorem box27686_4_gram922_run : box27686_4_gram921_left.bind (run row27686Orientation.signs 33 0x81626152864252a18271527182a021a0648086b9a0842174a073807396726472607287a175a14081a4718471a371a271427197418741703192a042a08490a9809840) = box27686_4_gram922_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x81626152864252a18271527182a021a0648086b9a0842174a073807396726472607287a175a14081a4718471a371a271427197418741703192a042a08490a9809840 box27686_4_gram922_run0_eq (box27686_4_gram922_run32_eq)

def box27686_4_gram922 : Tree 12 := .close 33 0x81626152864252a18271527182a021a0648086b9a0842174a073807396726472607287a175a14081a4718471a371a271427197418741703192a042a08490a9809840
private theorem box27686_4_gram922_checked : box27686_4_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram921_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram922_run (by decide +kernel)

private def box27686_4_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram921_right.bind (run row27686Orientation.signs 17 0x8162615252a18271527182302130321086b932a721a7967275a1a371a27197319840))).map Grid.toRows)
private def box27686_4_gram923_run0 : Option (Grid 12) := box27686_4_gram923_run0Rows.map Grid.ofRows
private theorem box27686_4_gram923_run0_eq : (box27686_4_gram921_right.bind (run row27686Orientation.signs 17 0x8162615252a18271527182302130321086b932a721a7967275a1a371a27197319840)) = box27686_4_gram923_run0 := by decide +kernel

private theorem box27686_4_gram923_run : box27686_4_gram921_right.bind (run row27686Orientation.signs 17 0x8162615252a18271527182302130321086b932a721a7967275a1a371a27197319840) = box27686_4_gram923_run0 :=
  box27686_4_gram923_run0_eq

def box27686_4_gram923 : Tree 12 := .close 17 0x8162615252a18271527182302130321086b932a721a7967275a1a371a27197319840
private theorem box27686_4_gram923_checked : box27686_4_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram921_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram923_run (by decide +kernel)

def box27686_4_gram921 : Tree 12 := .split 52 0x42a781937692408184a092a08490a980a480a94091749783807387a14081873184a08490819391749783807387a181939174978387a181939174978387a1a2718731403121308193a0515031327091749783914353717051983084a743a7807387a175a1a471a371 1 7 (-43478627275543) box27686_4_gram922 box27686_4_gram923
private theorem box27686_4_gram921_checked : box27686_4_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram920_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram921_run box27686_4_gram921_left_eq box27686_4_gram921_right_eq box27686_4_gram922_checked box27686_4_gram923_checked

private def box27686_4_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram920_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_4_gram924_run0 : Option (Grid 12) := box27686_4_gram924_run0Rows.map Grid.ofRows
private theorem box27686_4_gram924_run0_eq : (box27686_4_gram920_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271)) = box27686_4_gram924_run0 := by decide +kernel

private theorem box27686_4_gram924_run : box27686_4_gram920_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271) = box27686_4_gram924_run0 :=
  box27686_4_gram924_run0_eq

def box27686_4_gram924 : Tree 12 := .close 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_4_gram924_checked : box27686_4_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram920_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram924_run (by decide +kernel)

def box27686_4_gram920 : Tree 12 := .split 5 0x213032a7a37170313270 1 10 (122042372851237) box27686_4_gram921 box27686_4_gram924
private theorem box27686_4_gram920_checked : box27686_4_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram919_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram920_run box27686_4_gram920_left_eq box27686_4_gram920_right_eq box27686_4_gram921_checked box27686_4_gram924_checked

private def box27686_4_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram919_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637595718621762182a098402130321061a580739753914387a29571a2714031a62184a082a08490984021306320321043a7a0738073975387a2a372615282a19571a271527195415231403182a032708230213084a743a732a7a07380739143a371537143719731873175317031))).map Grid.toRows)
private def box27686_4_gram925_run0 : Option (Grid 12) := box27686_4_gram925_run0Rows.map Grid.ofRows
private theorem box27686_4_gram925_run0_eq : (box27686_4_gram919_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637595718621762182a098402130321061a580739753914387a29571a2714031a62184a082a08490984021306320321043a7a0738073975387a2a372615282a19571a271527195415231403182a032708230213084a743a732a7a07380739143a371537143719731873175317031)) = box27686_4_gram925_run0 := by decide +kernel

private def box27686_4_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram925_run0.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69675637595718621762182a098402130321061a580739753914387a29571a2714031a62184a082a08490984021306320))).map Grid.toRows)
private def box27686_4_gram925_run32 : Option (Grid 12) := box27686_4_gram925_run32Rows.map Grid.ofRows
private theorem box27686_4_gram925_run32_eq : (box27686_4_gram925_run0.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69675637595718621762182a098402130321061a580739753914387a29571a2714031a62184a082a08490984021306320)) = box27686_4_gram925_run32 := by decide +kernel

private theorem box27686_4_gram925_run : box27686_4_gram919_right.bind (run row27686Orientation.signs 60 0x63b996b8b39898b69675637595718621762182a098402130321061a580739753914387a29571a2714031a62184a082a08490984021306320321043a7a0738073975387a2a372615282a19571a271527195415231403182a032708230213084a743a732a7a07380739143a371537143719731873175317031) = box27686_4_gram925_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63b996b8b39898b69675637595718621762182a098402130321061a580739753914387a29571a2714031a62184a082a08490984021306320321043a7a0738073975387a2a372615282a19571a271527195415231403182a032708230213084a743a732a7a07380739143a371537143719731873175317031 box27686_4_gram925_run0_eq (box27686_4_gram925_run32_eq)

def box27686_4_gram925 : Tree 12 := .close 60 0x63b996b8b39898b69675637595718621762182a098402130321061a580739753914387a29571a2714031a62184a082a08490984021306320321043a7a0738073975387a2a372615282a19571a271527195415231403182a032708230213084a743a732a7a07380739143a371537143719731873175317031
private theorem box27686_4_gram925_checked : box27686_4_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram919_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram925_run (by decide +kernel)

def box27686_4_gram919 : Tree 12 := .split 15 0xa2713270923021303210a0517051213032a7a273507375a1a471a3717031 3 7 (119986965263617) box27686_4_gram920 box27686_4_gram925
private theorem box27686_4_gram919_checked : box27686_4_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram918_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram919_run box27686_4_gram919_left_eq box27686_4_gram919_right_eq box27686_4_gram920_checked box27686_4_gram925_checked

private def box27686_4_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram918_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_4_gram926_run0 : Option (Grid 12) := box27686_4_gram926_run0Rows.map Grid.ofRows
private theorem box27686_4_gram926_run0_eq : (box27686_4_gram918_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_4_gram926_run0 := by decide +kernel

private theorem box27686_4_gram926_run : box27686_4_gram918_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_4_gram926_run0 :=
  box27686_4_gram926_run0_eq

def box27686_4_gram926 : Tree 12 := .close 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_4_gram926_checked : box27686_4_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram918_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram926_run (by decide +kernel)

def box27686_4_gram918 : Tree 12 := .split 0 0x0 1 7 (-34236928158324) box27686_4_gram919 box27686_4_gram926
private theorem box27686_4_gram918_checked : box27686_4_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram917_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram918_run box27686_4_gram918_left_eq box27686_4_gram918_right_eq box27686_4_gram919_checked box27686_4_gram926_checked

private def box27686_4_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram917_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351))).map Grid.toRows)
private def box27686_4_gram927_run0 : Option (Grid 12) := box27686_4_gram927_run0Rows.map Grid.ofRows
private theorem box27686_4_gram927_run0_eq : (box27686_4_gram917_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351)) = box27686_4_gram927_run0 := by decide +kernel

private theorem box27686_4_gram927_run : box27686_4_gram917_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351) = box27686_4_gram927_run0 :=
  box27686_4_gram927_run0_eq

private def box27686_4_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram927_run0 0 0 1 7 (-34236928158324) false).map Grid.toRows)
private def box27686_4_gram927_left : Option (Grid 12) := box27686_4_gram927_leftRows.map Grid.ofRows
private theorem box27686_4_gram927_left_eq : splitChild? row27686Orientation.signs box27686_4_gram927_run0 0 0 1 7 (-34236928158324) false = box27686_4_gram927_left := by decide +kernel

private def box27686_4_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram927_run0 0 0 1 7 (-34236928158324) true).map Grid.toRows)
private def box27686_4_gram927_right : Option (Grid 12) := box27686_4_gram927_rightRows.map Grid.ofRows
private theorem box27686_4_gram927_right_eq : splitChild? row27686Orientation.signs box27686_4_gram927_run0 0 0 1 7 (-34236928158324) true = box27686_4_gram927_right := by decide +kernel

private def box27686_4_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram927_left.bind (run row27686Orientation.signs 9 0x10a3a372a2712130321021a7a27121303210))).map Grid.toRows)
private def box27686_4_gram928_run0 : Option (Grid 12) := box27686_4_gram928_run0Rows.map Grid.ofRows
private theorem box27686_4_gram928_run0_eq : (box27686_4_gram927_left.bind (run row27686Orientation.signs 9 0x10a3a372a2712130321021a7a27121303210)) = box27686_4_gram928_run0 := by decide +kernel

private theorem box27686_4_gram928_run : box27686_4_gram927_left.bind (run row27686Orientation.signs 9 0x10a3a372a2712130321021a7a27121303210) = box27686_4_gram928_run0 :=
  box27686_4_gram928_run0_eq

def box27686_4_gram928 : Tree 12 := .close 9 0x10a3a372a2712130321021a7a27121303210
private theorem box27686_4_gram928_checked : box27686_4_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram927_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram928_run (by decide +kernel)

private def box27686_4_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram927_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_4_gram929_run0 : Option (Grid 12) := box27686_4_gram929_run0Rows.map Grid.ofRows
private theorem box27686_4_gram929_run0_eq : (box27686_4_gram927_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_4_gram929_run0 := by decide +kernel

private theorem box27686_4_gram929_run : box27686_4_gram927_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_4_gram929_run0 :=
  box27686_4_gram929_run0_eq

def box27686_4_gram929 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_4_gram929_checked : box27686_4_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram927_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram929_run (by decide +kernel)

def box27686_4_gram927 : Tree 12 := .split 6 0x21303210213032a7a273a351 1 7 (-34236928158324) box27686_4_gram928 box27686_4_gram929
private theorem box27686_4_gram927_checked : box27686_4_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram917_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram927_run box27686_4_gram927_left_eq box27686_4_gram927_right_eq box27686_4_gram928_checked box27686_4_gram929_checked

def box27686_4_gram917 : Tree 12 := .split 0 0x0 1 10 (133852244287610) box27686_4_gram918 box27686_4_gram927
private theorem box27686_4_gram917_checked : box27686_4_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram916_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram917_run box27686_4_gram917_left_eq box27686_4_gram917_right_eq box27686_4_gram918_checked box27686_4_gram927_checked

private def box27686_4_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram916_right.bind (run row27686Orientation.signs 32 0x32a75043a271a3212130321043a732a7a372a271a4515431a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a27321303210213032a78273))).map Grid.toRows)
private def box27686_4_gram930_run0 : Option (Grid 12) := box27686_4_gram930_run0Rows.map Grid.ofRows
private theorem box27686_4_gram930_run0_eq : (box27686_4_gram916_right.bind (run row27686Orientation.signs 32 0x32a75043a271a3212130321043a732a7a372a271a4515431a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a27321303210213032a78273)) = box27686_4_gram930_run0 := by decide +kernel

private def box27686_4_gram930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram930_run0.bind (run row27686Orientation.signs 16 0x32a75043a271a3212130321043a732a7a372a271a4515431a3212130321032a7))).map Grid.toRows)
private def box27686_4_gram930_run32 : Option (Grid 12) := box27686_4_gram930_run32Rows.map Grid.ofRows
private theorem box27686_4_gram930_run32_eq : (box27686_4_gram930_run0.bind (run row27686Orientation.signs 16 0x32a75043a271a3212130321043a732a7a372a271a4515431a3212130321032a7)) = box27686_4_gram930_run32 := by decide +kernel

private theorem box27686_4_gram930_run : box27686_4_gram916_right.bind (run row27686Orientation.signs 48 0x32a75043a271a3212130321043a732a7a372a271a4515431a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a27321303210213032a78273) = box27686_4_gram930_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x32a75043a271a3212130321043a732a7a372a271a4515431a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a27321303210213032a78273 box27686_4_gram930_run0_eq (box27686_4_gram930_run32_eq)

private def box27686_4_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram930_run32 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram930_left : Option (Grid 12) := box27686_4_gram930_leftRows.map Grid.ofRows
private theorem box27686_4_gram930_left_eq : splitChild? row27686Orientation.signs box27686_4_gram930_run32 0 0 1 10 (133852244287610) false = box27686_4_gram930_left := by decide +kernel

private def box27686_4_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram930_run32 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram930_right : Option (Grid 12) := box27686_4_gram930_rightRows.map Grid.ofRows
private theorem box27686_4_gram930_right_eq : splitChild? row27686Orientation.signs box27686_4_gram930_run32 0 0 1 10 (133852244287610) true = box27686_4_gram930_right := by decide +kernel

private def box27686_4_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram930_left.bind (run row27686Orientation.signs 32 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372a03282a152a1a2714051543150317621a321532198a04390a94082302130321043a732a78073765387a270a2a37263526152a032703282a152a1a2718271a4514051a9415431523150318721a3215321823021306320321043a732a787a39143a37252a1a271a321a02160212130321032a775a154a1a271a051a32121303210))).map Grid.toRows)
private def box27686_4_gram931_run0 : Option (Grid 12) := box27686_4_gram931_run0Rows.map Grid.ofRows
private theorem box27686_4_gram931_run0_eq : (box27686_4_gram930_left.bind (run row27686Orientation.signs 32 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372a03282a152a1a2714051543150317621a321532198a04390a94082302130321043a732a78073765387a270a2a37263526152a032703282a152a1a2718271a4514051a9415431523150318721a3215321823021306320321043a732a787a39143a37252a1a271a321a02160212130321032a775a154a1a271a051a32121303210)) = box27686_4_gram931_run0 := by decide +kernel

private def box27686_4_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram931_run0.bind (run row27686Orientation.signs 32 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372a03282a152a1a2714051543150317621a321532198a04390a94082302130321043a732a78073765387a270a2a37263526152a032703282a152a1a2718271a451))).map Grid.toRows)
private def box27686_4_gram931_run32 : Option (Grid 12) := box27686_4_gram931_run32Rows.map Grid.ofRows
private theorem box27686_4_gram931_run32_eq : (box27686_4_gram931_run0.bind (run row27686Orientation.signs 32 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372a03282a152a1a2714051543150317621a321532198a04390a94082302130321043a732a78073765387a270a2a37263526152a032703282a152a1a2718271a451)) = box27686_4_gram931_run32 := by decide +kernel

private def box27686_4_gram931_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram931_run32.bind (run row27686Orientation.signs 24 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372))).map Grid.toRows)
private def box27686_4_gram931_run64 : Option (Grid 12) := box27686_4_gram931_run64Rows.map Grid.ofRows
private theorem box27686_4_gram931_run64_eq : (box27686_4_gram931_run32.bind (run row27686Orientation.signs 24 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372)) = box27686_4_gram931_run64 := by decide +kernel

private theorem box27686_4_gram931_run : box27686_4_gram930_left.bind (run row27686Orientation.signs 88 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372a03282a152a1a2714051543150317621a321532198a04390a94082302130321043a732a78073765387a270a2a37263526152a032703282a152a1a2718271a4514051a9415431523150318721a3215321823021306320321043a732a787a39143a37252a1a271a321a02160212130321032a775a154a1a271a051a32121303210) = box27686_4_gram931_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372a03282a152a1a2714051543150317621a321532198a04390a94082302130321043a732a78073765387a270a2a37263526152a032703282a152a1a2718271a4514051a9415431523150318721a3215321823021306320321043a732a787a39143a37252a1a271a321a02160212130321032a775a154a1a271a051a32121303210 box27686_4_gram931_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372a03282a152a1a2714051543150317621a321532198a04390a94082302130321043a732a78073765387a270a2a37263526152a032703282a152a1a2718271a451 box27686_4_gram931_run32_eq (box27686_4_gram931_run64_eq))

def box27686_4_gram931 : Tree 12 := .close 88 0x96b898b6967597539541543186217621532198a0a94082302130321043a732a7617582a3a9838073914387a270a2a372a03282a152a1a2714051543150317621a321532198a04390a94082302130321043a732a78073765387a270a2a37263526152a032703282a152a1a2718271a4514051a9415431523150318721a3215321823021306320321043a732a787a39143a37252a1a271a321a02160212130321032a775a154a1a271a051a32121303210
private theorem box27686_4_gram931_checked : box27686_4_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram930_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram931_run (by decide +kernel)

private def box27686_4_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram930_right.bind (run row27686Orientation.signs 18 0xa5415431a421432142302130321043a742a732a7a37254a1a271a451a351543140312130))).map Grid.toRows)
private def box27686_4_gram932_run0 : Option (Grid 12) := box27686_4_gram932_run0Rows.map Grid.ofRows
private theorem box27686_4_gram932_run0_eq : (box27686_4_gram930_right.bind (run row27686Orientation.signs 18 0xa5415431a421432142302130321043a742a732a7a37254a1a271a451a351543140312130)) = box27686_4_gram932_run0 := by decide +kernel

private theorem box27686_4_gram932_run : box27686_4_gram930_right.bind (run row27686Orientation.signs 18 0xa5415431a421432142302130321043a742a732a7a37254a1a271a451a351543140312130) = box27686_4_gram932_run0 :=
  box27686_4_gram932_run0_eq

def box27686_4_gram932 : Tree 12 := .close 18 0xa5415431a421432142302130321043a742a732a7a37254a1a271a451a351543140312130
private theorem box27686_4_gram932_checked : box27686_4_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram930_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram932_run (by decide +kernel)

def box27686_4_gram930 : Tree 12 := .split 48 0x32a75043a271a3212130321043a732a7a372a271a4515431a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a27321303210213032a78273 1 10 (133852244287610) box27686_4_gram931 box27686_4_gram932
private theorem box27686_4_gram930_checked : box27686_4_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram916_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram930_run box27686_4_gram930_left_eq box27686_4_gram930_right_eq box27686_4_gram931_checked box27686_4_gram932_checked

def box27686_4_gram916 : Tree 12 := .split 0 0x0 3 7 (132090466355364) box27686_4_gram917 box27686_4_gram930
private theorem box27686_4_gram916_checked : box27686_4_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram916_run box27686_4_gram916_left_eq box27686_4_gram916_right_eq box27686_4_gram917_checked box27686_4_gram930_checked

def box27686_4_gram908 : Tree 12 := .split 0 0x0 1 7 (-52720326392762) box27686_4_gram909 box27686_4_gram916
private theorem box27686_4_gram908_checked : box27686_4_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram907_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram908_run box27686_4_gram908_left_eq box27686_4_gram908_right_eq box27686_4_gram909_checked box27686_4_gram916_checked

private def box27686_4_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram907_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_4_gram933_run0 : Option (Grid 12) := box27686_4_gram933_run0Rows.map Grid.ofRows
private theorem box27686_4_gram933_run0_eq : (box27686_4_gram907_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_4_gram933_run0 := by decide +kernel

private theorem box27686_4_gram933_run : box27686_4_gram907_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_4_gram933_run0 :=
  box27686_4_gram933_run0_eq

def box27686_4_gram933 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_4_gram933_checked : box27686_4_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram907_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram933_run (by decide +kernel)

def box27686_4_gram907 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram908 box27686_4_gram933
private theorem box27686_4_gram907_checked : box27686_4_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram906_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram907_run box27686_4_gram907_left_eq box27686_4_gram907_right_eq box27686_4_gram908_checked box27686_4_gram933_checked

private def box27686_4_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram906_right.bind (run row27686Orientation.signs 4 0x713071a570937531))).map Grid.toRows)
private def box27686_4_gram934_run0 : Option (Grid 12) := box27686_4_gram934_run0Rows.map Grid.ofRows
private theorem box27686_4_gram934_run0_eq : (box27686_4_gram906_right.bind (run row27686Orientation.signs 4 0x713071a570937531)) = box27686_4_gram934_run0 := by decide +kernel

private theorem box27686_4_gram934_run : box27686_4_gram906_right.bind (run row27686Orientation.signs 4 0x713071a570937531) = box27686_4_gram934_run0 :=
  box27686_4_gram934_run0_eq

def box27686_4_gram934 : Tree 12 := .close 4 0x713071a570937531
private theorem box27686_4_gram934_checked : box27686_4_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram906_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram934_run (by decide +kernel)

def box27686_4_gram906 : Tree 12 := .split 0 0x0 3 7 (156297468538858) box27686_4_gram907 box27686_4_gram934
private theorem box27686_4_gram906_checked : box27686_4_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram904_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram906_run box27686_4_gram906_left_eq box27686_4_gram906_right_eq box27686_4_gram907_checked box27686_4_gram934_checked

def box27686_4_gram904 : Tree 12 := .split 1 0xa351 1 7 (-89687122861637) box27686_4_gram905 box27686_4_gram906
theorem box27686_4_gram904_checked : box27686_4_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram850_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram904_run box27686_4_gram904_left_eq box27686_4_gram904_right_eq box27686_4_gram905_checked box27686_4_gram906_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
