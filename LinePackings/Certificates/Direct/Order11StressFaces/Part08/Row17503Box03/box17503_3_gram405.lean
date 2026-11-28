module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram404_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_3_gram405_run0 : Option (Grid 11) := box17503_3_gram405_run0Rows.map Grid.ofRows
private theorem box17503_3_gram405_run0_eq : (box17503_3_gram404_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285)) = box17503_3_gram405_run0 := by decide +kernel

private theorem box17503_3_gram405_run : box17503_3_gram404_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285) = box17503_3_gram405_run0 :=
  box17503_3_gram405_run0_eq

private def box17503_3_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram405_run0 0 0 1 8 (146150007504197) false).map Grid.toRows)
private def box17503_3_gram405_left : Option (Grid 11) := box17503_3_gram405_leftRows.map Grid.ofRows
private theorem box17503_3_gram405_left_eq : splitChild? row17503Orientation.signs box17503_3_gram405_run0 0 0 1 8 (146150007504197) false = box17503_3_gram405_left := by decide +kernel

private def box17503_3_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram405_run0 0 0 1 8 (146150007504197) true).map Grid.toRows)
private def box17503_3_gram405_right : Option (Grid 11) := box17503_3_gram405_rightRows.map Grid.ofRows
private theorem box17503_3_gram405_right_eq : splitChild? row17503Orientation.signs box17503_3_gram405_run0 0 0 1 8 (146150007504197) true = box17503_3_gram405_right := by decide +kernel

private theorem box17503_3_gram406_run : box17503_3_gram405_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram405_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram405_left

private def box17503_3_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram405_left 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram406_left : Option (Grid 11) := box17503_3_gram406_leftRows.map Grid.ofRows
private theorem box17503_3_gram406_left_eq : splitChild? row17503Orientation.signs box17503_3_gram405_left 0 0 1 10 (118754469714581) false = box17503_3_gram406_left := by decide +kernel

private def box17503_3_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram405_left 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram406_right : Option (Grid 11) := box17503_3_gram406_rightRows.map Grid.ofRows
private theorem box17503_3_gram406_right_eq : splitChild? row17503Orientation.signs box17503_3_gram405_left 0 0 1 10 (118754469714581) true = box17503_3_gram406_right := by decide +kernel

private theorem box17503_3_gram407_run : box17503_3_gram406_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram406_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram406_left

private def box17503_3_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram406_left 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram407_left : Option (Grid 11) := box17503_3_gram407_leftRows.map Grid.ofRows
private theorem box17503_3_gram407_left_eq : splitChild? row17503Orientation.signs box17503_3_gram406_left 0 0 8 10 (-170209619367750) false = box17503_3_gram407_left := by decide +kernel

private def box17503_3_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram406_left 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram407_right : Option (Grid 11) := box17503_3_gram407_rightRows.map Grid.ofRows
private theorem box17503_3_gram407_right_eq : splitChild? row17503Orientation.signs box17503_3_gram406_left 0 0 8 10 (-170209619367750) true = box17503_3_gram407_right := by decide +kernel

private def box17503_3_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram407_left.bind (run row17503Orientation.signs 4 0x97a1a94191a884a1))).map Grid.toRows)
private def box17503_3_gram408_run0 : Option (Grid 11) := box17503_3_gram408_run0Rows.map Grid.ofRows
private theorem box17503_3_gram408_run0_eq : (box17503_3_gram407_left.bind (run row17503Orientation.signs 4 0x97a1a94191a884a1)) = box17503_3_gram408_run0 := by decide +kernel

private theorem box17503_3_gram408_run : box17503_3_gram407_left.bind (run row17503Orientation.signs 4 0x97a1a94191a884a1) = box17503_3_gram408_run0 :=
  box17503_3_gram408_run0_eq

private def box17503_3_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram408_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram408_left : Option (Grid 11) := box17503_3_gram408_leftRows.map Grid.ofRows
private theorem box17503_3_gram408_left_eq : splitChild? row17503Orientation.signs box17503_3_gram408_run0 0 0 1 8 (121256414159129) false = box17503_3_gram408_left := by decide +kernel

private def box17503_3_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram408_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram408_right : Option (Grid 11) := box17503_3_gram408_rightRows.map Grid.ofRows
private theorem box17503_3_gram408_right_eq : splitChild? row17503Orientation.signs box17503_3_gram408_run0 0 0 1 8 (121256414159129) true = box17503_3_gram408_right := by decide +kernel

private def box17503_3_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram408_left.bind (run row17503Orientation.signs 8 0x2197729692767183976292a172a187212180729682a5a28592818231321071a474a192a17481218084a1a9818031))).map Grid.toRows)
private def box17503_3_gram409_run0 : Option (Grid 11) := box17503_3_gram409_run0Rows.map Grid.ofRows
private theorem box17503_3_gram409_run0_eq : (box17503_3_gram408_left.bind (run row17503Orientation.signs 8 0x2197729692767183976292a172a187212180729682a5a28592818231321071a474a192a17481218084a1a9818031)) = box17503_3_gram409_run0 := by decide +kernel

private def box17503_3_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram409_run0.bind (run row17503Orientation.signs 8 0x2197729692767183976292a172a187212180729682a5a285928182313210))).map Grid.toRows)
private def box17503_3_gram409_run8 : Option (Grid 11) := box17503_3_gram409_run8Rows.map Grid.ofRows
private theorem box17503_3_gram409_run8_eq : (box17503_3_gram409_run0.bind (run row17503Orientation.signs 8 0x2197729692767183976292a172a187212180729682a5a285928182313210)) = box17503_3_gram409_run8 := by decide +kernel

private def box17503_3_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram409_run8.bind (run row17503Orientation.signs 7 0x2197729692767183976292a172a1))).map Grid.toRows)
private def box17503_3_gram409_run16 : Option (Grid 11) := box17503_3_gram409_run16Rows.map Grid.ofRows
private theorem box17503_3_gram409_run16_eq : (box17503_3_gram409_run8.bind (run row17503Orientation.signs 7 0x2197729692767183976292a172a1)) = box17503_3_gram409_run16 := by decide +kernel

private theorem box17503_3_gram409_run : box17503_3_gram408_left.bind (run row17503Orientation.signs 23 0x2197729692767183976292a172a187212180729682a5a28592818231321071a474a192a17481218084a1a9818031) = box17503_3_gram409_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x2197729692767183976292a172a187212180729682a5a28592818231321071a474a192a17481218084a1a9818031 box17503_3_gram409_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x2197729692767183976292a172a187212180729682a5a285928182313210 box17503_3_gram409_run8_eq (box17503_3_gram409_run16_eq))

def box17503_3_gram409 : Tree 11 := .close 23 0x2197729692767183976292a172a187212180729682a5a28592818231321071a474a192a17481218084a1a9818031
private theorem box17503_3_gram409_checked : box17503_3_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram408_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram409_run (by decide +kernel)

private def box17503_3_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram408_right.bind (run row17503Orientation.signs 8 0xa38575a153a85198a38595a353a8a3856194a37175a853a864a7718387a174a193814381a94191a871a47483718387a184a143818031))).map Grid.toRows)
private def box17503_3_gram410_run0 : Option (Grid 11) := box17503_3_gram410_run0Rows.map Grid.ofRows
private theorem box17503_3_gram410_run0_eq : (box17503_3_gram408_right.bind (run row17503Orientation.signs 8 0xa38575a153a85198a38595a353a8a3856194a37175a853a864a7718387a174a193814381a94191a871a47483718387a184a143818031)) = box17503_3_gram410_run0 := by decide +kernel

private def box17503_3_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram410_run0.bind (run row17503Orientation.signs 8 0xa38575a153a85198a38595a353a8a3856194a37175a853a864a7718387a174a193814381a941))).map Grid.toRows)
private def box17503_3_gram410_run8 : Option (Grid 11) := box17503_3_gram410_run8Rows.map Grid.ofRows
private theorem box17503_3_gram410_run8_eq : (box17503_3_gram410_run0.bind (run row17503Orientation.signs 8 0xa38575a153a85198a38595a353a8a3856194a37175a853a864a7718387a174a193814381a941)) = box17503_3_gram410_run8 := by decide +kernel

private def box17503_3_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram410_run8.bind (run row17503Orientation.signs 8 0xa38575a153a85198a38595a353a8a3856194a37175a8))).map Grid.toRows)
private def box17503_3_gram410_run16 : Option (Grid 11) := box17503_3_gram410_run16Rows.map Grid.ofRows
private theorem box17503_3_gram410_run16_eq : (box17503_3_gram410_run8.bind (run row17503Orientation.signs 8 0xa38575a153a85198a38595a353a8a3856194a37175a8)) = box17503_3_gram410_run16 := by decide +kernel

private def box17503_3_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram410_run16.bind (run row17503Orientation.signs 3 0xa38575a153a8))).map Grid.toRows)
private def box17503_3_gram410_run24 : Option (Grid 11) := box17503_3_gram410_run24Rows.map Grid.ofRows
private theorem box17503_3_gram410_run24_eq : (box17503_3_gram410_run16.bind (run row17503Orientation.signs 3 0xa38575a153a8)) = box17503_3_gram410_run24 := by decide +kernel

private theorem box17503_3_gram410_run : box17503_3_gram408_right.bind (run row17503Orientation.signs 27 0xa38575a153a85198a38595a353a8a3856194a37175a853a864a7718387a174a193814381a94191a871a47483718387a184a143818031) = box17503_3_gram410_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa38575a153a85198a38595a353a8a3856194a37175a853a864a7718387a174a193814381a94191a871a47483718387a184a143818031 box17503_3_gram410_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa38575a153a85198a38595a353a8a3856194a37175a853a864a7718387a174a193814381a941 box17503_3_gram410_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa38575a153a85198a38595a353a8a3856194a37175a8 box17503_3_gram410_run16_eq (box17503_3_gram410_run24_eq)))

private def box17503_3_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram410_run24 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram410_left : Option (Grid 11) := box17503_3_gram410_leftRows.map Grid.ofRows
private theorem box17503_3_gram410_left_eq : splitChild? row17503Orientation.signs box17503_3_gram410_run24 0 0 1 10 (105890682301289) false = box17503_3_gram410_left := by decide +kernel

private def box17503_3_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram410_run24 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram410_right : Option (Grid 11) := box17503_3_gram410_rightRows.map Grid.ofRows
private theorem box17503_3_gram410_right_eq : splitChild? row17503Orientation.signs box17503_3_gram410_run24 0 0 1 10 (105890682301289) true = box17503_3_gram410_right := by decide +kernel

private def box17503_3_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram410_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285827392a172a1a2712130321021a97296927697a192a172a1a941))).map Grid.toRows)
private def box17503_3_gram411_run0 : Option (Grid 11) := box17503_3_gram411_run0Rows.map Grid.ofRows
private theorem box17503_3_gram411_run0_eq : (box17503_3_gram410_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285827392a172a1a2712130321021a97296927697a192a172a1a941)) = box17503_3_gram411_run0 := by decide +kernel

private def box17503_3_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram411_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285827392a172a1a2712130))).map Grid.toRows)
private def box17503_3_gram411_run8 : Option (Grid 11) := box17503_3_gram411_run8Rows.map Grid.ofRows
private theorem box17503_3_gram411_run8_eq : (box17503_3_gram411_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285827392a172a1a2712130)) = box17503_3_gram411_run8 := by decide +kernel

private def box17503_3_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram411_run8.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_3_gram411_run16 : Option (Grid 11) := box17503_3_gram411_run16Rows.map Grid.ofRows
private theorem box17503_3_gram411_run16_eq : (box17503_3_gram411_run8.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_3_gram411_run16 := by decide +kernel

private theorem box17503_3_gram411_run : box17503_3_gram410_left.bind (run row17503Orientation.signs 18 0x21a72187729682a5a285827392a172a1a2712130321021a97296927697a192a172a1a941) = box17503_3_gram411_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a72187729682a5a285827392a172a1a2712130321021a97296927697a192a172a1a941 box17503_3_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a72187729682a5a285827392a172a1a2712130 box17503_3_gram411_run8_eq (box17503_3_gram411_run16_eq))

def box17503_3_gram411 : Tree 11 := .close 18 0x21a72187729682a5a285827392a172a1a2712130321021a97296927697a192a172a1a941
private theorem box17503_3_gram411_checked : box17503_3_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram410_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram411_run (by decide +kernel)

private def box17503_3_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram410_right.bind (run row17503Orientation.signs 8 0x90766084605297a19081867165719031703161a991a851a8a69797a491a471a49784508454a3718387a184a174a154a140a1a081a371a941a031))).map Grid.toRows)
private def box17503_3_gram412_run0 : Option (Grid 11) := box17503_3_gram412_run0Rows.map Grid.ofRows
private theorem box17503_3_gram412_run0_eq : (box17503_3_gram410_right.bind (run row17503Orientation.signs 8 0x90766084605297a19081867165719031703161a991a851a8a69797a491a471a49784508454a3718387a184a174a154a140a1a081a371a941a031)) = box17503_3_gram412_run0 := by decide +kernel

private def box17503_3_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram412_run0.bind (run row17503Orientation.signs 8 0x90766084605297a19081867165719031703161a991a851a8a69797a491a471a49784508454a3718387a1))).map Grid.toRows)
private def box17503_3_gram412_run8 : Option (Grid 11) := box17503_3_gram412_run8Rows.map Grid.ofRows
private theorem box17503_3_gram412_run8_eq : (box17503_3_gram412_run0.bind (run row17503Orientation.signs 8 0x90766084605297a19081867165719031703161a991a851a8a69797a491a471a49784508454a3718387a1)) = box17503_3_gram412_run8 := by decide +kernel

private def box17503_3_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram412_run8.bind (run row17503Orientation.signs 8 0x90766084605297a19081867165719031703161a991a851a8a697))).map Grid.toRows)
private def box17503_3_gram412_run16 : Option (Grid 11) := box17503_3_gram412_run16Rows.map Grid.ofRows
private theorem box17503_3_gram412_run16_eq : (box17503_3_gram412_run8.bind (run row17503Orientation.signs 8 0x90766084605297a19081867165719031703161a991a851a8a697)) = box17503_3_gram412_run16 := by decide +kernel

private def box17503_3_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram412_run16.bind (run row17503Orientation.signs 5 0x90766084605297a19081))).map Grid.toRows)
private def box17503_3_gram412_run24 : Option (Grid 11) := box17503_3_gram412_run24Rows.map Grid.ofRows
private theorem box17503_3_gram412_run24_eq : (box17503_3_gram412_run16.bind (run row17503Orientation.signs 5 0x90766084605297a19081)) = box17503_3_gram412_run24 := by decide +kernel

private theorem box17503_3_gram412_run : box17503_3_gram410_right.bind (run row17503Orientation.signs 29 0x90766084605297a19081867165719031703161a991a851a8a69797a491a471a49784508454a3718387a184a174a154a140a1a081a371a941a031) = box17503_3_gram412_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90766084605297a19081867165719031703161a991a851a8a69797a491a471a49784508454a3718387a184a174a154a140a1a081a371a941a031 box17503_3_gram412_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90766084605297a19081867165719031703161a991a851a8a69797a491a471a49784508454a3718387a1 box17503_3_gram412_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90766084605297a19081867165719031703161a991a851a8a697 box17503_3_gram412_run16_eq (box17503_3_gram412_run24_eq)))

def box17503_3_gram412 : Tree 11 := .close 29 0x90766084605297a19081867165719031703161a991a851a8a69797a491a471a49784508454a3718387a184a174a154a140a1a081a371a941a031
private theorem box17503_3_gram412_checked : box17503_3_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram410_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram412_run (by decide +kernel)

def box17503_3_gram410 : Tree 11 := .split 27 0xa38575a153a85198a38595a353a8a3856194a37175a853a864a7718387a174a193814381a94191a871a47483718387a184a143818031 1 10 (105890682301289) box17503_3_gram411 box17503_3_gram412
private theorem box17503_3_gram410_checked : box17503_3_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram408_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram410_run box17503_3_gram410_left_eq box17503_3_gram410_right_eq box17503_3_gram411_checked box17503_3_gram412_checked

def box17503_3_gram408 : Tree 11 := .split 4 0x97a1a94191a884a1 1 8 (121256414159129) box17503_3_gram409 box17503_3_gram410
private theorem box17503_3_gram408_checked : box17503_3_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram407_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram408_run box17503_3_gram408_left_eq box17503_3_gram408_right_eq box17503_3_gram409_checked box17503_3_gram410_checked

private theorem box17503_3_gram413_run : box17503_3_gram407_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram407_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram407_right

private def box17503_3_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram407_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram413_left : Option (Grid 11) := box17503_3_gram413_leftRows.map Grid.ofRows
private theorem box17503_3_gram413_left_eq : splitChild? row17503Orientation.signs box17503_3_gram407_right 0 0 1 8 (121256414159129) false = box17503_3_gram413_left := by decide +kernel

private def box17503_3_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram407_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram413_right : Option (Grid 11) := box17503_3_gram413_rightRows.map Grid.ofRows
private theorem box17503_3_gram413_right_eq : splitChild? row17503Orientation.signs box17503_3_gram407_right 0 0 1 8 (121256414159129) true = box17503_3_gram413_right := by decide +kernel

private def box17503_3_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram413_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9412180729682a5a28591a292a18231218082a5a285823132102180a9818031))).map Grid.toRows)
private def box17503_3_gram414_run0 : Option (Grid 11) := box17503_3_gram414_run0Rows.map Grid.ofRows
private theorem box17503_3_gram414_run0_eq : (box17503_3_gram413_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9412180729682a5a28591a292a18231218082a5a285823132102180a9818031)) = box17503_3_gram414_run0 := by decide +kernel

private def box17503_3_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram414_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9412180729682a5a28591a292a18231))).map Grid.toRows)
private def box17503_3_gram414_run8 : Option (Grid 11) := box17503_3_gram414_run8Rows.map Grid.ofRows
private theorem box17503_3_gram414_run8_eq : (box17503_3_gram414_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9412180729682a5a28591a292a18231)) = box17503_3_gram414_run8 := by decide +kernel

private def box17503_3_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram414_run8.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_3_gram414_run16 : Option (Grid 11) := box17503_3_gram414_run16Rows.map Grid.ofRows
private theorem box17503_3_gram414_run16_eq : (box17503_3_gram414_run8.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_3_gram414_run16 := by decide +kernel

private theorem box17503_3_gram414_run : box17503_3_gram413_left.bind (run row17503Orientation.signs 20 0x927697a192a172a1a9412180729682a5a28591a292a18231218082a5a285823132102180a9818031) = box17503_3_gram414_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927697a192a172a1a9412180729682a5a28591a292a18231218082a5a285823132102180a9818031 box17503_3_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a9412180729682a5a28591a292a18231 box17503_3_gram414_run8_eq (box17503_3_gram414_run16_eq))

def box17503_3_gram414 : Tree 11 := .close 20 0x927697a192a172a1a9412180729682a5a28591a292a18231218082a5a285823132102180a9818031
private theorem box17503_3_gram414_checked : box17503_3_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram413_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram414_run (by decide +kernel)

private def box17503_3_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram413_right.bind (run row17503Orientation.signs 4 0x9381438184a18031))).map Grid.toRows)
private def box17503_3_gram415_run0 : Option (Grid 11) := box17503_3_gram415_run0Rows.map Grid.ofRows
private theorem box17503_3_gram415_run0_eq : (box17503_3_gram413_right.bind (run row17503Orientation.signs 4 0x9381438184a18031)) = box17503_3_gram415_run0 := by decide +kernel

private theorem box17503_3_gram415_run : box17503_3_gram413_right.bind (run row17503Orientation.signs 4 0x9381438184a18031) = box17503_3_gram415_run0 :=
  box17503_3_gram415_run0_eq

private def box17503_3_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram415_run0 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram415_left : Option (Grid 11) := box17503_3_gram415_leftRows.map Grid.ofRows
private theorem box17503_3_gram415_left_eq : splitChild? row17503Orientation.signs box17503_3_gram415_run0 0 0 8 10 (-157345831954458) false = box17503_3_gram415_left := by decide +kernel

private def box17503_3_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram415_run0 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram415_right : Option (Grid 11) := box17503_3_gram415_rightRows.map Grid.ofRows
private theorem box17503_3_gram415_right_eq : splitChild? row17503Orientation.signs box17503_3_gram415_run0 0 0 8 10 (-157345831954458) true = box17503_3_gram415_right := by decide +kernel

private def box17503_3_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram415_left.bind (run row17503Orientation.signs 8 0x403153a84381a371903191a851a8a3857483718387a184a1a081))).map Grid.toRows)
private def box17503_3_gram416_run0 : Option (Grid 11) := box17503_3_gram416_run0Rows.map Grid.ofRows
private theorem box17503_3_gram416_run0_eq : (box17503_3_gram415_left.bind (run row17503Orientation.signs 8 0x403153a84381a371903191a851a8a3857483718387a184a1a081)) = box17503_3_gram416_run0 := by decide +kernel

private def box17503_3_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram416_run0.bind (run row17503Orientation.signs 5 0x403153a84381a3719031))).map Grid.toRows)
private def box17503_3_gram416_run8 : Option (Grid 11) := box17503_3_gram416_run8Rows.map Grid.ofRows
private theorem box17503_3_gram416_run8_eq : (box17503_3_gram416_run0.bind (run row17503Orientation.signs 5 0x403153a84381a3719031)) = box17503_3_gram416_run8 := by decide +kernel

private theorem box17503_3_gram416_run : box17503_3_gram415_left.bind (run row17503Orientation.signs 13 0x403153a84381a371903191a851a8a3857483718387a184a1a081) = box17503_3_gram416_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x403153a84381a371903191a851a8a3857483718387a184a1a081 box17503_3_gram416_run0_eq (box17503_3_gram416_run8_eq)

private def box17503_3_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram416_run8 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram416_left : Option (Grid 11) := box17503_3_gram416_leftRows.map Grid.ofRows
private theorem box17503_3_gram416_left_eq : splitChild? row17503Orientation.signs box17503_3_gram416_run8 0 0 1 10 (105890682301289) false = box17503_3_gram416_left := by decide +kernel

private def box17503_3_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram416_run8 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram416_right : Option (Grid 11) := box17503_3_gram416_rightRows.map Grid.ofRows
private theorem box17503_3_gram416_right_eq : splitChild? row17503Orientation.signs box17503_3_gram416_run8 0 0 1 10 (105890682301289) true = box17503_3_gram416_right := by decide +kernel

private def box17503_3_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram416_left.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a04170314031718387a14381908175a851a871a4504384a174a154a190a1a941a041))).map Grid.toRows)
private def box17503_3_gram417_run0 : Option (Grid 11) := box17503_3_gram417_run0Rows.map Grid.ofRows
private theorem box17503_3_gram417_run0_eq : (box17503_3_gram416_left.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a04170314031718387a14381908175a851a871a4504384a174a154a190a1a941a041)) = box17503_3_gram417_run0 := by decide +kernel

private def box17503_3_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram417_run0.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a04170314031718387a14381908175a851a8))).map Grid.toRows)
private def box17503_3_gram417_run8 : Option (Grid 11) := box17503_3_gram417_run8Rows.map Grid.ofRows
private theorem box17503_3_gram417_run8_eq : (box17503_3_gram417_run0.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a04170314031718387a14381908175a851a8)) = box17503_3_gram417_run8 := by decide +kernel

private def box17503_3_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram417_run8.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a041))).map Grid.toRows)
private def box17503_3_gram417_run16 : Option (Grid 11) := box17503_3_gram417_run16Rows.map Grid.ofRows
private theorem box17503_3_gram417_run16_eq : (box17503_3_gram417_run8.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a041)) = box17503_3_gram417_run16 := by decide +kernel

private def box17503_3_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram417_run16.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a6745183))).map Grid.toRows)
private def box17503_3_gram417_run24 : Option (Grid 11) := box17503_3_gram417_run24Rows.map Grid.ofRows
private theorem box17503_3_gram417_run24_eq : (box17503_3_gram417_run16.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a6745183)) = box17503_3_gram417_run24 := by decide +kernel

private def box17503_3_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram417_run24.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052))).map Grid.toRows)
private def box17503_3_gram417_run32 : Option (Grid 11) := box17503_3_gram417_run32Rows.map Grid.ofRows
private theorem box17503_3_gram417_run32_eq : (box17503_3_gram417_run24.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052)) = box17503_3_gram417_run32 := by decide +kernel

private def box17503_3_gram417_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram417_run32.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062))).map Grid.toRows)
private def box17503_3_gram417_run40 : Option (Grid 11) := box17503_3_gram417_run40Rows.map Grid.ofRows
private theorem box17503_3_gram417_run40_eq : (box17503_3_gram417_run32.bind (run row17503Orientation.signs 8 0x865086306520631061a960a950a8a09690765062)) = box17503_3_gram417_run40 := by decide +kernel

private def box17503_3_gram417_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram417_run40.bind (run row17503Orientation.signs 2 0x86508630))).map Grid.toRows)
private def box17503_3_gram417_run48 : Option (Grid 11) := box17503_3_gram417_run48Rows.map Grid.ofRows
private theorem box17503_3_gram417_run48_eq : (box17503_3_gram417_run40.bind (run row17503Orientation.signs 2 0x86508630)) = box17503_3_gram417_run48 := by decide +kernel

private theorem box17503_3_gram417_run : box17503_3_gram416_left.bind (run row17503Orientation.signs 50 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a04170314031718387a14381908175a851a871a4504384a174a154a190a1a941a041) = box17503_3_gram417_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a04170314031718387a14381908175a851a871a4504384a174a154a190a1a941a041 box17503_3_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a04170314031718387a14381908175a851a8 box17503_3_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a041 box17503_3_gram417_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a6745183 box17503_3_gram417_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052 box17503_3_gram417_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x865086306520631061a960a950a8a09690765062 box17503_3_gram417_run40_eq (box17503_3_gram417_run48_eq))))))

def box17503_3_gram417 : Tree 11 := .close 50 0x865086306520631061a960a950a8a09690765062605260a1a6716571a980612061a96052a671657161a975a1a6716194a674518353a850a864a7a38597a174a1a371a04170314031718387a14381908175a851a871a4504384a174a154a190a1a941a041
private theorem box17503_3_gram417_checked : box17503_3_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram417_run (by decide +kernel)

private def box17503_3_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram416_right.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38597a192a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1))).map Grid.toRows)
private def box17503_3_gram418_run0 : Option (Grid 11) := box17503_3_gram418_run0Rows.map Grid.ofRows
private theorem box17503_3_gram418_run0_eq : (box17503_3_gram416_right.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38597a192a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1)) = box17503_3_gram418_run0 := by decide +kernel

private def box17503_3_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram418_run0.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38597a192a1a371a2717296718397a187a1))).map Grid.toRows)
private def box17503_3_gram418_run8 : Option (Grid 11) := box17503_3_gram418_run8Rows.map Grid.ofRows
private theorem box17503_3_gram418_run8_eq : (box17503_3_gram418_run0.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38597a192a1a371a2717296718397a187a1)) = box17503_3_gram418_run8 := by decide +kernel

private def box17503_3_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram418_run8.bind (run row17503Orientation.signs 6 0x321032a82187729682a5a385))).map Grid.toRows)
private def box17503_3_gram418_run16 : Option (Grid 11) := box17503_3_gram418_run16Rows.map Grid.ofRows
private theorem box17503_3_gram418_run16_eq : (box17503_3_gram418_run8.bind (run row17503Orientation.signs 6 0x321032a82187729682a5a385)) = box17503_3_gram418_run16 := by decide +kernel

private theorem box17503_3_gram418_run : box17503_3_gram416_right.bind (run row17503Orientation.signs 22 0x321032a82187729682a5a38597a192a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1) = box17503_3_gram418_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a82187729682a5a38597a192a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1 box17503_3_gram418_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a82187729682a5a38597a192a1a371a2717296718397a187a1 box17503_3_gram418_run8_eq (box17503_3_gram418_run16_eq))

def box17503_3_gram418 : Tree 11 := .close 22 0x321032a82187729682a5a38597a192a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1
private theorem box17503_3_gram418_checked : box17503_3_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram416_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram418_run (by decide +kernel)

def box17503_3_gram416 : Tree 11 := .split 13 0x403153a84381a371903191a851a8a3857483718387a184a1a081 1 10 (105890682301289) box17503_3_gram417 box17503_3_gram418
private theorem box17503_3_gram416_checked : box17503_3_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram415_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram416_run box17503_3_gram416_left_eq box17503_3_gram416_right_eq box17503_3_gram417_checked box17503_3_gram418_checked

private def box17503_3_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram415_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_3_gram419_run0 : Option (Grid 11) := box17503_3_gram419_run0Rows.map Grid.ofRows
private theorem box17503_3_gram419_run0_eq : (box17503_3_gram415_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_3_gram419_run0 := by decide +kernel

private theorem box17503_3_gram419_run : box17503_3_gram415_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_3_gram419_run0 :=
  box17503_3_gram419_run0_eq

private def box17503_3_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram419_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram419_left : Option (Grid 11) := box17503_3_gram419_leftRows.map Grid.ofRows
private theorem box17503_3_gram419_left_eq : splitChild? row17503Orientation.signs box17503_3_gram419_run0 0 0 1 10 (105890682301289) false = box17503_3_gram419_left := by decide +kernel

private def box17503_3_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram419_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram419_right : Option (Grid 11) := box17503_3_gram419_rightRows.map Grid.ofRows
private theorem box17503_3_gram419_right_eq : splitChild? row17503Orientation.signs box17503_3_gram419_run0 0 0 1 10 (105890682301289) true = box17503_3_gram419_right := by decide +kernel

private def box17503_3_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram419_left.bind (run row17503Orientation.signs 4 0x53a8a38584a1a371))).map Grid.toRows)
private def box17503_3_gram420_run0 : Option (Grid 11) := box17503_3_gram420_run0Rows.map Grid.ofRows
private theorem box17503_3_gram420_run0_eq : (box17503_3_gram419_left.bind (run row17503Orientation.signs 4 0x53a8a38584a1a371)) = box17503_3_gram420_run0 := by decide +kernel

private theorem box17503_3_gram420_run : box17503_3_gram419_left.bind (run row17503Orientation.signs 4 0x53a8a38584a1a371) = box17503_3_gram420_run0 :=
  box17503_3_gram420_run0_eq

private def box17503_3_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram420_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram420_left : Option (Grid 11) := box17503_3_gram420_leftRows.map Grid.ofRows
private theorem box17503_3_gram420_left_eq : splitChild? row17503Orientation.signs box17503_3_gram420_run0 0 0 1 8 (133703210831663) false = box17503_3_gram420_left := by decide +kernel

private def box17503_3_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram420_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram420_right : Option (Grid 11) := box17503_3_gram420_rightRows.map Grid.ofRows
private theorem box17503_3_gram420_right_eq : splitChild? row17503Orientation.signs box17503_3_gram420_run0 0 0 1 8 (133703210831663) true = box17503_3_gram420_right := by decide +kernel

private def box17503_3_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram420_left.bind (run row17503Orientation.signs 8 0x927692a197817281a2518731218051a871a4918487a3518384a174a1a9817481a3818031))).map Grid.toRows)
private def box17503_3_gram421_run0 : Option (Grid 11) := box17503_3_gram421_run0Rows.map Grid.ofRows
private theorem box17503_3_gram421_run0_eq : (box17503_3_gram420_left.bind (run row17503Orientation.signs 8 0x927692a197817281a2518731218051a871a4918487a3518384a174a1a9817481a3818031)) = box17503_3_gram421_run0 := by decide +kernel

private def box17503_3_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram421_run0.bind (run row17503Orientation.signs 8 0x927692a197817281a2518731218051a871a49184))).map Grid.toRows)
private def box17503_3_gram421_run8 : Option (Grid 11) := box17503_3_gram421_run8Rows.map Grid.ofRows
private theorem box17503_3_gram421_run8_eq : (box17503_3_gram421_run0.bind (run row17503Orientation.signs 8 0x927692a197817281a2518731218051a871a49184)) = box17503_3_gram421_run8 := by decide +kernel

private def box17503_3_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram421_run8.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_3_gram421_run16 : Option (Grid 11) := box17503_3_gram421_run16Rows.map Grid.ofRows
private theorem box17503_3_gram421_run16_eq : (box17503_3_gram421_run8.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_3_gram421_run16 := by decide +kernel

private theorem box17503_3_gram421_run : box17503_3_gram420_left.bind (run row17503Orientation.signs 18 0x927692a197817281a2518731218051a871a4918487a3518384a174a1a9817481a3818031) = box17503_3_gram421_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927692a197817281a2518731218051a871a4918487a3518384a174a1a9817481a3818031 box17503_3_gram421_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927692a197817281a2518731218051a871a49184 box17503_3_gram421_run8_eq (box17503_3_gram421_run16_eq))

def box17503_3_gram421 : Tree 11 := .close 18 0x927692a197817281a2518731218051a871a4918487a3518384a174a1a9817481a3818031
private theorem box17503_3_gram421_checked : box17503_3_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram420_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram421_run (by decide +kernel)

private def box17503_3_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram420_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03191a851a8a3818031))).map Grid.toRows)
private def box17503_3_gram422_run0 : Option (Grid 11) := box17503_3_gram422_run0Rows.map Grid.ofRows
private theorem box17503_3_gram422_run0_eq : (box17503_3_gram420_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03191a851a8a3818031)) = box17503_3_gram422_run0 := by decide +kernel

private def box17503_3_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram422_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a19381))).map Grid.toRows)
private def box17503_3_gram422_run8 : Option (Grid 11) := box17503_3_gram422_run8Rows.map Grid.ofRows
private theorem box17503_3_gram422_run8_eq : (box17503_3_gram422_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a19381)) = box17503_3_gram422_run8 := by decide +kernel

private def box17503_3_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram422_run8.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121802150))).map Grid.toRows)
private def box17503_3_gram422_run16 : Option (Grid 11) := box17503_3_gram422_run16Rows.map Grid.ofRows
private theorem box17503_3_gram422_run16_eq : (box17503_3_gram422_run8.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121802150)) = box17503_3_gram422_run16 := by decide +kernel

private theorem box17503_3_gram422_run : box17503_3_gram420_right.bind (run row17503Orientation.signs 23 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03191a851a8a3818031) = box17503_3_gram422_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03191a851a8a3818031 box17503_3_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a2512180215051a850a851987183954387a154a19381 box17503_3_gram422_run8_eq (box17503_3_gram422_run16_eq))

def box17503_3_gram422 : Tree 11 := .close 23 0x927697a192a172a1a2512180215051a850a851987183954387a154a193814381a081a941a03191a851a8a3818031
private theorem box17503_3_gram422_checked : box17503_3_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram420_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram422_run (by decide +kernel)

def box17503_3_gram420 : Tree 11 := .split 4 0x53a8a38584a1a371 1 8 (133703210831663) box17503_3_gram421 box17503_3_gram422
private theorem box17503_3_gram420_checked : box17503_3_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram419_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram420_run box17503_3_gram420_left_eq box17503_3_gram420_right_eq box17503_3_gram421_checked box17503_3_gram422_checked

private def box17503_3_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram419_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1748193814381a371a941903175a891a851a891a451a47483718387a184a1a081))).map Grid.toRows)
private def box17503_3_gram423_run0 : Option (Grid 11) := box17503_3_gram423_run0Rows.map Grid.ofRows
private theorem box17503_3_gram423_run0_eq : (box17503_3_gram419_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1748193814381a371a941903175a891a851a891a451a47483718387a184a1a081)) = box17503_3_gram423_run0 := by decide +kernel

private def box17503_3_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram423_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1748193814381a371a941903175a891a8))).map Grid.toRows)
private def box17503_3_gram423_run8 : Option (Grid 11) := box17503_3_gram423_run8Rows.map Grid.ofRows
private theorem box17503_3_gram423_run8_eq : (box17503_3_gram423_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1748193814381a371a941903175a891a8)) = box17503_3_gram423_run8 := by decide +kernel

private def box17503_3_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram423_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1))).map Grid.toRows)
private def box17503_3_gram423_run16 : Option (Grid 11) := box17503_3_gram423_run16Rows.map Grid.ofRows
private theorem box17503_3_gram423_run16_eq : (box17503_3_gram423_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1)) = box17503_3_gram423_run16 := by decide +kernel

private def box17503_3_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram423_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a371))).map Grid.toRows)
private def box17503_3_gram423_run24 : Option (Grid 11) := box17503_3_gram423_run24Rows.map Grid.ofRows
private theorem box17503_3_gram423_run24_eq : (box17503_3_gram423_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a371)) = box17503_3_gram423_run24 := by decide +kernel

private def box17503_3_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram423_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385))).map Grid.toRows)
private def box17503_3_gram423_run32 : Option (Grid 11) := box17503_3_gram423_run32Rows.map Grid.ofRows
private theorem box17503_3_gram423_run32_eq : (box17503_3_gram423_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385)) = box17503_3_gram423_run32 := by decide +kernel

private def box17503_3_gram423_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram423_run32.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_3_gram423_run40 : Option (Grid 11) := box17503_3_gram423_run40Rows.map Grid.ofRows
private theorem box17503_3_gram423_run40_eq : (box17503_3_gram423_run32.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198)) = box17503_3_gram423_run40 := by decide +kernel

private def box17503_3_gram423_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram423_run40.bind (run row17503Orientation.signs 5 0x5198954354a151989543))).map Grid.toRows)
private def box17503_3_gram423_run48 : Option (Grid 11) := box17503_3_gram423_run48Rows.map Grid.ofRows
private theorem box17503_3_gram423_run48_eq : (box17503_3_gram423_run40.bind (run row17503Orientation.signs 5 0x5198954354a151989543)) = box17503_3_gram423_run48 := by decide +kernel

private theorem box17503_3_gram423_run : box17503_3_gram419_right.bind (run row17503Orientation.signs 53 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1748193814381a371a941903175a891a851a891a451a47483718387a184a1a081) = box17503_3_gram423_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1748193814381a371a941903175a891a851a891a451a47483718387a184a1a081 box17503_3_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1748193814381a371a941903175a891a8 box17503_3_gram423_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1 box17503_3_gram423_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a371 box17503_3_gram423_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385 box17503_3_gram423_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x5198954354a15198954354a15198954354a15198954354a15198 box17503_3_gram423_run40_eq (box17503_3_gram423_run48_eq))))))

private def box17503_3_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram423_run48 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram423_left : Option (Grid 11) := box17503_3_gram423_leftRows.map Grid.ofRows
private theorem box17503_3_gram423_left_eq : splitChild? row17503Orientation.signs box17503_3_gram423_run48 0 0 1 8 (133703210831663) false = box17503_3_gram423_left := by decide +kernel

private def box17503_3_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram423_run48 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram423_right : Option (Grid 11) := box17503_3_gram423_rightRows.map Grid.ofRows
private theorem box17503_3_gram423_right_eq : splitChild? row17503Orientation.signs box17503_3_gram423_run48 0 0 1 8 (133703210831663) true = box17503_3_gram423_right := by decide +kernel

private def box17503_3_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram423_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251218051a851988031))).map Grid.toRows)
private def box17503_3_gram424_run0 : Option (Grid 11) := box17503_3_gram424_run0Rows.map Grid.ofRows
private theorem box17503_3_gram424_run0_eq : (box17503_3_gram423_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251218051a851988031)) = box17503_3_gram424_run0 := by decide +kernel

private def box17503_3_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram424_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_3_gram424_run8 : Option (Grid 11) := box17503_3_gram424_run8Rows.map Grid.ofRows
private theorem box17503_3_gram424_run8_eq : (box17503_3_gram424_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_3_gram424_run8 := by decide +kernel

private theorem box17503_3_gram424_run : box17503_3_gram423_left.bind (run row17503Orientation.signs 9 0x927697a192a172a1a251218051a851988031) = box17503_3_gram424_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a251218051a851988031 box17503_3_gram424_run0_eq (box17503_3_gram424_run8_eq)

def box17503_3_gram424 : Tree 11 := .close 9 0x927697a192a172a1a251218051a851988031
private theorem box17503_3_gram424_checked : box17503_3_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram423_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram424_run (by decide +kernel)

private def box17503_3_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram423_right.bind (run row17503Orientation.signs 8 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198a0986194918471839543504387a175a184a154a193814381a081908140818031))).map Grid.toRows)
private def box17503_3_gram425_run0 : Option (Grid 11) := box17503_3_gram425_run0Rows.map Grid.ofRows
private theorem box17503_3_gram425_run0_eq : (box17503_3_gram423_right.bind (run row17503Orientation.signs 8 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198a0986194918471839543504387a175a184a154a193814381a081908140818031)) = box17503_3_gram425_run0 := by decide +kernel

private def box17503_3_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram425_run0.bind (run row17503Orientation.signs 8 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198a0986194918471839543504387a175a1))).map Grid.toRows)
private def box17503_3_gram425_run8 : Option (Grid 11) := box17503_3_gram425_run8Rows.map Grid.ofRows
private theorem box17503_3_gram425_run8_eq : (box17503_3_gram425_run0.bind (run row17503Orientation.signs 8 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198a0986194918471839543504387a175a1)) = box17503_3_gram425_run8 := by decide +kernel

private def box17503_3_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram425_run8.bind (run row17503Orientation.signs 8 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198))).map Grid.toRows)
private def box17503_3_gram425_run16 : Option (Grid 11) := box17503_3_gram425_run16Rows.map Grid.ofRows
private theorem box17503_3_gram425_run16_eq : (box17503_3_gram425_run8.bind (run row17503Orientation.signs 8 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198)) = box17503_3_gram425_run16 := by decide +kernel

private def box17503_3_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram425_run16.bind (run row17503Orientation.signs 8 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a19781))).map Grid.toRows)
private def box17503_3_gram425_run24 : Option (Grid 11) := box17503_3_gram425_run24Rows.map Grid.ofRows
private theorem box17503_3_gram425_run24_eq : (box17503_3_gram425_run16.bind (run row17503Orientation.signs 8 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a19781)) = box17503_3_gram425_run24 := by decide +kernel

private def box17503_3_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram425_run24.bind (run row17503Orientation.signs 8 0x7261725121802150612021a951985098729692769076))).map Grid.toRows)
private def box17503_3_gram425_run32 : Option (Grid 11) := box17503_3_gram425_run32Rows.map Grid.ofRows
private theorem box17503_3_gram425_run32_eq : (box17503_3_gram425_run24.bind (run row17503Orientation.signs 8 0x7261725121802150612021a951985098729692769076)) = box17503_3_gram425_run32 := by decide +kernel

private def box17503_3_gram425_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram425_run32.bind (run row17503Orientation.signs 3 0x726172512180))).map Grid.toRows)
private def box17503_3_gram425_run40 : Option (Grid 11) := box17503_3_gram425_run40Rows.map Grid.ofRows
private theorem box17503_3_gram425_run40_eq : (box17503_3_gram425_run32.bind (run row17503Orientation.signs 3 0x726172512180)) = box17503_3_gram425_run40 := by decide +kernel

private theorem box17503_3_gram425_run : box17503_3_gram423_right.bind (run row17503Orientation.signs 43 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198a0986194918471839543504387a175a184a154a193814381a081908140818031) = box17503_3_gram425_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198a0986194918471839543504387a175a184a154a193814381a081908140818031 box17503_3_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198a0986194918471839543504387a175a1 box17503_3_gram425_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198 box17503_3_gram425_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a19781 box17503_3_gram425_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x7261725121802150612021a951985098729692769076 box17503_3_gram425_run32_eq (box17503_3_gram425_run40_eq)))))

def box17503_3_gram425 : Tree 11 := .close 43 0x7261725121802150612021a95198509872969276907661949543605297a175a154a192a1978165717251a941703191a851a850a85198a0986194918471839543504387a175a184a154a193814381a081908140818031
private theorem box17503_3_gram425_checked : box17503_3_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram423_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram425_run (by decide +kernel)

def box17503_3_gram423 : Tree 11 := .split 53 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a153a85198a385954353a8a38553a864a7a38574a1a37153a8a385718387a171a474a154a190a1748193814381a371a941903175a891a851a891a451a47483718387a184a1a081 1 8 (133703210831663) box17503_3_gram424 box17503_3_gram425
private theorem box17503_3_gram423_checked : box17503_3_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram419_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram423_run box17503_3_gram423_left_eq box17503_3_gram423_right_eq box17503_3_gram424_checked box17503_3_gram425_checked

def box17503_3_gram419 : Tree 11 := .split 1 0xa285 1 10 (105890682301289) box17503_3_gram420 box17503_3_gram423
private theorem box17503_3_gram419_checked : box17503_3_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram415_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram419_run box17503_3_gram419_left_eq box17503_3_gram419_right_eq box17503_3_gram420_checked box17503_3_gram423_checked

def box17503_3_gram415 : Tree 11 := .split 4 0x9381438184a18031 8 10 (-157345831954458) box17503_3_gram416 box17503_3_gram419
private theorem box17503_3_gram415_checked : box17503_3_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram413_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram415_run box17503_3_gram415_left_eq box17503_3_gram415_right_eq box17503_3_gram416_checked box17503_3_gram419_checked

def box17503_3_gram413 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram414 box17503_3_gram415
private theorem box17503_3_gram413_checked : box17503_3_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram407_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram413_run box17503_3_gram413_left_eq box17503_3_gram413_right_eq box17503_3_gram414_checked box17503_3_gram415_checked

def box17503_3_gram407 : Tree 11 := .split 0 0x0 8 10 (-170209619367750) box17503_3_gram408 box17503_3_gram413
private theorem box17503_3_gram407_checked : box17503_3_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram406_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram407_run box17503_3_gram407_left_eq box17503_3_gram407_right_eq box17503_3_gram408_checked box17503_3_gram413_checked

private def box17503_3_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram406_right.bind (run row17503Orientation.signs 2 0x91a484a1))).map Grid.toRows)
private def box17503_3_gram426_run0 : Option (Grid 11) := box17503_3_gram426_run0Rows.map Grid.ofRows
private theorem box17503_3_gram426_run0_eq : (box17503_3_gram406_right.bind (run row17503Orientation.signs 2 0x91a484a1)) = box17503_3_gram426_run0 := by decide +kernel

private theorem box17503_3_gram426_run : box17503_3_gram406_right.bind (run row17503Orientation.signs 2 0x91a484a1) = box17503_3_gram426_run0 :=
  box17503_3_gram426_run0_eq

private def box17503_3_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram426_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram426_left : Option (Grid 11) := box17503_3_gram426_leftRows.map Grid.ofRows
private theorem box17503_3_gram426_left_eq : splitChild? row17503Orientation.signs box17503_3_gram426_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram426_left := by decide +kernel

private def box17503_3_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram426_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram426_right : Option (Grid 11) := box17503_3_gram426_rightRows.map Grid.ofRows
private theorem box17503_3_gram426_right_eq : splitChild? row17503Orientation.signs box17503_3_gram426_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram426_right := by decide +kernel

private def box17503_3_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram426_left.bind (run row17503Orientation.signs 3 0x64a9a94191a8))).map Grid.toRows)
private def box17503_3_gram427_run0 : Option (Grid 11) := box17503_3_gram427_run0Rows.map Grid.ofRows
private theorem box17503_3_gram427_run0_eq : (box17503_3_gram426_left.bind (run row17503Orientation.signs 3 0x64a9a94191a8)) = box17503_3_gram427_run0 := by decide +kernel

private theorem box17503_3_gram427_run : box17503_3_gram426_left.bind (run row17503Orientation.signs 3 0x64a9a94191a8) = box17503_3_gram427_run0 :=
  box17503_3_gram427_run0_eq

private def box17503_3_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram427_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram427_left : Option (Grid 11) := box17503_3_gram427_leftRows.map Grid.ofRows
private theorem box17503_3_gram427_left_eq : splitChild? row17503Orientation.signs box17503_3_gram427_run0 0 0 1 8 (121256414159129) false = box17503_3_gram427_left := by decide +kernel

private def box17503_3_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram427_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram427_right : Option (Grid 11) := box17503_3_gram427_rightRows.map Grid.ofRows
private theorem box17503_3_gram427_right_eq : splitChild? row17503Orientation.signs box17503_3_gram427_run0 0 0 1 8 (121256414159129) true = box17503_3_gram427_right := by decide +kernel

private def box17503_3_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram427_left.bind (run row17503Orientation.signs 8 0xa852a27182717261612061942180718387a18031))).map Grid.toRows)
private def box17503_3_gram428_run0 : Option (Grid 11) := box17503_3_gram428_run0Rows.map Grid.ofRows
private theorem box17503_3_gram428_run0_eq : (box17503_3_gram427_left.bind (run row17503Orientation.signs 8 0xa852a27182717261612061942180718387a18031)) = box17503_3_gram428_run0 := by decide +kernel

private def box17503_3_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram428_run0.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_3_gram428_run8 : Option (Grid 11) := box17503_3_gram428_run8Rows.map Grid.ofRows
private theorem box17503_3_gram428_run8_eq : (box17503_3_gram428_run0.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_3_gram428_run8 := by decide +kernel

private theorem box17503_3_gram428_run : box17503_3_gram427_left.bind (run row17503Orientation.signs 10 0xa852a27182717261612061942180718387a18031) = box17503_3_gram428_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa852a27182717261612061942180718387a18031 box17503_3_gram428_run0_eq (box17503_3_gram428_run8_eq)

def box17503_3_gram428 : Tree 11 := .close 10 0xa852a27182717261612061942180718387a18031
private theorem box17503_3_gram428_checked : box17503_3_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram427_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram428_run (by decide +kernel)

private def box17503_3_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram427_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_3_gram429_run0 : Option (Grid 11) := box17503_3_gram429_run0Rows.map Grid.ofRows
private theorem box17503_3_gram429_run0_eq : (box17503_3_gram427_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_3_gram429_run0 := by decide +kernel

private theorem box17503_3_gram429_run : box17503_3_gram427_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_3_gram429_run0 :=
  box17503_3_gram429_run0_eq

def box17503_3_gram429 : Tree 11 := .close 1 0x91a8
private theorem box17503_3_gram429_checked : box17503_3_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram427_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram429_run (by decide +kernel)

def box17503_3_gram427 : Tree 11 := .split 3 0x64a9a94191a8 1 8 (121256414159129) box17503_3_gram428 box17503_3_gram429
private theorem box17503_3_gram427_checked : box17503_3_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram426_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram427_run box17503_3_gram427_left_eq box17503_3_gram427_right_eq box17503_3_gram428_checked box17503_3_gram429_checked

private theorem box17503_3_gram430_run : box17503_3_gram426_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram426_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram426_right

private def box17503_3_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram426_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram430_left : Option (Grid 11) := box17503_3_gram430_leftRows.map Grid.ofRows
private theorem box17503_3_gram430_left_eq : splitChild? row17503Orientation.signs box17503_3_gram426_right 0 0 1 8 (121256414159129) false = box17503_3_gram430_left := by decide +kernel

private def box17503_3_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram426_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram430_right : Option (Grid 11) := box17503_3_gram430_rightRows.map Grid.ofRows
private theorem box17503_3_gram430_right_eq : splitChild? row17503Orientation.signs box17503_3_gram426_right 0 0 1 8 (121256414159129) true = box17503_3_gram430_right := by decide +kernel

private def box17503_3_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram430_left.bind (run row17503Orientation.signs 8 0x2176619491a26480869292a172a18231218082a5a2858231612032102180a98140818031))).map Grid.toRows)
private def box17503_3_gram431_run0 : Option (Grid 11) := box17503_3_gram431_run0Rows.map Grid.ofRows
private theorem box17503_3_gram431_run0_eq : (box17503_3_gram430_left.bind (run row17503Orientation.signs 8 0x2176619491a26480869292a172a18231218082a5a2858231612032102180a98140818031)) = box17503_3_gram431_run0 := by decide +kernel

private def box17503_3_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram431_run0.bind (run row17503Orientation.signs 8 0x2176619491a26480869292a172a18231218082a5))).map Grid.toRows)
private def box17503_3_gram431_run8 : Option (Grid 11) := box17503_3_gram431_run8Rows.map Grid.ofRows
private theorem box17503_3_gram431_run8_eq : (box17503_3_gram431_run0.bind (run row17503Orientation.signs 8 0x2176619491a26480869292a172a18231218082a5)) = box17503_3_gram431_run8 := by decide +kernel

private def box17503_3_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram431_run8.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_3_gram431_run16 : Option (Grid 11) := box17503_3_gram431_run16Rows.map Grid.ofRows
private theorem box17503_3_gram431_run16_eq : (box17503_3_gram431_run8.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_3_gram431_run16 := by decide +kernel

private theorem box17503_3_gram431_run : box17503_3_gram430_left.bind (run row17503Orientation.signs 18 0x2176619491a26480869292a172a18231218082a5a2858231612032102180a98140818031) = box17503_3_gram431_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x2176619491a26480869292a172a18231218082a5a2858231612032102180a98140818031 box17503_3_gram431_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619491a26480869292a172a18231218082a5 box17503_3_gram431_run8_eq (box17503_3_gram431_run16_eq))

def box17503_3_gram431 : Tree 11 := .close 18 0x2176619491a26480869292a172a18231218082a5a2858231612032102180a98140818031
private theorem box17503_3_gram431_checked : box17503_3_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram430_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram431_run (by decide +kernel)

private def box17503_3_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram430_right.bind (run row17503Orientation.signs 8 0x75a1519895a353a89381a371a94175a891a87483718387a184a143818031))).map Grid.toRows)
private def box17503_3_gram432_run0 : Option (Grid 11) := box17503_3_gram432_run0Rows.map Grid.ofRows
private theorem box17503_3_gram432_run0_eq : (box17503_3_gram430_right.bind (run row17503Orientation.signs 8 0x75a1519895a353a89381a371a94175a891a87483718387a184a143818031)) = box17503_3_gram432_run0 := by decide +kernel

private def box17503_3_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram432_run0.bind (run row17503Orientation.signs 7 0x75a1519895a353a89381a371a941))).map Grid.toRows)
private def box17503_3_gram432_run8 : Option (Grid 11) := box17503_3_gram432_run8Rows.map Grid.ofRows
private theorem box17503_3_gram432_run8_eq : (box17503_3_gram432_run0.bind (run row17503Orientation.signs 7 0x75a1519895a353a89381a371a941)) = box17503_3_gram432_run8 := by decide +kernel

private theorem box17503_3_gram432_run : box17503_3_gram430_right.bind (run row17503Orientation.signs 15 0x75a1519895a353a89381a371a94175a891a87483718387a184a143818031) = box17503_3_gram432_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x75a1519895a353a89381a371a94175a891a87483718387a184a143818031 box17503_3_gram432_run0_eq (box17503_3_gram432_run8_eq)

private def box17503_3_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram432_run8 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram432_left : Option (Grid 11) := box17503_3_gram432_leftRows.map Grid.ofRows
private theorem box17503_3_gram432_left_eq : splitChild? row17503Orientation.signs box17503_3_gram432_run8 0 0 1 10 (131618257127873) false = box17503_3_gram432_left := by decide +kernel

private def box17503_3_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram432_run8 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram432_right : Option (Grid 11) := box17503_3_gram432_rightRows.map Grid.ofRows
private theorem box17503_3_gram432_right_eq : splitChild? row17503Orientation.signs box17503_3_gram432_run8 0 0 1 10 (131618257127873) true = box17503_3_gram432_right := by decide +kernel

private def box17503_3_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram432_left.bind (run row17503Orientation.signs 8 0x823132802180321021a9927682a5a27172515198729671a495a397a175a174a192a1a371a941))).map Grid.toRows)
private def box17503_3_gram433_run0 : Option (Grid 11) := box17503_3_gram433_run0Rows.map Grid.ofRows
private theorem box17503_3_gram433_run0_eq : (box17503_3_gram432_left.bind (run row17503Orientation.signs 8 0x823132802180321021a9927682a5a27172515198729671a495a397a175a174a192a1a371a941)) = box17503_3_gram433_run0 := by decide +kernel

private def box17503_3_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram433_run0.bind (run row17503Orientation.signs 8 0x823132802180321021a9927682a5a271725151987296))).map Grid.toRows)
private def box17503_3_gram433_run8 : Option (Grid 11) := box17503_3_gram433_run8Rows.map Grid.ofRows
private theorem box17503_3_gram433_run8_eq : (box17503_3_gram433_run0.bind (run row17503Orientation.signs 8 0x823132802180321021a9927682a5a271725151987296)) = box17503_3_gram433_run8 := by decide +kernel

private def box17503_3_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram433_run8.bind (run row17503Orientation.signs 3 0x823132802180))).map Grid.toRows)
private def box17503_3_gram433_run16 : Option (Grid 11) := box17503_3_gram433_run16Rows.map Grid.ofRows
private theorem box17503_3_gram433_run16_eq : (box17503_3_gram433_run8.bind (run row17503Orientation.signs 3 0x823132802180)) = box17503_3_gram433_run16 := by decide +kernel

private theorem box17503_3_gram433_run : box17503_3_gram432_left.bind (run row17503Orientation.signs 19 0x823132802180321021a9927682a5a27172515198729671a495a397a175a174a192a1a371a941) = box17503_3_gram433_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x823132802180321021a9927682a5a27172515198729671a495a397a175a174a192a1a371a941 box17503_3_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x823132802180321021a9927682a5a271725151987296 box17503_3_gram433_run8_eq (box17503_3_gram433_run16_eq))

def box17503_3_gram433 : Tree 11 := .close 19 0x823132802180321021a9927682a5a27172515198729671a495a397a175a174a192a1a371a941
private theorem box17503_3_gram433_checked : box17503_3_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram433_run (by decide +kernel)

private def box17503_3_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram432_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a17251a94191a8519891a495a3718387a1a371a941))).map Grid.toRows)
private def box17503_3_gram434_run0 : Option (Grid 11) := box17503_3_gram434_run0Rows.map Grid.ofRows
private theorem box17503_3_gram434_run0_eq : (box17503_3_gram432_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a17251a94191a8519891a495a3718387a1a371a941)) = box17503_3_gram434_run0 := by decide +kernel

private def box17503_3_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram434_run0.bind (run row17503Orientation.signs 7 0x312032a921a9927697a17251a941))).map Grid.toRows)
private def box17503_3_gram434_run8 : Option (Grid 11) := box17503_3_gram434_run8Rows.map Grid.ofRows
private theorem box17503_3_gram434_run8_eq : (box17503_3_gram434_run0.bind (run row17503Orientation.signs 7 0x312032a921a9927697a17251a941)) = box17503_3_gram434_run8 := by decide +kernel

private theorem box17503_3_gram434_run : box17503_3_gram432_right.bind (run row17503Orientation.signs 15 0x312032a921a9927697a17251a94191a8519891a495a3718387a1a371a941) = box17503_3_gram434_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a9927697a17251a94191a8519891a495a3718387a1a371a941 box17503_3_gram434_run0_eq (box17503_3_gram434_run8_eq)

def box17503_3_gram434 : Tree 11 := .close 15 0x312032a921a9927697a17251a94191a8519891a495a3718387a1a371a941
private theorem box17503_3_gram434_checked : box17503_3_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram432_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram434_run (by decide +kernel)

def box17503_3_gram432 : Tree 11 := .split 15 0x75a1519895a353a89381a371a94175a891a87483718387a184a143818031 1 10 (131618257127873) box17503_3_gram433 box17503_3_gram434
private theorem box17503_3_gram432_checked : box17503_3_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram430_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram432_run box17503_3_gram432_left_eq box17503_3_gram432_right_eq box17503_3_gram433_checked box17503_3_gram434_checked

def box17503_3_gram430 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram431 box17503_3_gram432
private theorem box17503_3_gram430_checked : box17503_3_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram426_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram430_run box17503_3_gram430_left_eq box17503_3_gram430_right_eq box17503_3_gram431_checked box17503_3_gram432_checked

def box17503_3_gram426 : Tree 11 := .split 2 0x91a484a1 8 10 (-170209619367750) box17503_3_gram427 box17503_3_gram430
private theorem box17503_3_gram426_checked : box17503_3_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram406_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram426_run box17503_3_gram426_left_eq box17503_3_gram426_right_eq box17503_3_gram427_checked box17503_3_gram430_checked

def box17503_3_gram406 : Tree 11 := .split 0 0x0 1 10 (118754469714581) box17503_3_gram407 box17503_3_gram426
private theorem box17503_3_gram406_checked : box17503_3_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram405_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram406_run box17503_3_gram406_left_eq box17503_3_gram406_right_eq box17503_3_gram407_checked box17503_3_gram426_checked

private def box17503_3_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram405_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_3_gram435_run0 : Option (Grid 11) := box17503_3_gram435_run0Rows.map Grid.ofRows
private theorem box17503_3_gram435_run0_eq : (box17503_3_gram405_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram435_run0 := by decide +kernel

private theorem box17503_3_gram435_run : box17503_3_gram405_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram435_run0 :=
  box17503_3_gram435_run0_eq

private def box17503_3_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram435_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram435_left : Option (Grid 11) := box17503_3_gram435_leftRows.map Grid.ofRows
private theorem box17503_3_gram435_left_eq : splitChild? row17503Orientation.signs box17503_3_gram435_run0 0 0 1 10 (118754469714581) false = box17503_3_gram435_left := by decide +kernel

private def box17503_3_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram435_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram435_right : Option (Grid 11) := box17503_3_gram435_rightRows.map Grid.ofRows
private theorem box17503_3_gram435_right_eq : splitChild? row17503Orientation.signs box17503_3_gram435_run0 0 0 1 10 (118754469714581) true = box17503_3_gram435_right := by decide +kernel

private theorem box17503_3_gram436_run : box17503_3_gram435_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram435_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram435_left

private def box17503_3_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram435_left 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram436_left : Option (Grid 11) := box17503_3_gram436_leftRows.map Grid.ofRows
private theorem box17503_3_gram436_left_eq : splitChild? row17503Orientation.signs box17503_3_gram435_left 0 0 8 10 (-170209619367750) false = box17503_3_gram436_left := by decide +kernel

private def box17503_3_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram435_left 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram436_right : Option (Grid 11) := box17503_3_gram436_rightRows.map Grid.ofRows
private theorem box17503_3_gram436_right_eq : splitChild? row17503Orientation.signs box17503_3_gram435_left 0 0 8 10 (-170209619367750) true = box17503_3_gram436_right := by decide +kernel

private def box17503_3_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram436_left.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a37483718397a187a184a1a39143919381a9419341a21064a981a953a891a8a385a981a081))).map Grid.toRows)
private def box17503_3_gram437_run0 : Option (Grid 11) := box17503_3_gram437_run0Rows.map Grid.ofRows
private theorem box17503_3_gram437_run0_eq : (box17503_3_gram436_left.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a37483718397a187a184a1a39143919381a9419341a21064a981a953a891a8a385a981a081)) = box17503_3_gram437_run0 := by decide +kernel

private def box17503_3_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram437_run0.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a37483718397a187a184a1a39143919381a9419341))).map Grid.toRows)
private def box17503_3_gram437_run8 : Option (Grid 11) := box17503_3_gram437_run8Rows.map Grid.ofRows
private theorem box17503_3_gram437_run8_eq : (box17503_3_gram437_run0.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a37483718397a187a184a1a39143919381a9419341)) = box17503_3_gram437_run8 := by decide +kernel

private def box17503_3_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram437_run8.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a374837183))).map Grid.toRows)
private def box17503_3_gram437_run16 : Option (Grid 11) := box17503_3_gram437_run16Rows.map Grid.ofRows
private theorem box17503_3_gram437_run16_eq : (box17503_3_gram437_run8.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a374837183)) = box17503_3_gram437_run16 := by decide +kernel

private def box17503_3_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram437_run16.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198))).map Grid.toRows)
private def box17503_3_gram437_run24 : Option (Grid 11) := box17503_3_gram437_run24Rows.map Grid.ofRows
private theorem box17503_3_gram437_run24_eq : (box17503_3_gram437_run16.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198)) = box17503_3_gram437_run24 := by decide +kernel

private def box17503_3_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram437_run24.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a04187319031))).map Grid.toRows)
private def box17503_3_gram437_run32 : Option (Grid 11) := box17503_3_gram437_run32Rows.map Grid.ofRows
private theorem box17503_3_gram437_run32_eq : (box17503_3_gram437_run24.bind (run row17503Orientation.signs 8 0x40a7a09770964096907660846082605297a150a1708186716571a04187319031)) = box17503_3_gram437_run32 := by decide +kernel

private def box17503_3_gram437_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram437_run32.bind (run row17503Orientation.signs 8 0x40a7a097709640969076608460826052))).map Grid.toRows)
private def box17503_3_gram437_run40 : Option (Grid 11) := box17503_3_gram437_run40Rows.map Grid.ofRows
private theorem box17503_3_gram437_run40_eq : (box17503_3_gram437_run32.bind (run row17503Orientation.signs 8 0x40a7a097709640969076608460826052)) = box17503_3_gram437_run40 := by decide +kernel

private theorem box17503_3_gram437_run : box17503_3_gram436_left.bind (run row17503Orientation.signs 48 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a37483718397a187a184a1a39143919381a9419341a21064a981a953a891a8a385a981a081) = box17503_3_gram437_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a37483718397a187a184a1a39143919381a9419341a21064a981a953a891a8a385a981a081 box17503_3_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a37483718397a187a184a1a39143919381a9419341 box17503_3_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a374837183 box17503_3_gram437_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198 box17503_3_gram437_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x40a7a09770964096907660846082605297a150a1708186716571a04187319031 box17503_3_gram437_run32_eq (box17503_3_gram437_run40_eq)))))

def box17503_3_gram437 : Tree 11 := .close 48 0x40a7a09770964096907660846082605297a150a1708186716571a041873190318031403164a981a961a975a851a85198a69782a571a4a194619495a37483718397a187a184a1a39143919381a9419341a21064a981a953a891a8a385a981a081
private theorem box17503_3_gram437_checked : box17503_3_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram436_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram437_run (by decide +kernel)

private theorem box17503_3_gram438_run : box17503_3_gram436_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram436_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram436_right

private def box17503_3_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram436_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram438_left : Option (Grid 11) := box17503_3_gram438_leftRows.map Grid.ofRows
private theorem box17503_3_gram438_left_eq : splitChild? row17503Orientation.signs box17503_3_gram436_right 0 0 1 8 (171043600849265) false = box17503_3_gram438_left := by decide +kernel

private def box17503_3_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram436_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram438_right : Option (Grid 11) := box17503_3_gram438_rightRows.map Grid.ofRows
private theorem box17503_3_gram438_right_eq : splitChild? row17503Orientation.signs box17503_3_gram436_right 0 0 1 8 (171043600849265) true = box17503_3_gram438_right := by decide +kernel

private def box17503_3_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram438_left.bind (run row17503Orientation.signs 5 0x7483438187a184a18031))).map Grid.toRows)
private def box17503_3_gram439_run0 : Option (Grid 11) := box17503_3_gram439_run0Rows.map Grid.ofRows
private theorem box17503_3_gram439_run0_eq : (box17503_3_gram438_left.bind (run row17503Orientation.signs 5 0x7483438187a184a18031)) = box17503_3_gram439_run0 := by decide +kernel

private theorem box17503_3_gram439_run : box17503_3_gram438_left.bind (run row17503Orientation.signs 5 0x7483438187a184a18031) = box17503_3_gram439_run0 :=
  box17503_3_gram439_run0_eq

private def box17503_3_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram439_run0 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram439_left : Option (Grid 11) := box17503_3_gram439_leftRows.map Grid.ofRows
private theorem box17503_3_gram439_left_eq : splitChild? row17503Orientation.signs box17503_3_gram439_run0 0 0 8 10 (-157345831954458) false = box17503_3_gram439_left := by decide +kernel

private def box17503_3_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram439_run0 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram439_right : Option (Grid 11) := box17503_3_gram439_rightRows.map Grid.ofRows
private theorem box17503_3_gram439_right_eq : splitChild? row17503Orientation.signs box17503_3_gram439_run0 0 0 8 10 (-157345831954458) true = box17503_3_gram439_right := by decide +kernel

private def box17503_3_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram439_left.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a187a193814381a371a94153a891a851a871a47483718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_3_gram440_run0 : Option (Grid 11) := box17503_3_gram440_run0Rows.map Grid.ofRows
private theorem box17503_3_gram440_run0_eq : (box17503_3_gram439_left.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a187a193814381a371a94153a891a851a871a47483718387a184a140a1a381a081)) = box17503_3_gram440_run0 := by decide +kernel

private def box17503_3_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram440_run0.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a187a193814381a371a94153a891a851a8))).map Grid.toRows)
private def box17503_3_gram440_run8 : Option (Grid 11) := box17503_3_gram440_run8Rows.map Grid.ofRows
private theorem box17503_3_gram440_run8_eq : (box17503_3_gram440_run0.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a187a193814381a371a94153a891a851a8)) = box17503_3_gram440_run8 := by decide +kernel

private def box17503_3_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram440_run8.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a1))).map Grid.toRows)
private def box17503_3_gram440_run16 : Option (Grid 11) := box17503_3_gram440_run16Rows.map Grid.ofRows
private theorem box17503_3_gram440_run16_eq : (box17503_3_gram440_run8.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a1)) = box17503_3_gram440_run16 := by decide +kernel

private def box17503_3_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram440_run16.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a14031))).map Grid.toRows)
private def box17503_3_gram440_run24 : Option (Grid 11) := box17503_3_gram440_run24Rows.map Grid.ofRows
private theorem box17503_3_gram440_run24_eq : (box17503_3_gram440_run16.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a14031)) = box17503_3_gram440_run24 := by decide +kernel

private def box17503_3_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram440_run24.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a8))).map Grid.toRows)
private def box17503_3_gram440_run32 : Option (Grid 11) := box17503_3_gram440_run32Rows.map Grid.ofRows
private theorem box17503_3_gram440_run32_eq : (box17503_3_gram440_run24.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a8)) = box17503_3_gram440_run32 := by decide +kernel

private def box17503_3_gram440_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram440_run32.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120))).map Grid.toRows)
private def box17503_3_gram440_run40 : Option (Grid 11) := box17503_3_gram440_run40Rows.map Grid.ofRows
private theorem box17503_3_gram440_run40_eq : (box17503_3_gram440_run32.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120)) = box17503_3_gram440_run40 := by decide +kernel

private def box17503_3_gram440_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram440_run40.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a06164806120519886946194))).map Grid.toRows)
private def box17503_3_gram440_run48 : Option (Grid 11) := box17503_3_gram440_run48Rows.map Grid.ofRows
private theorem box17503_3_gram440_run48_eq : (box17503_3_gram440_run40.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a06164806120519886946194)) = box17503_3_gram440_run48 := by decide +kernel

private def box17503_3_gram440_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram440_run48.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1))).map Grid.toRows)
private def box17503_3_gram440_run56 : Option (Grid 11) := box17503_3_gram440_run56Rows.map Grid.ofRows
private theorem box17503_3_gram440_run56_eq : (box17503_3_gram440_run48.bind (run row17503Orientation.signs 8 0x107670a5a0856194504350626152605275a154a160a140a1)) = box17503_3_gram440_run56 := by decide +kernel

private def box17503_3_gram440_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram440_run56.bind (run row17503Orientation.signs 4 0x107670a5a0856194))).map Grid.toRows)
private def box17503_3_gram440_run64 : Option (Grid 11) := box17503_3_gram440_run64Rows.map Grid.ofRows
private theorem box17503_3_gram440_run64_eq : (box17503_3_gram440_run56.bind (run row17503Orientation.signs 4 0x107670a5a0856194)) = box17503_3_gram440_run64 := by decide +kernel

private theorem box17503_3_gram440_run : box17503_3_gram439_left.bind (run row17503Orientation.signs 68 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a187a193814381a371a94153a891a851a871a47483718387a184a140a1a381a081) = box17503_3_gram440_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a187a193814381a371a94153a891a851a871a47483718387a184a140a1a381a081 box17503_3_gram440_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a187a193814381a371a94153a891a851a8 box17503_3_gram440_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a1 box17503_3_gram440_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a14031 box17503_3_gram440_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a8 box17503_3_gram440_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120 box17503_3_gram440_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a06164806120519886946194 box17503_3_gram440_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x107670a5a0856194504350626152605275a154a160a140a1 box17503_3_gram440_run56_eq (box17503_3_gram440_run64_eq))))))))

def box17503_3_gram440 : Tree 11 := .close 68 0x107670a5a0856194504350626152605275a154a160a140a1a6716571a0616480612051988694619495435043605275a154a1a67164806120519895435043605254a18671657153a85198a697a38561949543504354a1403164a961a975a853a85198a38595a397a187a193814381a371a94153a891a851a871a47483718387a184a140a1a381a081
private theorem box17503_3_gram440_checked : box17503_3_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram439_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram440_run (by decide +kernel)

private def box17503_3_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram439_right.bind (run row17503Orientation.signs 7 0xa385a285938153a891a882a5a285))).map Grid.toRows)
private def box17503_3_gram441_run0 : Option (Grid 11) := box17503_3_gram441_run0Rows.map Grid.ofRows
private theorem box17503_3_gram441_run0_eq : (box17503_3_gram439_right.bind (run row17503Orientation.signs 7 0xa385a285938153a891a882a5a285)) = box17503_3_gram441_run0 := by decide +kernel

private theorem box17503_3_gram441_run : box17503_3_gram439_right.bind (run row17503Orientation.signs 7 0xa385a285938153a891a882a5a285) = box17503_3_gram441_run0 :=
  box17503_3_gram441_run0_eq

private def box17503_3_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram441_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram441_left : Option (Grid 11) := box17503_3_gram441_leftRows.map Grid.ofRows
private theorem box17503_3_gram441_left_eq : splitChild? row17503Orientation.signs box17503_3_gram441_run0 0 0 1 10 (105890682301289) false = box17503_3_gram441_left := by decide +kernel

private def box17503_3_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram441_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram441_right : Option (Grid 11) := box17503_3_gram441_rightRows.map Grid.ofRows
private theorem box17503_3_gram441_right_eq : splitChild? row17503Orientation.signs box17503_3_gram441_run0 0 0 1 10 (105890682301289) true = box17503_3_gram441_right := by decide +kernel

private def box17503_3_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram441_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198a3857183954387a154a14381a37153a851a871a4718384a174a192a1a381a941))).map Grid.toRows)
private def box17503_3_gram442_run0 : Option (Grid 11) := box17503_3_gram442_run0Rows.map Grid.ofRows
private theorem box17503_3_gram442_run0_eq : (box17503_3_gram441_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198a3857183954387a154a14381a37153a851a871a4718384a174a192a1a381a941)) = box17503_3_gram442_run0 := by decide +kernel

private def box17503_3_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram442_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198a3857183954387a154a14381a37153a8))).map Grid.toRows)
private def box17503_3_gram442_run8 : Option (Grid 11) := box17503_3_gram442_run8Rows.map Grid.ofRows
private theorem box17503_3_gram442_run8_eq : (box17503_3_gram442_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198a3857183954387a154a14381a37153a8)) = box17503_3_gram442_run8 := by decide +kernel

private def box17503_3_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram442_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198))).map Grid.toRows)
private def box17503_3_gram442_run16 : Option (Grid 11) := box17503_3_gram442_run16Rows.map Grid.ofRows
private theorem box17503_3_gram442_run16_eq : (box17503_3_gram442_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198)) = box17503_3_gram442_run16 := by decide +kernel

private def box17503_3_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram442_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a85198))).map Grid.toRows)
private def box17503_3_gram442_run24 : Option (Grid 11) := box17503_3_gram442_run24Rows.map Grid.ofRows
private theorem box17503_3_gram442_run24_eq : (box17503_3_gram442_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a85198)) = box17503_3_gram442_run24 := by decide +kernel

private def box17503_3_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram442_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5))).map Grid.toRows)
private def box17503_3_gram442_run32 : Option (Grid 11) := box17503_3_gram442_run32Rows.map Grid.ofRows
private theorem box17503_3_gram442_run32_eq : (box17503_3_gram442_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5)) = box17503_3_gram442_run32 := by decide +kernel

private def box17503_3_gram442_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram442_run32.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a1a271))).map Grid.toRows)
private def box17503_3_gram442_run40 : Option (Grid 11) := box17503_3_gram442_run40Rows.map Grid.ofRows
private theorem box17503_3_gram442_run40_eq : (box17503_3_gram442_run32.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a1a271)) = box17503_3_gram442_run40 := by decide +kernel

private theorem box17503_3_gram442_run : box17503_3_gram441_left.bind (run row17503Orientation.signs 47 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198a3857183954387a154a14381a37153a851a871a4718384a174a192a1a381a941) = box17503_3_gram442_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198a3857183954387a154a14381a37153a851a871a4718384a174a192a1a381a941 box17503_3_gram442_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198a3857183954387a154a14381a37153a8 box17503_3_gram442_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198 box17503_3_gram442_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a85198 box17503_3_gram442_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5 box17503_3_gram442_run32_eq (box17503_3_gram442_run40_eq)))))

def box17503_3_gram442 : Tree 11 := .close 47 0x21a7219772969276976292a1a271a25172512180213032a85198729682a5a385954375a154a192a1a27153a851987296954397a154a172a1a37153a85198a3857183954387a154a14381a37153a851a871a4718384a174a192a1a381a941
private theorem box17503_3_gram442_checked : box17503_3_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram441_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram442_run (by decide +kernel)

private def box17503_3_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram441_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a385a271725151987296954397a175a154a192a19381a94153a891a851a891a471a451a4718387a174a1a381))).map Grid.toRows)
private def box17503_3_gram443_run0 : Option (Grid 11) := box17503_3_gram443_run0Rows.map Grid.ofRows
private theorem box17503_3_gram443_run0_eq : (box17503_3_gram441_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a385a271725151987296954397a175a154a192a19381a94153a891a851a891a471a451a4718387a174a1a381)) = box17503_3_gram443_run0 := by decide +kernel

private def box17503_3_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram443_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a385a271725151987296954397a175a154a192a19381a94153a891a8))).map Grid.toRows)
private def box17503_3_gram443_run8 : Option (Grid 11) := box17503_3_gram443_run8Rows.map Grid.ofRows
private theorem box17503_3_gram443_run8_eq : (box17503_3_gram443_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a385a271725151987296954397a175a154a192a19381a94153a891a8)) = box17503_3_gram443_run8 := by decide +kernel

private def box17503_3_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram443_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a385a2717251519872969543))).map Grid.toRows)
private def box17503_3_gram443_run16 : Option (Grid 11) := box17503_3_gram443_run16Rows.map Grid.ofRows
private theorem box17503_3_gram443_run16_eq : (box17503_3_gram443_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a385a2717251519872969543)) = box17503_3_gram443_run16 := by decide +kernel

private def box17503_3_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram443_run16.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_3_gram443_run24 : Option (Grid 11) := box17503_3_gram443_run24Rows.map Grid.ofRows
private theorem box17503_3_gram443_run24_eq : (box17503_3_gram443_run16.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_3_gram443_run24 := by decide +kernel

private theorem box17503_3_gram443_run : box17503_3_gram441_right.bind (run row17503Orientation.signs 27 0x312021a932a8927682a5a385a271725151987296954397a175a154a192a19381a94153a891a851a891a471a451a4718387a174a1a381) = box17503_3_gram443_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a932a8927682a5a385a271725151987296954397a175a154a192a19381a94153a891a851a891a471a451a4718387a174a1a381 box17503_3_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a932a8927682a5a385a271725151987296954397a175a154a192a19381a94153a891a8 box17503_3_gram443_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a8927682a5a385a2717251519872969543 box17503_3_gram443_run16_eq (box17503_3_gram443_run24_eq)))

def box17503_3_gram443 : Tree 11 := .close 27 0x312021a932a8927682a5a385a271725151987296954397a175a154a192a19381a94153a891a851a891a471a451a4718387a174a1a381
private theorem box17503_3_gram443_checked : box17503_3_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram441_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram443_run (by decide +kernel)

def box17503_3_gram441 : Tree 11 := .split 7 0xa385a285938153a891a882a5a285 1 10 (105890682301289) box17503_3_gram442 box17503_3_gram443
private theorem box17503_3_gram441_checked : box17503_3_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram439_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram441_run box17503_3_gram441_left_eq box17503_3_gram441_right_eq box17503_3_gram442_checked box17503_3_gram443_checked

def box17503_3_gram439 : Tree 11 := .split 5 0x7483438187a184a18031 8 10 (-157345831954458) box17503_3_gram440 box17503_3_gram441
private theorem box17503_3_gram439_checked : box17503_3_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram438_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram439_run box17503_3_gram439_left_eq box17503_3_gram439_right_eq box17503_3_gram440_checked box17503_3_gram441_checked

private def box17503_3_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram438_right.bind (run row17503Orientation.signs 8 0x832132802130321032a882a5a384438121a0a310a21084a1a08184318031))).map Grid.toRows)
private def box17503_3_gram444_run0 : Option (Grid 11) := box17503_3_gram444_run0Rows.map Grid.ofRows
private theorem box17503_3_gram444_run0_eq : (box17503_3_gram438_right.bind (run row17503Orientation.signs 8 0x832132802130321032a882a5a384438121a0a310a21084a1a08184318031)) = box17503_3_gram444_run0 := by decide +kernel

private def box17503_3_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram444_run0.bind (run row17503Orientation.signs 7 0x832132802130321032a882a5a384))).map Grid.toRows)
private def box17503_3_gram444_run8 : Option (Grid 11) := box17503_3_gram444_run8Rows.map Grid.ofRows
private theorem box17503_3_gram444_run8_eq : (box17503_3_gram444_run0.bind (run row17503Orientation.signs 7 0x832132802130321032a882a5a384)) = box17503_3_gram444_run8 := by decide +kernel

private theorem box17503_3_gram444_run : box17503_3_gram438_right.bind (run row17503Orientation.signs 15 0x832132802130321032a882a5a384438121a0a310a21084a1a08184318031) = box17503_3_gram444_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x832132802130321032a882a5a384438121a0a310a21084a1a08184318031 box17503_3_gram444_run0_eq (box17503_3_gram444_run8_eq)

def box17503_3_gram444 : Tree 11 := .close 15 0x832132802130321032a882a5a384438121a0a310a21084a1a08184318031
private theorem box17503_3_gram444_checked : box17503_3_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram438_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram444_run (by decide +kernel)

def box17503_3_gram438 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram439 box17503_3_gram444
private theorem box17503_3_gram438_checked : box17503_3_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram436_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram438_run box17503_3_gram438_left_eq box17503_3_gram438_right_eq box17503_3_gram439_checked box17503_3_gram444_checked

def box17503_3_gram436 : Tree 11 := .split 0 0x0 8 10 (-170209619367750) box17503_3_gram437 box17503_3_gram438
private theorem box17503_3_gram436_checked : box17503_3_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram435_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram436_run box17503_3_gram436_left_eq box17503_3_gram436_right_eq box17503_3_gram437_checked box17503_3_gram438_checked

private def box17503_3_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram435_right.bind (run row17503Orientation.signs 8 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a3919381a94164a981a953a8a385a194748387a184a1a89143919381a94191a891a4))).map Grid.toRows)
private def box17503_3_gram445_run0 : Option (Grid 11) := box17503_3_gram445_run0Rows.map Grid.ofRows
private theorem box17503_3_gram445_run0_eq : (box17503_3_gram435_right.bind (run row17503Orientation.signs 8 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a3919381a94164a981a953a8a385a194748387a184a1a89143919381a94191a891a4)) = box17503_3_gram445_run0 := by decide +kernel

private def box17503_3_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram445_run0.bind (run row17503Orientation.signs 8 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a3919381a94164a981a953a8a385a1947483))).map Grid.toRows)
private def box17503_3_gram445_run8 : Option (Grid 11) := box17503_3_gram445_run8Rows.map Grid.ofRows
private theorem box17503_3_gram445_run8_eq : (box17503_3_gram445_run0.bind (run row17503Orientation.signs 8 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a3919381a94164a981a953a8a385a1947483)) = box17503_3_gram445_run8 := by decide +kernel

private def box17503_3_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram445_run8.bind (run row17503Orientation.signs 8 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a391))).map Grid.toRows)
private def box17503_3_gram445_run16 : Option (Grid 11) := box17503_3_gram445_run16Rows.map Grid.ofRows
private theorem box17503_3_gram445_run16_eq : (box17503_3_gram445_run8.bind (run row17503Orientation.signs 8 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a391)) = box17503_3_gram445_run16 := by decide +kernel

private def box17503_3_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram445_run16.bind (run row17503Orientation.signs 7 0x72617251213032a961a975a85198))).map Grid.toRows)
private def box17503_3_gram445_run24 : Option (Grid 11) := box17503_3_gram445_run24Rows.map Grid.ofRows
private theorem box17503_3_gram445_run24_eq : (box17503_3_gram445_run16.bind (run row17503Orientation.signs 7 0x72617251213032a961a975a85198)) = box17503_3_gram445_run24 := by decide +kernel

private theorem box17503_3_gram445_run : box17503_3_gram435_right.bind (run row17503Orientation.signs 31 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a3919381a94164a981a953a8a385a194748387a184a1a89143919381a94191a891a4) = box17503_3_gram445_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a3919381a94164a981a953a8a385a194748387a184a1a89143919381a94191a891a4 box17503_3_gram445_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a3919381a94164a981a953a8a385a1947483 box17503_3_gram445_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a391 box17503_3_gram445_run16_eq (box17503_3_gram445_run24_eq)))

def box17503_3_gram445 : Tree 11 := .close 31 0x72617251213032a961a975a85198a28571a4619495a3718374a1a891a3919381a94164a981a953a8a385a194748387a184a1a89143919381a94191a891a4
private theorem box17503_3_gram445_checked : box17503_3_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram435_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram445_run (by decide +kernel)

def box17503_3_gram435 : Tree 11 := .split 1 0x8431 1 10 (118754469714581) box17503_3_gram436 box17503_3_gram445
private theorem box17503_3_gram435_checked : box17503_3_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram405_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram435_run box17503_3_gram435_left_eq box17503_3_gram435_right_eq box17503_3_gram436_checked box17503_3_gram445_checked

def box17503_3_gram405 : Tree 11 := .split 7 0xa28582a5a28582a5a28582a5a285 1 8 (146150007504197) box17503_3_gram406 box17503_3_gram435
theorem box17503_3_gram405_checked : box17503_3_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram404_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram405_run box17503_3_gram405_left_eq box17503_3_gram405_right_eq box17503_3_gram406_checked box17503_3_gram435_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
