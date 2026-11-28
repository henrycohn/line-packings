module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram1391_run : box27686_23_gram1390_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1390_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1390_left

private def box27686_23_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1390_left 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram1391_left : Option (Grid 12) := box27686_23_gram1391_leftRows.map Grid.ofRows
private theorem box27686_23_gram1391_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1390_left 0 0 3 7 (30678468893283) false = box27686_23_gram1391_left := by decide +kernel

private def box27686_23_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1390_left 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram1391_right : Option (Grid 12) := box27686_23_gram1391_rightRows.map Grid.ofRows
private theorem box27686_23_gram1391_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1390_left 0 0 3 7 (30678468893283) true = box27686_23_gram1391_right := by decide +kernel

private def box27686_23_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1391_left.bind (run row27686Orientation.signs 2 0x97419173))).map Grid.toRows)
private def box27686_23_gram1392_run0 : Option (Grid 12) := box27686_23_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1392_run0_eq : (box27686_23_gram1391_left.bind (run row27686Orientation.signs 2 0x97419173)) = box27686_23_gram1392_run0 := by decide +kernel

private theorem box27686_23_gram1392_run : box27686_23_gram1391_left.bind (run row27686Orientation.signs 2 0x97419173) = box27686_23_gram1392_run0 :=
  box27686_23_gram1392_run0_eq

private def box27686_23_gram1392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1392_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1392_left : Option (Grid 12) := box27686_23_gram1392_leftRows.map Grid.ofRows
private theorem box27686_23_gram1392_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1392_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram1392_left := by decide +kernel

private def box27686_23_gram1392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1392_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1392_right : Option (Grid 12) := box27686_23_gram1392_rightRows.map Grid.ofRows
private theorem box27686_23_gram1392_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1392_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram1392_right := by decide +kernel

private def box27686_23_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1392_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a091a38791748793a983978398739740981087a380a3a073a34140319143a47143717031))).map Grid.toRows)
private def box27686_23_gram1393_run0 : Option (Grid 12) := box27686_23_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1393_run0_eq : (box27686_23_gram1392_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a091a38791748793a983978398739740981087a380a3a073a34140319143a47143717031)) = box27686_23_gram1393_run0 := by decide +kernel

private theorem box27686_23_gram1393_run : box27686_23_gram1392_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a091a38791748793a983978398739740981087a380a3a073a34140319143a47143717031) = box27686_23_gram1393_run0 :=
  box27686_23_gram1393_run0_eq

def box27686_23_gram1393 : Tree 12 := .close 22 0xa094a983a0739073a091a38791748793a983978398739740981087a380a3a073a34140319143a47143717031
private theorem box27686_23_gram1393_checked : box27686_23_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1392_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1393_run (by decide +kernel)

private def box27686_23_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1392_right.bind (run row27686Orientation.signs 13 0x9073987150419740914087a3a34140319143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1394_run0 : Option (Grid 12) := box27686_23_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1394_run0_eq : (box27686_23_gram1392_right.bind (run row27686Orientation.signs 13 0x9073987150419740914087a3a34140319143a471a37143717031)) = box27686_23_gram1394_run0 := by decide +kernel

private theorem box27686_23_gram1394_run : box27686_23_gram1392_right.bind (run row27686Orientation.signs 13 0x9073987150419740914087a3a34140319143a471a37143717031) = box27686_23_gram1394_run0 :=
  box27686_23_gram1394_run0_eq

private def box27686_23_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1394_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1394_left : Option (Grid 12) := box27686_23_gram1394_leftRows.map Grid.ofRows
private theorem box27686_23_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1394_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1394_left := by decide +kernel

private def box27686_23_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1394_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1394_right : Option (Grid 12) := box27686_23_gram1394_rightRows.map Grid.ofRows
private theorem box27686_23_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1394_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1394_right := by decide +kernel

private def box27686_23_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1394_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_23_gram1395_run0 : Option (Grid 12) := box27686_23_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1395_run0_eq : (box27686_23_gram1394_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_23_gram1395_run0 := by decide +kernel

private theorem box27686_23_gram1395_run : box27686_23_gram1394_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_23_gram1395_run0 :=
  box27686_23_gram1395_run0_eq

def box27686_23_gram1395 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_23_gram1395_checked : box27686_23_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1394_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1395_run (by decide +kernel)

private def box27686_23_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1394_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a9409740a983a073a471a051a341))).map Grid.toRows)
private def box27686_23_gram1396_run0 : Option (Grid 12) := box27686_23_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1396_run0_eq : (box27686_23_gram1394_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a9409740a983a073a471a051a341)) = box27686_23_gram1396_run0 := by decide +kernel

private theorem box27686_23_gram1396_run : box27686_23_gram1394_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a9409740a983a073a471a051a341) = box27686_23_gram1396_run0 :=
  box27686_23_gram1396_run0_eq

def box27686_23_gram1396 : Tree 12 := .close 13 0x93a898a3a9839873a341a490a9409740a983a073a471a051a341
private theorem box27686_23_gram1396_checked : box27686_23_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1394_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1396_run (by decide +kernel)

def box27686_23_gram1394 : Tree 12 := .split 13 0x9073987150419740914087a3a34140319143a471a37143717031 1 10 (128517674419536) box27686_23_gram1395 box27686_23_gram1396
private theorem box27686_23_gram1394_checked : box27686_23_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1392_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1394_run box27686_23_gram1394_left_eq box27686_23_gram1394_right_eq box27686_23_gram1395_checked box27686_23_gram1396_checked

def box27686_23_gram1392 : Tree 12 := .split 2 0x97419173 1 7 (-105745263104633) box27686_23_gram1393 box27686_23_gram1394
private theorem box27686_23_gram1392_checked : box27686_23_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1391_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1392_run box27686_23_gram1392_left_eq box27686_23_gram1392_right_eq box27686_23_gram1393_checked box27686_23_gram1394_checked

private theorem box27686_23_gram1397_run : box27686_23_gram1391_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1391_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1391_right

private def box27686_23_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1391_right 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1397_left : Option (Grid 12) := box27686_23_gram1397_leftRows.map Grid.ofRows
private theorem box27686_23_gram1397_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1391_right 0 0 1 7 (-105745263104633) false = box27686_23_gram1397_left := by decide +kernel

private def box27686_23_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1391_right 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1397_right : Option (Grid 12) := box27686_23_gram1397_rightRows.map Grid.ofRows
private theorem box27686_23_gram1397_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1391_right 0 0 1 7 (-105745263104633) true = box27686_23_gram1397_right := by decide +kernel

private def box27686_23_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1397_left.bind (run row27686Orientation.signs 21 0xa0949074a98397839873a0739840974084a797a387a380a3a3414031a9408493a073a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1398_run0 : Option (Grid 12) := box27686_23_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1398_run0_eq : (box27686_23_gram1397_left.bind (run row27686Orientation.signs 21 0xa0949074a98397839873a0739840974084a797a387a380a3a3414031a9408493a073a471a37143717031)) = box27686_23_gram1398_run0 := by decide +kernel

private theorem box27686_23_gram1398_run : box27686_23_gram1397_left.bind (run row27686Orientation.signs 21 0xa0949074a98397839873a0739840974084a797a387a380a3a3414031a9408493a073a471a37143717031) = box27686_23_gram1398_run0 :=
  box27686_23_gram1398_run0_eq

def box27686_23_gram1398 : Tree 12 := .close 21 0xa0949074a98397839873a0739840974084a797a387a380a3a3414031a9408493a073a471a37143717031
private theorem box27686_23_gram1398_checked : box27686_23_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1397_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1398_run (by decide +kernel)

private def box27686_23_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1397_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b27382735273917387a1ba81b7818741b7a8b398b19884a752b69174819397839873b573b273917387a1ba81b781b7a8b398b198917481939783987387a1ba819740b1988193b18391739073b39891748793849381939783987397409140981097a387a380a32173a0735371a34140313270a940a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1399_run0 : Option (Grid 12) := box27686_23_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1399_run0_eq : (box27686_23_gram1397_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b27382735273917387a1ba81b7818741b7a8b398b19884a752b69174819397839873b573b273917387a1ba81b781b7a8b398b198917481939783987387a1ba819740b1988193b18391739073b39891748793849381939783987397409140981097a387a380a32173a0735371a34140313270a940a073914375a1a471a37143717031)) = box27686_23_gram1399_run0 := by decide +kernel

private def box27686_23_gram1399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1399_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b27382735273917387a1ba81b7818741b7a8b398b19884a752b69174819397839873b573b273917387a1ba81b781b7a8b398b198917481939783987387a1ba819740))).map Grid.toRows)
private def box27686_23_gram1399_run32 : Option (Grid 12) := box27686_23_gram1399_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1399_run32_eq : (box27686_23_gram1399_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b27382735273917387a1ba81b7818741b7a8b398b19884a752b69174819397839873b573b273917387a1ba81b781b7a8b398b198917481939783987387a1ba819740)) = box27686_23_gram1399_run32 := by decide +kernel

private def box27686_23_gram1399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1399_run32.bind (run row27686Orientation.signs 16 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b273))).map Grid.toRows)
private def box27686_23_gram1399_run64 : Option (Grid 12) := box27686_23_gram1399_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1399_run64_eq : (box27686_23_gram1399_run32.bind (run row27686Orientation.signs 16 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b273)) = box27686_23_gram1399_run64 := by decide +kernel

private theorem box27686_23_gram1399_run : box27686_23_gram1397_right.bind (run row27686Orientation.signs 80 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b27382735273917387a1ba81b7818741b7a8b398b19884a752b69174819397839873b573b273917387a1ba81b781b7a8b398b198917481939783987387a1ba819740b1988193b18391739073b39891748793849381939783987397409140981097a387a380a32173a0735371a34140313270a940a073914375a1a471a37143717031) = box27686_23_gram1399_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b27382735273917387a1ba81b7818741b7a8b398b19884a752b69174819397839873b573b273917387a1ba81b781b7a8b398b198917481939783987387a1ba819740b1988193b18391739073b39891748793849381939783987397409140981097a387a380a32173a0735371a34140313270a940a073914375a1a471a37143717031 box27686_23_gram1399_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b27382735273917387a1ba81b7818741b7a8b398b19884a752b69174819397839873b573b273917387a1ba81b781b7a8b398b198917481939783987387a1ba819740 box27686_23_gram1399_run32_eq (box27686_23_gram1399_run64_eq))

def box27686_23_gram1399 : Tree 12 := .close 80 0xb753b562b732b2818271b398b19852b6b1a5b2659174819397839873b573b27382735273917387a1ba81b7818741b7a8b398b19884a752b69174819397839873b573b273917387a1ba81b781b7a8b398b198917481939783987387a1ba819740b1988193b18391739073b39891748793849381939783987397409140981097a387a380a32173a0735371a34140313270a940a073914375a1a471a37143717031
private theorem box27686_23_gram1399_checked : box27686_23_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1397_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1399_run (by decide +kernel)

def box27686_23_gram1397 : Tree 12 := .split 0 0x0 1 7 (-105745263104633) box27686_23_gram1398 box27686_23_gram1399
private theorem box27686_23_gram1397_checked : box27686_23_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1391_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1397_run box27686_23_gram1397_left_eq box27686_23_gram1397_right_eq box27686_23_gram1398_checked box27686_23_gram1399_checked

def box27686_23_gram1391 : Tree 12 := .split 0 0x0 3 7 (30678468893283) box27686_23_gram1392 box27686_23_gram1397
theorem box27686_23_gram1391_checked : box27686_23_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1390_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1391_run box27686_23_gram1391_left_eq box27686_23_gram1391_right_eq box27686_23_gram1392_checked box27686_23_gram1397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
