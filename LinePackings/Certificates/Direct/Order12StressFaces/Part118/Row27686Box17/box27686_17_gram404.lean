module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram390_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_17_gram404_run0 : Option (Grid 12) := box27686_17_gram404_run0Rows.map Grid.ofRows
private theorem box27686_17_gram404_run0_eq : (box27686_17_gram390_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram404_run0 := by decide +kernel

private theorem box27686_17_gram404_run : box27686_17_gram390_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram404_run0 :=
  box27686_17_gram404_run0_eq

private def box27686_17_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram404_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram404_left : Option (Grid 12) := box27686_17_gram404_leftRows.map Grid.ofRows
private theorem box27686_17_gram404_left_eq : splitChild? row27686Orientation.signs box27686_17_gram404_run0 0 0 3 7 (4418503317507) false = box27686_17_gram404_left := by decide +kernel

private def box27686_17_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram404_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram404_right : Option (Grid 12) := box27686_17_gram404_rightRows.map Grid.ofRows
private theorem box27686_17_gram404_right_eq : splitChild? row27686Orientation.signs box27686_17_gram404_run0 0 0 3 7 (4418503317507) true = box27686_17_gram404_right := by decide +kernel

private def box27686_17_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram404_left.bind (run row27686Orientation.signs 4 0x87a3a34191434371))).map Grid.toRows)
private def box27686_17_gram405_run0 : Option (Grid 12) := box27686_17_gram405_run0Rows.map Grid.ofRows
private theorem box27686_17_gram405_run0_eq : (box27686_17_gram404_left.bind (run row27686Orientation.signs 4 0x87a3a34191434371)) = box27686_17_gram405_run0 := by decide +kernel

private theorem box27686_17_gram405_run : box27686_17_gram404_left.bind (run row27686Orientation.signs 4 0x87a3a34191434371) = box27686_17_gram405_run0 :=
  box27686_17_gram405_run0_eq

private def box27686_17_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram405_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram405_left : Option (Grid 12) := box27686_17_gram405_leftRows.map Grid.ofRows
private theorem box27686_17_gram405_left_eq : splitChild? row27686Orientation.signs box27686_17_gram405_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram405_left := by decide +kernel

private def box27686_17_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram405_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram405_right : Option (Grid 12) := box27686_17_gram405_rightRows.map Grid.ofRows
private theorem box27686_17_gram405_right_eq : splitChild? row27686Orientation.signs box27686_17_gram405_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram405_right := by decide +kernel

private def box27686_17_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram405_left.bind (run row27686Orientation.signs 19 0x87939840974084a78793849390738073809198714031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_17_gram406_run0 : Option (Grid 12) := box27686_17_gram406_run0Rows.map Grid.ofRows
private theorem box27686_17_gram406_run0_eq : (box27686_17_gram405_left.bind (run row27686Orientation.signs 19 0x87939840974084a78793849390738073809198714031974087a39143a471a371437197417031)) = box27686_17_gram406_run0 := by decide +kernel

private theorem box27686_17_gram406_run : box27686_17_gram405_left.bind (run row27686Orientation.signs 19 0x87939840974084a78793849390738073809198714031974087a39143a471a371437197417031) = box27686_17_gram406_run0 :=
  box27686_17_gram406_run0_eq

private def box27686_17_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram406_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram406_left : Option (Grid 12) := box27686_17_gram406_leftRows.map Grid.ofRows
private theorem box27686_17_gram406_left_eq : splitChild? row27686Orientation.signs box27686_17_gram406_run0 0 0 1 10 (149506922515527) false = box27686_17_gram406_left := by decide +kernel

private def box27686_17_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram406_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram406_right : Option (Grid 12) := box27686_17_gram406_rightRows.map Grid.ofRows
private theorem box27686_17_gram406_right_eq : splitChild? row27686Orientation.signs box27686_17_gram406_run0 0 0 1 10 (149506922515527) true = box27686_17_gram406_right := by decide +kernel

private def box27686_17_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram406_left.bind (run row27686Orientation.signs 15 0xa9409073a051503197a387a3a98350735371a341a94075a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram407_run0 : Option (Grid 12) := box27686_17_gram407_run0Rows.map Grid.ofRows
private theorem box27686_17_gram407_run0_eq : (box27686_17_gram406_left.bind (run row27686Orientation.signs 15 0xa9409073a051503197a387a3a98350735371a341a94075a1a471a371a051)) = box27686_17_gram407_run0 := by decide +kernel

private theorem box27686_17_gram407_run : box27686_17_gram406_left.bind (run row27686Orientation.signs 15 0xa9409073a051503197a387a3a98350735371a341a94075a1a471a371a051) = box27686_17_gram407_run0 :=
  box27686_17_gram407_run0_eq

private def box27686_17_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram407_run0 0 0 3 7 (-1543093829064) false).map Grid.toRows)
private def box27686_17_gram407_left : Option (Grid 12) := box27686_17_gram407_leftRows.map Grid.ofRows
private theorem box27686_17_gram407_left_eq : splitChild? row27686Orientation.signs box27686_17_gram407_run0 0 0 3 7 (-1543093829064) false = box27686_17_gram407_left := by decide +kernel

private def box27686_17_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram407_run0 0 0 3 7 (-1543093829064) true).map Grid.toRows)
private def box27686_17_gram407_right : Option (Grid 12) := box27686_17_gram407_rightRows.map Grid.ofRows
private theorem box27686_17_gram407_right_eq : splitChild? row27686Orientation.signs box27686_17_gram407_run0 0 0 3 7 (-1543093829064) true = box27686_17_gram407_right := by decide +kernel

private def box27686_17_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram407_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573ba32b3a9b398b265b7839873b573a273527332709740b398b794a983b7839873a3717031))).map Grid.toRows)
private def box27686_17_gram408_run0 : Option (Grid 12) := box27686_17_gram408_run0Rows.map Grid.ofRows
private theorem box27686_17_gram408_run0_eq : (box27686_17_gram407_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573ba32b3a9b398b265b7839873b573a273527332709740b398b794a983b7839873a3717031)) = box27686_17_gram408_run0 := by decide +kernel

private theorem box27686_17_gram408_run : box27686_17_gram407_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573ba32b3a9b398b265b7839873b573a273527332709740b398b794a983b7839873a3717031) = box27686_17_gram408_run0 :=
  box27686_17_gram408_run0_eq

def box27686_17_gram408 : Tree 12 := .close 21 0x52b6b2a3b573ba32b3a9b398b265b7839873b573a273527332709740b398b794a983b7839873a3717031
private theorem box27686_17_gram408_checked : box27686_17_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram408_run (by decide +kernel)

private def box27686_17_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram407_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b3a9b398b79497a3a983b7839873a3717031))).map Grid.toRows)
private def box27686_17_gram409_run0 : Option (Grid 12) := box27686_17_gram409_run0Rows.map Grid.ofRows
private theorem box27686_17_gram409_run0_eq : (box27686_17_gram407_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b3a9b398b79497a3a983b7839873a3717031)) = box27686_17_gram409_run0 := by decide +kernel

private theorem box27686_17_gram409_run : box27686_17_gram407_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b3a9b398b79497a3a983b7839873a3717031) = box27686_17_gram409_run0 :=
  box27686_17_gram409_run0_eq

def box27686_17_gram409 : Tree 12 := .close 15 0x52b6b2a3b573a27352733270b3a9b398b79497a3a983b7839873a3717031
private theorem box27686_17_gram409_checked : box27686_17_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram407_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram409_run (by decide +kernel)

def box27686_17_gram407 : Tree 12 := .split 15 0xa9409073a051503197a387a3a98350735371a341a94075a1a471a371a051 3 7 (-1543093829064) box27686_17_gram408 box27686_17_gram409
private theorem box27686_17_gram407_checked : box27686_17_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram406_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram407_run box27686_17_gram407_left_eq box27686_17_gram407_right_eq box27686_17_gram408_checked box27686_17_gram409_checked

private def box27686_17_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram406_right.bind (run row27686Orientation.signs 13 0x9740b398879390739783987387a39783a34187a375a1a471a371))).map Grid.toRows)
private def box27686_17_gram410_run0 : Option (Grid 12) := box27686_17_gram410_run0Rows.map Grid.ofRows
private theorem box27686_17_gram410_run0_eq : (box27686_17_gram406_right.bind (run row27686Orientation.signs 13 0x9740b398879390739783987387a39783a34187a375a1a471a371)) = box27686_17_gram410_run0 := by decide +kernel

private theorem box27686_17_gram410_run : box27686_17_gram406_right.bind (run row27686Orientation.signs 13 0x9740b398879390739783987387a39783a34187a375a1a471a371) = box27686_17_gram410_run0 :=
  box27686_17_gram410_run0_eq

private def box27686_17_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram410_run0 0 0 3 7 (-1543093829064) false).map Grid.toRows)
private def box27686_17_gram410_left : Option (Grid 12) := box27686_17_gram410_leftRows.map Grid.ofRows
private theorem box27686_17_gram410_left_eq : splitChild? row27686Orientation.signs box27686_17_gram410_run0 0 0 3 7 (-1543093829064) false = box27686_17_gram410_left := by decide +kernel

private def box27686_17_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram410_run0 0 0 3 7 (-1543093829064) true).map Grid.toRows)
private def box27686_17_gram410_right : Option (Grid 12) := box27686_17_gram410_rightRows.map Grid.ofRows
private theorem box27686_17_gram410_right_eq : splitChild? row27686Orientation.signs box27686_17_gram410_run0 0 0 3 7 (-1543093829064) true = box27686_17_gram410_right := by decide +kernel

private def box27686_17_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram410_left.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573b562b352ba32b732b7a8b39852b6b265b2a39873b573ba329740b398b265b794b78397839873b573a27352735371403132709740b398b79487a375a38793b783978398739073a371537143717031))).map Grid.toRows)
private def box27686_17_gram411_run0 : Option (Grid 12) := box27686_17_gram411_run0Rows.map Grid.ofRows
private theorem box27686_17_gram411_run0_eq : (box27686_17_gram410_left.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573b562b352ba32b732b7a8b39852b6b265b2a39873b573ba329740b398b265b794b78397839873b573a27352735371403132709740b398b79487a375a38793b783978398739073a371537143717031)) = box27686_17_gram411_run0 := by decide +kernel

private def box27686_17_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram411_run0.bind (run row27686Orientation.signs 11 0x32b5b265b2a3b573b562b352ba32b732b7a8b39852b6))).map Grid.toRows)
private def box27686_17_gram411_run32 : Option (Grid 12) := box27686_17_gram411_run32Rows.map Grid.ofRows
private theorem box27686_17_gram411_run32_eq : (box27686_17_gram411_run0.bind (run row27686Orientation.signs 11 0x32b5b265b2a3b573b562b352ba32b732b7a8b39852b6)) = box27686_17_gram411_run32 := by decide +kernel

private theorem box27686_17_gram411_run : box27686_17_gram410_left.bind (run row27686Orientation.signs 43 0x32b5b265b2a3b573b562b352ba32b732b7a8b39852b6b265b2a39873b573ba329740b398b265b794b78397839873b573a27352735371403132709740b398b79487a375a38793b783978398739073a371537143717031) = box27686_17_gram411_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x32b5b265b2a3b573b562b352ba32b732b7a8b39852b6b265b2a39873b573ba329740b398b265b794b78397839873b573a27352735371403132709740b398b79487a375a38793b783978398739073a371537143717031 box27686_17_gram411_run0_eq (box27686_17_gram411_run32_eq)

def box27686_17_gram411 : Tree 12 := .close 43 0x32b5b265b2a3b573b562b352ba32b732b7a8b39852b6b265b2a39873b573ba329740b398b265b794b78397839873b573a27352735371403132709740b398b79487a375a38793b783978398739073a371537143717031
private theorem box27686_17_gram411_checked : box27686_17_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram411_run (by decide +kernel)

private def box27686_17_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram410_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573527391739740b398b79487a3b78397839873a273a34140313270974043717031))).map Grid.toRows)
private def box27686_17_gram412_run0 : Option (Grid 12) := box27686_17_gram412_run0Rows.map Grid.ofRows
private theorem box27686_17_gram412_run0_eq : (box27686_17_gram410_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573527391739740b398b79487a3b78397839873a273a34140313270974043717031)) = box27686_17_gram412_run0 := by decide +kernel

private theorem box27686_17_gram412_run : box27686_17_gram410_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573527391739740b398b79487a3b78397839873a273a34140313270974043717031) = box27686_17_gram412_run0 :=
  box27686_17_gram412_run0_eq

def box27686_17_gram412 : Tree 12 := .close 31 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573527391739740b398b79487a3b78397839873a273a34140313270974043717031
private theorem box27686_17_gram412_checked : box27686_17_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram410_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram412_run (by decide +kernel)

def box27686_17_gram410 : Tree 12 := .split 13 0x9740b398879390739783987387a39783a34187a375a1a471a371 3 7 (-1543093829064) box27686_17_gram411 box27686_17_gram412
private theorem box27686_17_gram410_checked : box27686_17_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram406_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram410_run box27686_17_gram410_left_eq box27686_17_gram410_right_eq box27686_17_gram411_checked box27686_17_gram412_checked

def box27686_17_gram406 : Tree 12 := .split 19 0x87939840974084a78793849390738073809198714031974087a39143a471a371437197417031 1 10 (149506922515527) box27686_17_gram407 box27686_17_gram410
private theorem box27686_17_gram406_checked : box27686_17_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram405_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram406_run box27686_17_gram406_left_eq box27686_17_gram406_right_eq box27686_17_gram407_checked box27686_17_gram410_checked

private def box27686_17_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram405_right.bind (run row27686Orientation.signs 19 0x984084939810217380738471973150314031327087a375a38473914387a1a371537143717031))).map Grid.toRows)
private def box27686_17_gram413_run0 : Option (Grid 12) := box27686_17_gram413_run0Rows.map Grid.ofRows
private theorem box27686_17_gram413_run0_eq : (box27686_17_gram405_right.bind (run row27686Orientation.signs 19 0x984084939810217380738471973150314031327087a375a38473914387a1a371537143717031)) = box27686_17_gram413_run0 := by decide +kernel

private theorem box27686_17_gram413_run : box27686_17_gram405_right.bind (run row27686Orientation.signs 19 0x984084939810217380738471973150314031327087a375a38473914387a1a371537143717031) = box27686_17_gram413_run0 :=
  box27686_17_gram413_run0_eq

private def box27686_17_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram413_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram413_left : Option (Grid 12) := box27686_17_gram413_leftRows.map Grid.ofRows
private theorem box27686_17_gram413_left_eq : splitChild? row27686Orientation.signs box27686_17_gram413_run0 0 0 1 10 (149506922515527) false = box27686_17_gram413_left := by decide +kernel

private def box27686_17_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram413_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram413_right : Option (Grid 12) := box27686_17_gram413_rightRows.map Grid.ofRows
private theorem box27686_17_gram413_right_eq : splitChild? row27686Orientation.signs box27686_17_gram413_run0 0 0 1 10 (149506922515527) true = box27686_17_gram413_right := by decide +kernel

private def box27686_17_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram413_left.bind (run row27686Orientation.signs 8 0x97406320605250315273537175a1a471))).map Grid.toRows)
private def box27686_17_gram414_run0 : Option (Grid 12) := box27686_17_gram414_run0Rows.map Grid.ofRows
private theorem box27686_17_gram414_run0_eq : (box27686_17_gram413_left.bind (run row27686Orientation.signs 8 0x97406320605250315273537175a1a471)) = box27686_17_gram414_run0 := by decide +kernel

private theorem box27686_17_gram414_run : box27686_17_gram413_left.bind (run row27686Orientation.signs 8 0x97406320605250315273537175a1a471) = box27686_17_gram414_run0 :=
  box27686_17_gram414_run0_eq

private def box27686_17_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram414_run0 0 0 3 7 (-1543093829064) false).map Grid.toRows)
private def box27686_17_gram414_left : Option (Grid 12) := box27686_17_gram414_leftRows.map Grid.ofRows
private theorem box27686_17_gram414_left_eq : splitChild? row27686Orientation.signs box27686_17_gram414_run0 0 0 3 7 (-1543093829064) false = box27686_17_gram414_left := by decide +kernel

private def box27686_17_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram414_run0 0 0 3 7 (-1543093829064) true).map Grid.toRows)
private def box27686_17_gram414_right : Option (Grid 12) := box27686_17_gram414_rightRows.map Grid.ofRows
private theorem box27686_17_gram414_right_eq : splitChild? row27686Orientation.signs box27686_17_gram414_run0 0 0 3 7 (-1543093829064) true = box27686_17_gram414_right := by decide +kernel

private def box27686_17_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram414_left.bind (run row27686Orientation.signs 32 0xa965a693a67396737692956276919671632196b861a5987395739173a621862192a0a9409740914061a592a390a3a273827381732173765363525371a0514031a6213270a94061a587a375a38793a983a27352732173a0735073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram415_run0 : Option (Grid 12) := box27686_17_gram415_run0Rows.map Grid.ofRows
private theorem box27686_17_gram415_run0_eq : (box27686_17_gram414_left.bind (run row27686Orientation.signs 32 0xa965a693a67396737692956276919671632196b861a5987395739173a621862192a0a9409740914061a592a390a3a273827381732173765363525371a0514031a6213270a94061a587a375a38793a983a27352732173a0735073a6536352a3715371437170313270)) = box27686_17_gram415_run0 := by decide +kernel

private def box27686_17_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram415_run0.bind (run row27686Orientation.signs 20 0xa965a693a67396737692956276919671632196b861a5987395739173a621862192a0a94097409140))).map Grid.toRows)
private def box27686_17_gram415_run32 : Option (Grid 12) := box27686_17_gram415_run32Rows.map Grid.ofRows
private theorem box27686_17_gram415_run32_eq : (box27686_17_gram415_run0.bind (run row27686Orientation.signs 20 0xa965a693a67396737692956276919671632196b861a5987395739173a621862192a0a94097409140)) = box27686_17_gram415_run32 := by decide +kernel

private theorem box27686_17_gram415_run : box27686_17_gram414_left.bind (run row27686Orientation.signs 52 0xa965a693a67396737692956276919671632196b861a5987395739173a621862192a0a9409740914061a592a390a3a273827381732173765363525371a0514031a6213270a94061a587a375a38793a983a27352732173a0735073a6536352a3715371437170313270) = box27686_17_gram415_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa965a693a67396737692956276919671632196b861a5987395739173a621862192a0a9409740914061a592a390a3a273827381732173765363525371a0514031a6213270a94061a587a375a38793a983a27352732173a0735073a6536352a3715371437170313270 box27686_17_gram415_run0_eq (box27686_17_gram415_run32_eq)

def box27686_17_gram415 : Tree 12 := .close 52 0xa965a693a67396737692956276919671632196b861a5987395739173a621862192a0a9409740914061a592a390a3a273827381732173765363525371a0514031a6213270a94061a587a375a38793a983a27352732173a0735073a6536352a3715371437170313270
private theorem box27686_17_gram415_checked : box27686_17_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram414_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram415_run (by decide +kernel)

private def box27686_17_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram414_right.bind (run row27686Orientation.signs 32 0x8162869196818261862186b996b896a561a598739573827391739671a6218621a9409740914061a597a387a390a38793a9839873a273827381732173a0518741a3414031a6213270a940974061a587a38493a2732173a0735073a653765391436352a37163715371437170313270))).map Grid.toRows)
private def box27686_17_gram416_run0 : Option (Grid 12) := box27686_17_gram416_run0Rows.map Grid.ofRows
private theorem box27686_17_gram416_run0_eq : (box27686_17_gram414_right.bind (run row27686Orientation.signs 32 0x8162869196818261862186b996b896a561a598739573827391739671a6218621a9409740914061a597a387a390a38793a9839873a273827381732173a0518741a3414031a6213270a940974061a587a38493a2732173a0735073a653765391436352a37163715371437170313270)) = box27686_17_gram416_run0 := by decide +kernel

private def box27686_17_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram416_run0.bind (run row27686Orientation.signs 23 0x8162869196818261862186b996b896a561a598739573827391739671a6218621a9409740914061a597a387a390a3))).map Grid.toRows)
private def box27686_17_gram416_run32 : Option (Grid 12) := box27686_17_gram416_run32Rows.map Grid.ofRows
private theorem box27686_17_gram416_run32_eq : (box27686_17_gram416_run0.bind (run row27686Orientation.signs 23 0x8162869196818261862186b996b896a561a598739573827391739671a6218621a9409740914061a597a387a390a3)) = box27686_17_gram416_run32 := by decide +kernel

private theorem box27686_17_gram416_run : box27686_17_gram414_right.bind (run row27686Orientation.signs 55 0x8162869196818261862186b996b896a561a598739573827391739671a6218621a9409740914061a597a387a390a38793a9839873a273827381732173a0518741a3414031a6213270a940974061a587a38493a2732173a0735073a653765391436352a37163715371437170313270) = box27686_17_gram416_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x8162869196818261862186b996b896a561a598739573827391739671a6218621a9409740914061a597a387a390a38793a9839873a273827381732173a0518741a3414031a6213270a940974061a587a38493a2732173a0735073a653765391436352a37163715371437170313270 box27686_17_gram416_run0_eq (box27686_17_gram416_run32_eq)

def box27686_17_gram416 : Tree 12 := .close 55 0x8162869196818261862186b996b896a561a598739573827391739671a6218621a9409740914061a597a387a390a38793a9839873a273827381732173a0518741a3414031a6213270a940974061a587a38493a2732173a0735073a653765391436352a37163715371437170313270
private theorem box27686_17_gram416_checked : box27686_17_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram414_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram416_run (by decide +kernel)

def box27686_17_gram414 : Tree 12 := .split 8 0x97406320605250315273537175a1a471 3 7 (-1543093829064) box27686_17_gram415 box27686_17_gram416
private theorem box27686_17_gram414_checked : box27686_17_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram413_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram414_run box27686_17_gram414_left_eq box27686_17_gram414_right_eq box27686_17_gram415_checked box27686_17_gram416_checked

private def box27686_17_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram413_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a621a94061a5a62161a5a653635282a1a05150316320a67587a3a273527360525371a3415273507375a1a471))).map Grid.toRows)
private def box27686_17_gram417_run0 : Option (Grid 12) := box27686_17_gram417_run0Rows.map Grid.ofRows
private theorem box27686_17_gram417_run0_eq : (box27686_17_gram413_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a621a94061a5a62161a5a653635282a1a05150316320a67587a3a273527360525371a3415273507375a1a471)) = box27686_17_gram417_run0 := by decide +kernel

private theorem box27686_17_gram417_run : box27686_17_gram413_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a621a94061a5a62161a5a653635282a1a05150316320a67587a3a273527360525371a3415273507375a1a471) = box27686_17_gram417_run0 :=
  box27686_17_gram417_run0_eq

private def box27686_17_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram417_run0 0 0 3 7 (-1543093829064) false).map Grid.toRows)
private def box27686_17_gram417_left : Option (Grid 12) := box27686_17_gram417_leftRows.map Grid.ofRows
private theorem box27686_17_gram417_left_eq : splitChild? row27686Orientation.signs box27686_17_gram417_run0 0 0 3 7 (-1543093829064) false = box27686_17_gram417_left := by decide +kernel

private def box27686_17_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram417_run0 0 0 3 7 (-1543093829064) true).map Grid.toRows)
private def box27686_17_gram417_right : Option (Grid 12) := box27686_17_gram417_rightRows.map Grid.ofRows
private theorem box27686_17_gram417_right_eq : splitChild? row27686Orientation.signs box27686_17_gram417_run0 0 0 3 7 (-1543093829064) true = box27686_17_gram417_right := by decide +kernel

private def box27686_17_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram417_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b698739673769296716371a62186216321a940974086b996b861a5a67592a390a397839873a273827391738173217376a282a196714031a621862192a03270a9409740914087a375a390a3a27382732173a073914376a2a371437170313270))).map Grid.toRows)
private def box27686_17_gram418_run0 : Option (Grid 12) := box27686_17_gram418_run0Rows.map Grid.ofRows
private theorem box27686_17_gram418_run0_eq : (box27686_17_gram417_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b698739673769296716371a62186216321a940974086b996b861a5a67592a390a397839873a273827391738173217376a282a196714031a621862192a03270a9409740914087a375a390a3a27382732173a073914376a2a371437170313270)) = box27686_17_gram418_run0 := by decide +kernel

private def box27686_17_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram418_run0.bind (run row27686Orientation.signs 20 0x63a996b863b8b39898b698739673769296716371a62186216321a940974086b996b861a5a67592a3))).map Grid.toRows)
private def box27686_17_gram418_run32 : Option (Grid 12) := box27686_17_gram418_run32Rows.map Grid.ofRows
private theorem box27686_17_gram418_run32_eq : (box27686_17_gram418_run0.bind (run row27686Orientation.signs 20 0x63a996b863b8b39898b698739673769296716371a62186216321a940974086b996b861a5a67592a3)) = box27686_17_gram418_run32 := by decide +kernel

private theorem box27686_17_gram418_run : box27686_17_gram417_left.bind (run row27686Orientation.signs 52 0x63a996b863b8b39898b698739673769296716371a62186216321a940974086b996b861a5a67592a390a397839873a273827391738173217376a282a196714031a621862192a03270a9409740914087a375a390a3a27382732173a073914376a2a371437170313270) = box27686_17_gram418_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63a996b863b8b39898b698739673769296716371a62186216321a940974086b996b861a5a67592a390a397839873a273827391738173217376a282a196714031a621862192a03270a9409740914087a375a390a3a27382732173a073914376a2a371437170313270 box27686_17_gram418_run0_eq (box27686_17_gram418_run32_eq)

def box27686_17_gram418 : Tree 12 := .close 52 0x63a996b863b8b39898b698739673769296716371a62186216321a940974086b996b861a5a67592a390a397839873a273827391738173217376a282a196714031a621862192a03270a9409740914087a375a390a3a27382732173a073914376a2a371437170313270
private theorem box27686_17_gram418_checked : box27686_17_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram418_run (by decide +kernel)

private def box27686_17_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram417_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965609490a3a6939673957376926072956264a17691967153716451a621632192a0a9409740914096b861a592a390a3978398735273217376a2a051a34150314031a621862192a03270a940974061a5a67587a375a390a3a27382732173a0739143537143717031a6213270))).map Grid.toRows)
private def box27686_17_gram419_run0 : Option (Grid 12) := box27686_17_gram419_run0Rows.map Grid.ofRows
private theorem box27686_17_gram419_run0_eq : (box27686_17_gram417_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965609490a3a6939673957376926072956264a17691967153716451a621632192a0a9409740914096b861a592a390a3978398735273217376a2a051a34150314031a621862192a03270a940974061a5a67587a375a390a3a27382732173a0739143537143717031a6213270)) = box27686_17_gram419_run0 := by decide +kernel

private def box27686_17_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram419_run0.bind (run row27686Orientation.signs 25 0xa09696a5a695a965609490a3a6939673957376926072956264a17691967153716451a621632192a0a9409740914096b861a5))).map Grid.toRows)
private def box27686_17_gram419_run32 : Option (Grid 12) := box27686_17_gram419_run32Rows.map Grid.ofRows
private theorem box27686_17_gram419_run32_eq : (box27686_17_gram419_run0.bind (run row27686Orientation.signs 25 0xa09696a5a695a965609490a3a6939673957376926072956264a17691967153716451a621632192a0a9409740914096b861a5)) = box27686_17_gram419_run32 := by decide +kernel

private theorem box27686_17_gram419_run : box27686_17_gram417_right.bind (run row27686Orientation.signs 57 0xa09696a5a695a965609490a3a6939673957376926072956264a17691967153716451a621632192a0a9409740914096b861a592a390a3978398735273217376a2a051a34150314031a621862192a03270a940974061a5a67587a375a390a3a27382732173a0739143537143717031a6213270) = box27686_17_gram419_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa09696a5a695a965609490a3a6939673957376926072956264a17691967153716451a621632192a0a9409740914096b861a592a390a3978398735273217376a2a051a34150314031a621862192a03270a940974061a5a67587a375a390a3a27382732173a0739143537143717031a6213270 box27686_17_gram419_run0_eq (box27686_17_gram419_run32_eq)

def box27686_17_gram419 : Tree 12 := .close 57 0xa09696a5a695a965609490a3a6939673957376926072956264a17691967153716451a621632192a0a9409740914096b861a592a390a3978398735273217376a2a051a34150314031a621862192a03270a940974061a5a67587a375a390a3a27382732173a0739143537143717031a6213270
private theorem box27686_17_gram419_checked : box27686_17_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram417_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram419_run (by decide +kernel)

def box27686_17_gram417 : Tree 12 := .split 27 0x61a5a62161a5a62161a5a621a94061a5a62161a5a653635282a1a05150316320a67587a3a273527360525371a3415273507375a1a471 3 7 (-1543093829064) box27686_17_gram418 box27686_17_gram419
private theorem box27686_17_gram417_checked : box27686_17_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram413_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram417_run box27686_17_gram417_left_eq box27686_17_gram417_right_eq box27686_17_gram418_checked box27686_17_gram419_checked

def box27686_17_gram413 : Tree 12 := .split 19 0x984084939810217380738471973150314031327087a375a38473914387a1a371537143717031 1 10 (149506922515527) box27686_17_gram414 box27686_17_gram417
private theorem box27686_17_gram413_checked : box27686_17_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram405_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram413_run box27686_17_gram413_left_eq box27686_17_gram413_right_eq box27686_17_gram414_checked box27686_17_gram417_checked

def box27686_17_gram405 : Tree 12 := .split 4 0x87a3a34191434371 1 7 (-103422215487223) box27686_17_gram406 box27686_17_gram413
private theorem box27686_17_gram405_checked : box27686_17_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram404_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram405_run box27686_17_gram405_left_eq box27686_17_gram405_right_eq box27686_17_gram406_checked box27686_17_gram413_checked

private theorem box27686_17_gram420_run : box27686_17_gram404_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram404_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram404_right

private def box27686_17_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram404_right 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram420_left : Option (Grid 12) := box27686_17_gram420_leftRows.map Grid.ofRows
private theorem box27686_17_gram420_left_eq : splitChild? row27686Orientation.signs box27686_17_gram404_right 0 0 1 7 (-103422215487223) false = box27686_17_gram420_left := by decide +kernel

private def box27686_17_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram404_right 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram420_right : Option (Grid 12) := box27686_17_gram420_rightRows.map Grid.ofRows
private theorem box27686_17_gram420_right_eq : splitChild? row27686Orientation.signs box27686_17_gram404_right 0 0 1 7 (-103422215487223) true = box27686_17_gram420_right := by decide +kernel

private def box27686_17_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram420_left.bind (run row27686Orientation.signs 21 0xb78387939840974084a78793849390739740981080734031327087a350739143a471a371437197417031))).map Grid.toRows)
private def box27686_17_gram421_run0 : Option (Grid 12) := box27686_17_gram421_run0Rows.map Grid.ofRows
private theorem box27686_17_gram421_run0_eq : (box27686_17_gram420_left.bind (run row27686Orientation.signs 21 0xb78387939840974084a78793849390739740981080734031327087a350739143a471a371437197417031)) = box27686_17_gram421_run0 := by decide +kernel

private theorem box27686_17_gram421_run : box27686_17_gram420_left.bind (run row27686Orientation.signs 21 0xb78387939840974084a78793849390739740981080734031327087a350739143a471a371437197417031) = box27686_17_gram421_run0 :=
  box27686_17_gram421_run0_eq

private def box27686_17_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram421_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram421_left : Option (Grid 12) := box27686_17_gram421_leftRows.map Grid.ofRows
private theorem box27686_17_gram421_left_eq : splitChild? row27686Orientation.signs box27686_17_gram421_run0 0 0 1 10 (149506922515527) false = box27686_17_gram421_left := by decide +kernel

private def box27686_17_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram421_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram421_right : Option (Grid 12) := box27686_17_gram421_rightRows.map Grid.ofRows
private theorem box27686_17_gram421_right_eq : splitChild? row27686Orientation.signs box27686_17_gram421_run0 0 0 1 10 (149506922515527) true = box27686_17_gram421_right := by decide +kernel

private def box27686_17_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram421_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a273b3a9b398b79497a3a9839873a341a94087a35273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram422_run0 : Option (Grid 12) := box27686_17_gram422_run0Rows.map Grid.ofRows
private theorem box27686_17_gram422_run0_eq : (box27686_17_gram421_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a273b3a9b398b79497a3a9839873a341a94087a35273a07375a1a471a051a341)) = box27686_17_gram422_run0 := by decide +kernel

private theorem box27686_17_gram422_run : box27686_17_gram421_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a273b3a9b398b79497a3a9839873a341a94087a35273a07375a1a471a051a341) = box27686_17_gram422_run0 :=
  box27686_17_gram422_run0_eq

def box27686_17_gram422 : Tree 12 := .close 19 0x52b6b2a3b573a273b3a9b398b79497a3a9839873a341a94087a35273a07375a1a471a051a341
private theorem box27686_17_gram422_checked : box27686_17_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram421_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram422_run (by decide +kernel)

private def box27686_17_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram421_right.bind (run row27686Orientation.signs 7 0xb398987387a3a34175a1a471a051))).map Grid.toRows)
private def box27686_17_gram423_run0 : Option (Grid 12) := box27686_17_gram423_run0Rows.map Grid.ofRows
private theorem box27686_17_gram423_run0_eq : (box27686_17_gram421_right.bind (run row27686Orientation.signs 7 0xb398987387a3a34175a1a471a051)) = box27686_17_gram423_run0 := by decide +kernel

private theorem box27686_17_gram423_run : box27686_17_gram421_right.bind (run row27686Orientation.signs 7 0xb398987387a3a34175a1a471a051) = box27686_17_gram423_run0 :=
  box27686_17_gram423_run0_eq

private def box27686_17_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram423_run0 0 0 3 7 (10380100464078) false).map Grid.toRows)
private def box27686_17_gram423_left : Option (Grid 12) := box27686_17_gram423_leftRows.map Grid.ofRows
private theorem box27686_17_gram423_left_eq : splitChild? row27686Orientation.signs box27686_17_gram423_run0 0 0 3 7 (10380100464078) false = box27686_17_gram423_left := by decide +kernel

private def box27686_17_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram423_run0 0 0 3 7 (10380100464078) true).map Grid.toRows)
private def box27686_17_gram423_right : Option (Grid 12) := box27686_17_gram423_rightRows.map Grid.ofRows
private theorem box27686_17_gram423_right_eq : splitChild? row27686Orientation.signs box27686_17_gram423_run0 0 0 3 7 (10380100464078) true = box27686_17_gram423_right := by decide +kernel

private def box27686_17_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram423_left.bind (run row27686Orientation.signs 24 0xa15252b6b2a3b5735273ba81b781b398b198b7948793b19397839873a27391738173217332709740b39887a398737031))).map Grid.toRows)
private def box27686_17_gram424_run0 : Option (Grid 12) := box27686_17_gram424_run0Rows.map Grid.ofRows
private theorem box27686_17_gram424_run0_eq : (box27686_17_gram423_left.bind (run row27686Orientation.signs 24 0xa15252b6b2a3b5735273ba81b781b398b198b7948793b19397839873a27391738173217332709740b39887a398737031)) = box27686_17_gram424_run0 := by decide +kernel

private theorem box27686_17_gram424_run : box27686_17_gram423_left.bind (run row27686Orientation.signs 24 0xa15252b6b2a3b5735273ba81b781b398b198b7948793b19397839873a27391738173217332709740b39887a398737031) = box27686_17_gram424_run0 :=
  box27686_17_gram424_run0_eq

def box27686_17_gram424 : Tree 12 := .close 24 0xa15252b6b2a3b5735273ba81b781b398b198b7948793b19397839873a27391738173217332709740b39887a398737031
private theorem box27686_17_gram424_checked : box27686_17_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram423_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram424_run (by decide +kernel)

private def box27686_17_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram423_right.bind (run row27686Orientation.signs 32 0xb265b273b753b562b532b3a9a9b8b7a852b6b375b265b2a38793b7839873b573ba32a9409740b7a8b398b2658793ba83b7839873b573a2735273a0739073a341403132709740b398b79487a38793b783978398739073537143717031))).map Grid.toRows)
private def box27686_17_gram425_run0 : Option (Grid 12) := box27686_17_gram425_run0Rows.map Grid.ofRows
private theorem box27686_17_gram425_run0_eq : (box27686_17_gram423_right.bind (run row27686Orientation.signs 32 0xb265b273b753b562b532b3a9a9b8b7a852b6b375b265b2a38793b7839873b573ba32a9409740b7a8b398b2658793ba83b7839873b573a2735273a0739073a341403132709740b398b79487a38793b783978398739073537143717031)) = box27686_17_gram425_run0 := by decide +kernel

private def box27686_17_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram425_run0.bind (run row27686Orientation.signs 14 0xb265b273b753b562b532b3a9a9b8b7a852b6b375b265b2a38793b783))).map Grid.toRows)
private def box27686_17_gram425_run32 : Option (Grid 12) := box27686_17_gram425_run32Rows.map Grid.ofRows
private theorem box27686_17_gram425_run32_eq : (box27686_17_gram425_run0.bind (run row27686Orientation.signs 14 0xb265b273b753b562b532b3a9a9b8b7a852b6b375b265b2a38793b783)) = box27686_17_gram425_run32 := by decide +kernel

private theorem box27686_17_gram425_run : box27686_17_gram423_right.bind (run row27686Orientation.signs 46 0xb265b273b753b562b532b3a9a9b8b7a852b6b375b265b2a38793b7839873b573ba32a9409740b7a8b398b2658793ba83b7839873b573a2735273a0739073a341403132709740b398b79487a38793b783978398739073537143717031) = box27686_17_gram425_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb265b273b753b562b532b3a9a9b8b7a852b6b375b265b2a38793b7839873b573ba32a9409740b7a8b398b2658793ba83b7839873b573a2735273a0739073a341403132709740b398b79487a38793b783978398739073537143717031 box27686_17_gram425_run0_eq (box27686_17_gram425_run32_eq)

def box27686_17_gram425 : Tree 12 := .close 46 0xb265b273b753b562b532b3a9a9b8b7a852b6b375b265b2a38793b7839873b573ba32a9409740b7a8b398b2658793ba83b7839873b573a2735273a0739073a341403132709740b398b79487a38793b783978398739073537143717031
private theorem box27686_17_gram425_checked : box27686_17_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram423_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram425_run (by decide +kernel)

def box27686_17_gram423 : Tree 12 := .split 7 0xb398987387a3a34175a1a471a051 3 7 (10380100464078) box27686_17_gram424 box27686_17_gram425
private theorem box27686_17_gram423_checked : box27686_17_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram421_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram423_run box27686_17_gram423_left_eq box27686_17_gram423_right_eq box27686_17_gram424_checked box27686_17_gram425_checked

def box27686_17_gram421 : Tree 12 := .split 21 0xb78387939840974084a78793849390739740981080734031327087a350739143a471a371437197417031 1 10 (149506922515527) box27686_17_gram422 box27686_17_gram423
private theorem box27686_17_gram421_checked : box27686_17_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram420_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram421_run box27686_17_gram421_left_eq box27686_17_gram421_right_eq box27686_17_gram422_checked box27686_17_gram423_checked

private def box27686_17_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram420_right.bind (run row27686Orientation.signs 16 0x984084a787938493807380919871974087a3973140319143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram426_run0 : Option (Grid 12) := box27686_17_gram426_run0Rows.map Grid.ofRows
private theorem box27686_17_gram426_run0_eq : (box27686_17_gram420_right.bind (run row27686Orientation.signs 16 0x984084a787938493807380919871974087a3973140319143a471a37143717031)) = box27686_17_gram426_run0 := by decide +kernel

private theorem box27686_17_gram426_run : box27686_17_gram420_right.bind (run row27686Orientation.signs 16 0x984084a787938493807380919871974087a3973140319143a471a37143717031) = box27686_17_gram426_run0 :=
  box27686_17_gram426_run0_eq

private def box27686_17_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram426_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram426_left : Option (Grid 12) := box27686_17_gram426_leftRows.map Grid.ofRows
private theorem box27686_17_gram426_left_eq : splitChild? row27686Orientation.signs box27686_17_gram426_run0 0 0 1 10 (149506922515527) false = box27686_17_gram426_left := by decide +kernel

private def box27686_17_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram426_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram426_right : Option (Grid 12) := box27686_17_gram426_rightRows.map Grid.ofRows
private theorem box27686_17_gram426_right_eq : splitChild? row27686Orientation.signs box27686_17_gram426_run0 0 0 1 10 (149506922515527) true = box27686_17_gram426_right := by decide +kernel

private def box27686_17_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram426_left.bind (run row27686Orientation.signs 5 0xa940a07375a1a471a341))).map Grid.toRows)
private def box27686_17_gram427_run0 : Option (Grid 12) := box27686_17_gram427_run0Rows.map Grid.ofRows
private theorem box27686_17_gram427_run0_eq : (box27686_17_gram426_left.bind (run row27686Orientation.signs 5 0xa940a07375a1a471a341)) = box27686_17_gram427_run0 := by decide +kernel

private theorem box27686_17_gram427_run : box27686_17_gram426_left.bind (run row27686Orientation.signs 5 0xa940a07375a1a471a341) = box27686_17_gram427_run0 :=
  box27686_17_gram427_run0_eq

private def box27686_17_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram427_run0 0 0 3 7 (10380100464078) false).map Grid.toRows)
private def box27686_17_gram427_left : Option (Grid 12) := box27686_17_gram427_leftRows.map Grid.ofRows
private theorem box27686_17_gram427_left_eq : splitChild? row27686Orientation.signs box27686_17_gram427_run0 0 0 3 7 (10380100464078) false = box27686_17_gram427_left := by decide +kernel

private def box27686_17_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram427_run0 0 0 3 7 (10380100464078) true).map Grid.toRows)
private def box27686_17_gram427_right : Option (Grid 12) := box27686_17_gram427_rightRows.map Grid.ofRows
private theorem box27686_17_gram427_right_eq : splitChild? row27686Orientation.signs box27686_17_gram427_run0 0 0 3 7 (10380100464078) true = box27686_17_gram427_right := by decide +kernel

private def box27686_17_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram427_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b3a9b398b2659873b57392a0a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34197a387a38793a983a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram428_run0 : Option (Grid 12) := box27686_17_gram428_run0Rows.map Grid.ofRows
private theorem box27686_17_gram428_run0_eq : (box27686_17_gram427_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b3a9b398b2659873b57392a0a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34197a387a38793a983a3715371437170313270)) = box27686_17_gram428_run0 := by decide +kernel

private def box27686_17_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram428_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3))).map Grid.toRows)
private def box27686_17_gram428_run32 : Option (Grid 12) := box27686_17_gram428_run32Rows.map Grid.ofRows
private theorem box27686_17_gram428_run32_eq : (box27686_17_gram428_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3)) = box27686_17_gram428_run32 := by decide +kernel

private theorem box27686_17_gram428_run : box27686_17_gram427_left.bind (run row27686Orientation.signs 34 0x52b6b2a3b573b792b3a9b398b2659873b57392a0a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34197a387a38793a983a3715371437170313270) = box27686_17_gram428_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b2a3b573b792b3a9b398b2659873b57392a0a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34197a387a38793a983a3715371437170313270 box27686_17_gram428_run0_eq (box27686_17_gram428_run32_eq)

def box27686_17_gram428 : Tree 12 := .close 34 0x52b6b2a3b573b792b3a9b398b2659873b57392a0a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34197a387a38793a983a3715371437170313270
private theorem box27686_17_gram428_checked : box27686_17_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram428_run (by decide +kernel)

private def box27686_17_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram427_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b79292a0b3a9b398b79497a392a3a9839873a2735273a3413270a940974087a390a3a983a073a37153717031))).map Grid.toRows)
private def box27686_17_gram429_run0 : Option (Grid 12) := box27686_17_gram429_run0Rows.map Grid.ofRows
private theorem box27686_17_gram429_run0_eq : (box27686_17_gram427_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b79292a0b3a9b398b79497a392a3a9839873a2735273a3413270a940974087a390a3a983a073a37153717031)) = box27686_17_gram429_run0 := by decide +kernel

private theorem box27686_17_gram429_run : box27686_17_gram427_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b79292a0b3a9b398b79497a392a3a9839873a2735273a3413270a940974087a390a3a983a073a37153717031) = box27686_17_gram429_run0 :=
  box27686_17_gram429_run0_eq

def box27686_17_gram429 : Tree 12 := .close 26 0x52b6b2a3ba83b573b79292a0b3a9b398b79497a392a3a9839873a2735273a3413270a940974087a390a3a983a073a37153717031
private theorem box27686_17_gram429_checked : box27686_17_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram427_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram429_run (by decide +kernel)

def box27686_17_gram427 : Tree 12 := .split 5 0xa940a07375a1a471a341 3 7 (10380100464078) box27686_17_gram428 box27686_17_gram429
private theorem box27686_17_gram427_checked : box27686_17_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram426_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram427_run box27686_17_gram427_left_eq box27686_17_gram427_right_eq box27686_17_gram428_checked box27686_17_gram429_checked

private def box27686_17_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram426_right.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_17_gram430_run0 : Option (Grid 12) := box27686_17_gram430_run0Rows.map Grid.ofRows
private theorem box27686_17_gram430_run0_eq : (box27686_17_gram426_right.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_17_gram430_run0 := by decide +kernel

private theorem box27686_17_gram430_run : box27686_17_gram426_right.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_17_gram430_run0 :=
  box27686_17_gram430_run0_eq

private def box27686_17_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram430_run0 0 0 3 7 (10380100464078) false).map Grid.toRows)
private def box27686_17_gram430_left : Option (Grid 12) := box27686_17_gram430_leftRows.map Grid.ofRows
private theorem box27686_17_gram430_left_eq : splitChild? row27686Orientation.signs box27686_17_gram430_run0 0 0 3 7 (10380100464078) false = box27686_17_gram430_left := by decide +kernel

private def box27686_17_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram430_run0 0 0 3 7 (10380100464078) true).map Grid.toRows)
private def box27686_17_gram430_right : Option (Grid 12) := box27686_17_gram430_rightRows.map Grid.ofRows
private theorem box27686_17_gram430_right_eq : splitChild? row27686Orientation.signs box27686_17_gram430_run0 0 0 3 7 (10380100464078) true = box27686_17_gram430_right := by decide +kernel

private def box27686_17_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram430_left.bind (run row27686Orientation.signs 32 0x976276919671976176219140961096b861a592a39873917376a260525031a621862192a0974061a5a67582738173a653635287a390a38793a273527321735371a34140313270a940974075a3a07363725371437170313270))).map Grid.toRows)
private def box27686_17_gram431_run0 : Option (Grid 12) := box27686_17_gram431_run0Rows.map Grid.ofRows
private theorem box27686_17_gram431_run0_eq : (box27686_17_gram430_left.bind (run row27686Orientation.signs 32 0x976276919671976176219140961096b861a592a39873917376a260525031a621862192a0974061a5a67582738173a653635287a390a38793a273527321735371a34140313270a940974075a3a07363725371437170313270)) = box27686_17_gram431_run0 := by decide +kernel

private def box27686_17_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram431_run0.bind (run row27686Orientation.signs 12 0x976276919671976176219140961096b861a592a398739173))).map Grid.toRows)
private def box27686_17_gram431_run32 : Option (Grid 12) := box27686_17_gram431_run32Rows.map Grid.ofRows
private theorem box27686_17_gram431_run32_eq : (box27686_17_gram431_run0.bind (run row27686Orientation.signs 12 0x976276919671976176219140961096b861a592a398739173)) = box27686_17_gram431_run32 := by decide +kernel

private theorem box27686_17_gram431_run : box27686_17_gram430_left.bind (run row27686Orientation.signs 44 0x976276919671976176219140961096b861a592a39873917376a260525031a621862192a0974061a5a67582738173a653635287a390a38793a273527321735371a34140313270a940974075a3a07363725371437170313270) = box27686_17_gram431_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x976276919671976176219140961096b861a592a39873917376a260525031a621862192a0974061a5a67582738173a653635287a390a38793a273527321735371a34140313270a940974075a3a07363725371437170313270 box27686_17_gram431_run0_eq (box27686_17_gram431_run32_eq)

def box27686_17_gram431 : Tree 12 := .close 44 0x976276919671976176219140961096b861a592a39873917376a260525031a621862192a0974061a5a67582738173a653635287a390a38793a273527321735371a34140313270a940974075a3a07363725371437170313270
private theorem box27686_17_gram431_checked : box27686_17_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram431_run (by decide +kernel)

private def box27686_17_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram430_right.bind (run row27686Orientation.signs 32 0x86919671976186217621914086b996b861a598739671a6218621974061a582739173907376a2a621974061a587a38793a27321734031a6213270974061a5a675a2732173437170313270))).map Grid.toRows)
private def box27686_17_gram432_run0 : Option (Grid 12) := box27686_17_gram432_run0Rows.map Grid.ofRows
private theorem box27686_17_gram432_run0_eq : (box27686_17_gram430_right.bind (run row27686Orientation.signs 32 0x86919671976186217621914086b996b861a598739671a6218621974061a582739173907376a2a621974061a587a38793a27321734031a6213270974061a5a675a2732173437170313270)) = box27686_17_gram432_run0 := by decide +kernel

private def box27686_17_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram432_run0.bind (run row27686Orientation.signs 5 0x86919671976186217621))).map Grid.toRows)
private def box27686_17_gram432_run32 : Option (Grid 12) := box27686_17_gram432_run32Rows.map Grid.ofRows
private theorem box27686_17_gram432_run32_eq : (box27686_17_gram432_run0.bind (run row27686Orientation.signs 5 0x86919671976186217621)) = box27686_17_gram432_run32 := by decide +kernel

private theorem box27686_17_gram432_run : box27686_17_gram430_right.bind (run row27686Orientation.signs 37 0x86919671976186217621914086b996b861a598739671a6218621974061a582739173907376a2a621974061a587a38793a27321734031a6213270974061a5a675a2732173437170313270) = box27686_17_gram432_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86919671976186217621914086b996b861a598739671a6218621974061a582739173907376a2a621974061a587a38793a27321734031a6213270974061a5a675a2732173437170313270 box27686_17_gram432_run0_eq (box27686_17_gram432_run32_eq)

def box27686_17_gram432 : Tree 12 := .close 37 0x86919671976186217621914086b996b861a598739671a6218621974061a582739173907376a2a621974061a587a38793a27321734031a6213270974061a5a675a2732173437170313270
private theorem box27686_17_gram432_checked : box27686_17_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram430_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram432_run (by decide +kernel)

def box27686_17_gram430 : Tree 12 := .split 3 0xa34175a1a471 3 7 (10380100464078) box27686_17_gram431 box27686_17_gram432
private theorem box27686_17_gram430_checked : box27686_17_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram426_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram430_run box27686_17_gram430_left_eq box27686_17_gram430_right_eq box27686_17_gram431_checked box27686_17_gram432_checked

def box27686_17_gram426 : Tree 12 := .split 16 0x984084a787938493807380919871974087a3973140319143a471a37143717031 1 10 (149506922515527) box27686_17_gram427 box27686_17_gram430
private theorem box27686_17_gram426_checked : box27686_17_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram426_run box27686_17_gram426_left_eq box27686_17_gram426_right_eq box27686_17_gram427_checked box27686_17_gram430_checked

def box27686_17_gram420 : Tree 12 := .split 0 0x0 1 7 (-103422215487223) box27686_17_gram421 box27686_17_gram426
private theorem box27686_17_gram420_checked : box27686_17_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram404_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram420_run box27686_17_gram420_left_eq box27686_17_gram420_right_eq box27686_17_gram421_checked box27686_17_gram426_checked

def box27686_17_gram404 : Tree 12 := .split 1 0xa471 3 7 (4418503317507) box27686_17_gram405 box27686_17_gram420
theorem box27686_17_gram404_checked : box27686_17_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram390_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram404_run box27686_17_gram404_left_eq box27686_17_gram404_right_eq box27686_17_gram405_checked box27686_17_gram420_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
