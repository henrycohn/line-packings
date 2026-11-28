module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram540_run : box27686_1_gram539_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram539_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram539_left

private def box27686_1_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram539_left 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram540_left : Option (Grid 12) := box27686_1_gram540_leftRows.map Grid.ofRows
private theorem box27686_1_gram540_left_eq : splitChild? row27686Orientation.signs box27686_1_gram539_left 0 0 1 7 (-85399659460456) false = box27686_1_gram540_left := by decide +kernel

private def box27686_1_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram539_left 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram540_right : Option (Grid 12) := box27686_1_gram540_rightRows.map Grid.ofRows
private theorem box27686_1_gram540_right_eq : splitChild? row27686Orientation.signs box27686_1_gram539_left 0 0 1 7 (-85399659460456) true = box27686_1_gram540_right := by decide +kernel

private def box27686_1_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram540_left.bind (run row27686Orientation.signs 9 0x9230a9313270957450739143547143717031))).map Grid.toRows)
private def box27686_1_gram541_run0 : Option (Grid 12) := box27686_1_gram541_run0Rows.map Grid.ofRows
private theorem box27686_1_gram541_run0_eq : (box27686_1_gram540_left.bind (run row27686Orientation.signs 9 0x9230a9313270957450739143547143717031)) = box27686_1_gram541_run0 := by decide +kernel

private theorem box27686_1_gram541_run : box27686_1_gram540_left.bind (run row27686Orientation.signs 9 0x9230a9313270957450739143547143717031) = box27686_1_gram541_run0 :=
  box27686_1_gram541_run0_eq

private def box27686_1_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram541_run0 0 0 1 10 (180405787128448) false).map Grid.toRows)
private def box27686_1_gram541_left : Option (Grid 12) := box27686_1_gram541_leftRows.map Grid.ofRows
private theorem box27686_1_gram541_left_eq : splitChild? row27686Orientation.signs box27686_1_gram541_run0 0 0 1 10 (180405787128448) false = box27686_1_gram541_left := by decide +kernel

private def box27686_1_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram541_run0 0 0 1 10 (180405787128448) true).map Grid.toRows)
private def box27686_1_gram541_right : Option (Grid 12) := box27686_1_gram541_rightRows.map Grid.ofRows
private theorem box27686_1_gram541_right_eq : splitChild? row27686Orientation.signs box27686_1_gram541_run0 0 0 1 10 (180405787128448) true = box27686_1_gram541_right := by decide +kernel

private def box27686_1_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram541_left.bind (run row27686Orientation.signs 2 0x87a1a471))).map Grid.toRows)
private def box27686_1_gram542_run0 : Option (Grid 12) := box27686_1_gram542_run0Rows.map Grid.ofRows
private theorem box27686_1_gram542_run0_eq : (box27686_1_gram541_left.bind (run row27686Orientation.signs 2 0x87a1a471)) = box27686_1_gram542_run0 := by decide +kernel

private theorem box27686_1_gram542_run : box27686_1_gram541_left.bind (run row27686Orientation.signs 2 0x87a1a471) = box27686_1_gram542_run0 :=
  box27686_1_gram542_run0_eq

private def box27686_1_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram542_run0 0 0 3 7 (22004502664668) false).map Grid.toRows)
private def box27686_1_gram542_left : Option (Grid 12) := box27686_1_gram542_leftRows.map Grid.ofRows
private theorem box27686_1_gram542_left_eq : splitChild? row27686Orientation.signs box27686_1_gram542_run0 0 0 3 7 (22004502664668) false = box27686_1_gram542_left := by decide +kernel

private def box27686_1_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram542_run0 0 0 3 7 (22004502664668) true).map Grid.toRows)
private def box27686_1_gram542_right : Option (Grid 12) := box27686_1_gram542_rightRows.map Grid.ofRows
private theorem box27686_1_gram542_right_eq : splitChild? row27686Orientation.signs box27686_1_gram542_run0 0 0 3 7 (22004502664668) true = box27686_1_gram542_right := by decide +kernel

private def box27686_1_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram542_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371))).map Grid.toRows)
private def box27686_1_gram543_run0 : Option (Grid 12) := box27686_1_gram543_run0Rows.map Grid.ofRows
private theorem box27686_1_gram543_run0_eq : (box27686_1_gram542_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371)) = box27686_1_gram543_run0 := by decide +kernel

private theorem box27686_1_gram543_run : box27686_1_gram542_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371) = box27686_1_gram543_run0 :=
  box27686_1_gram543_run0_eq

private def box27686_1_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram543_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram543_left : Option (Grid 12) := box27686_1_gram543_leftRows.map Grid.ofRows
private theorem box27686_1_gram543_left_eq : splitChild? row27686Orientation.signs box27686_1_gram543_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram543_left := by decide +kernel

private def box27686_1_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram543_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram543_right : Option (Grid 12) := box27686_1_gram543_rightRows.map Grid.ofRows
private theorem box27686_1_gram543_right_eq : splitChild? row27686Orientation.signs box27686_1_gram543_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram543_right := by decide +kernel

private def box27686_1_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram543_left.bind (run row27686Orientation.signs 31 0xa15252b6b2a3b5735273b398b79475a3b78397839873974087a387939783a27321739073a341403132709740981087a380739143a471a371437197417031))).map Grid.toRows)
private def box27686_1_gram544_run0 : Option (Grid 12) := box27686_1_gram544_run0Rows.map Grid.ofRows
private theorem box27686_1_gram544_run0_eq : (box27686_1_gram543_left.bind (run row27686Orientation.signs 31 0xa15252b6b2a3b5735273b398b79475a3b78397839873974087a387939783a27321739073a341403132709740981087a380739143a471a371437197417031)) = box27686_1_gram544_run0 := by decide +kernel

private theorem box27686_1_gram544_run : box27686_1_gram543_left.bind (run row27686Orientation.signs 31 0xa15252b6b2a3b5735273b398b79475a3b78397839873974087a387939783a27321739073a341403132709740981087a380739143a471a371437197417031) = box27686_1_gram544_run0 :=
  box27686_1_gram544_run0_eq

def box27686_1_gram544 : Tree 12 := .close 31 0xa15252b6b2a3b5735273b398b79475a3b78397839873974087a387939783a27321739073a341403132709740981087a380739143a471a371437197417031
private theorem box27686_1_gram544_checked : box27686_1_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram543_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram544_run (by decide +kernel)

private def box27686_1_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram543_right.bind (run row27686Orientation.signs 32 0x6493967376926472637297627691968142a086b996b861a59671a651a621862192a061a5827376a2a0515031a62161a5a67575a3879397839873a653635298409740914087a392a38493a983a273527321738073637284715371a341973140313270a94084a787a375a3a0739143a471a371637143717031))).map Grid.toRows)
private def box27686_1_gram545_run0 : Option (Grid 12) := box27686_1_gram545_run0Rows.map Grid.ofRows
private theorem box27686_1_gram545_run0_eq : (box27686_1_gram543_right.bind (run row27686Orientation.signs 32 0x6493967376926472637297627691968142a086b996b861a59671a651a621862192a061a5827376a2a0515031a62161a5a67575a3879397839873a653635298409740914087a392a38493a983a273527321738073637284715371a341973140313270a94084a787a375a3a0739143a471a371637143717031)) = box27686_1_gram545_run0 := by decide +kernel

private def box27686_1_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram545_run0.bind (run row27686Orientation.signs 28 0x6493967376926472637297627691968142a086b996b861a59671a651a621862192a061a5827376a2a0515031a62161a5a67575a387939783))).map Grid.toRows)
private def box27686_1_gram545_run32 : Option (Grid 12) := box27686_1_gram545_run32Rows.map Grid.ofRows
private theorem box27686_1_gram545_run32_eq : (box27686_1_gram545_run0.bind (run row27686Orientation.signs 28 0x6493967376926472637297627691968142a086b996b861a59671a651a621862192a061a5827376a2a0515031a62161a5a67575a387939783)) = box27686_1_gram545_run32 := by decide +kernel

private theorem box27686_1_gram545_run : box27686_1_gram543_right.bind (run row27686Orientation.signs 60 0x6493967376926472637297627691968142a086b996b861a59671a651a621862192a061a5827376a2a0515031a62161a5a67575a3879397839873a653635298409740914087a392a38493a983a273527321738073637284715371a341973140313270a94084a787a375a3a0739143a471a371637143717031) = box27686_1_gram545_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x6493967376926472637297627691968142a086b996b861a59671a651a621862192a061a5827376a2a0515031a62161a5a67575a3879397839873a653635298409740914087a392a38493a983a273527321738073637284715371a341973140313270a94084a787a375a3a0739143a471a371637143717031 box27686_1_gram545_run0_eq (box27686_1_gram545_run32_eq)

def box27686_1_gram545 : Tree 12 := .close 60 0x6493967376926472637297627691968142a086b996b861a59671a651a621862192a061a5827376a2a0515031a62161a5a67575a3879397839873a653635298409740914087a392a38493a983a273527321738073637284715371a341973140313270a94084a787a375a3a0739143a471a371637143717031
private theorem box27686_1_gram545_checked : box27686_1_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram543_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram545_run (by decide +kernel)

def box27686_1_gram543 : Tree 12 := .split 4 0x87a3a34140314371 1 7 (-97275425418955) box27686_1_gram544 box27686_1_gram545
private theorem box27686_1_gram543_checked : box27686_1_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram542_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram543_run box27686_1_gram543_left_eq box27686_1_gram543_right_eq box27686_1_gram544_checked box27686_1_gram545_checked

private def box27686_1_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram542_right.bind (run row27686Orientation.signs 7 0x97a387a3a3414031a940a0734371))).map Grid.toRows)
private def box27686_1_gram546_run0 : Option (Grid 12) := box27686_1_gram546_run0Rows.map Grid.ofRows
private theorem box27686_1_gram546_run0_eq : (box27686_1_gram542_right.bind (run row27686Orientation.signs 7 0x97a387a3a3414031a940a0734371)) = box27686_1_gram546_run0 := by decide +kernel

private theorem box27686_1_gram546_run : box27686_1_gram542_right.bind (run row27686Orientation.signs 7 0x97a387a3a3414031a940a0734371) = box27686_1_gram546_run0 :=
  box27686_1_gram546_run0_eq

private def box27686_1_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram546_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram546_left : Option (Grid 12) := box27686_1_gram546_leftRows.map Grid.ofRows
private theorem box27686_1_gram546_left_eq : splitChild? row27686Orientation.signs box27686_1_gram546_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram546_left := by decide +kernel

private def box27686_1_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram546_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram546_right : Option (Grid 12) := box27686_1_gram546_rightRows.map Grid.ofRows
private theorem box27686_1_gram546_right_eq : splitChild? row27686Orientation.signs box27686_1_gram546_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram546_right := by decide +kernel

private def box27686_1_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram546_left.bind (run row27686Orientation.signs 31 0x705252b6b2a3b5735273b7815031b7a8b39875a38793b1938193987353719740914087a375a3a2739073a341403132709740981080739143a47143717031))).map Grid.toRows)
private def box27686_1_gram547_run0 : Option (Grid 12) := box27686_1_gram547_run0Rows.map Grid.ofRows
private theorem box27686_1_gram547_run0_eq : (box27686_1_gram546_left.bind (run row27686Orientation.signs 31 0x705252b6b2a3b5735273b7815031b7a8b39875a38793b1938193987353719740914087a375a3a2739073a341403132709740981080739143a47143717031)) = box27686_1_gram547_run0 := by decide +kernel

private theorem box27686_1_gram547_run : box27686_1_gram546_left.bind (run row27686Orientation.signs 31 0x705252b6b2a3b5735273b7815031b7a8b39875a38793b1938193987353719740914087a375a3a2739073a341403132709740981080739143a47143717031) = box27686_1_gram547_run0 :=
  box27686_1_gram547_run0_eq

def box27686_1_gram547 : Tree 12 := .close 31 0x705252b6b2a3b5735273b7815031b7a8b39875a38793b1938193987353719740914087a375a3a2739073a341403132709740981080739143a47143717031
private theorem box27686_1_gram547_checked : box27686_1_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram546_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram547_run (by decide +kernel)

private def box27686_1_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram546_right.bind (run row27686Orientation.signs 32 0x9762769196719761762192a0914096b861a592a3987376a2a651a0515031a6218621974061a58273a62161a5a67575a3a653635253718741a940984087a375a38493a27352732173637284715371a34140313270981084a775a380739143a471a37143717031))).map Grid.toRows)
private def box27686_1_gram548_run0 : Option (Grid 12) := box27686_1_gram548_run0Rows.map Grid.ofRows
private theorem box27686_1_gram548_run0_eq : (box27686_1_gram546_right.bind (run row27686Orientation.signs 32 0x9762769196719761762192a0914096b861a592a3987376a2a651a0515031a6218621974061a58273a62161a5a67575a3a653635253718741a940984087a375a38493a27352732173637284715371a34140313270981084a775a380739143a471a37143717031)) = box27686_1_gram548_run0 := by decide +kernel

private def box27686_1_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram548_run0.bind (run row27686Orientation.signs 19 0x9762769196719761762192a0914096b861a592a3987376a2a651a0515031a6218621974061a5))).map Grid.toRows)
private def box27686_1_gram548_run32 : Option (Grid 12) := box27686_1_gram548_run32Rows.map Grid.ofRows
private theorem box27686_1_gram548_run32_eq : (box27686_1_gram548_run0.bind (run row27686Orientation.signs 19 0x9762769196719761762192a0914096b861a592a3987376a2a651a0515031a6218621974061a5)) = box27686_1_gram548_run32 := by decide +kernel

private theorem box27686_1_gram548_run : box27686_1_gram546_right.bind (run row27686Orientation.signs 51 0x9762769196719761762192a0914096b861a592a3987376a2a651a0515031a6218621974061a58273a62161a5a67575a3a653635253718741a940984087a375a38493a27352732173637284715371a34140313270981084a775a380739143a471a37143717031) = box27686_1_gram548_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x9762769196719761762192a0914096b861a592a3987376a2a651a0515031a6218621974061a58273a62161a5a67575a3a653635253718741a940984087a375a38493a27352732173637284715371a34140313270981084a775a380739143a471a37143717031 box27686_1_gram548_run0_eq (box27686_1_gram548_run32_eq)

def box27686_1_gram548 : Tree 12 := .close 51 0x9762769196719761762192a0914096b861a592a3987376a2a651a0515031a6218621974061a58273a62161a5a67575a3a653635253718741a940984087a375a38493a27352732173637284715371a34140313270981084a775a380739143a471a37143717031
private theorem box27686_1_gram548_checked : box27686_1_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram546_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram548_run (by decide +kernel)

def box27686_1_gram546 : Tree 12 := .split 7 0x97a387a3a3414031a940a0734371 1 7 (-97275425418955) box27686_1_gram547 box27686_1_gram548
private theorem box27686_1_gram546_checked : box27686_1_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram546_run box27686_1_gram546_left_eq box27686_1_gram546_right_eq box27686_1_gram547_checked box27686_1_gram548_checked

def box27686_1_gram542 : Tree 12 := .split 2 0x87a1a471 3 7 (22004502664668) box27686_1_gram543 box27686_1_gram546
private theorem box27686_1_gram542_checked : box27686_1_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram542_run box27686_1_gram542_left_eq box27686_1_gram542_right_eq box27686_1_gram543_checked box27686_1_gram546_checked

private def box27686_1_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram541_right.bind (run row27686Orientation.signs 32 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1ba81a4718471a341a431a0317031403132a0984097409140b3a843a781a371a321a390a380a38493b193a983a973a2735273914376a270a2a47184715371a341a431a031403132a098409740b3a843a797a387a375a381a371a380a3a27370a2a341a431a031403132a0a94084a743a787a3a27387a180a1a471a351a051a031))).map Grid.toRows)
private def box27686_1_gram549_run0 : Option (Grid 12) := box27686_1_gram549_run0Rows.map Grid.ofRows
private theorem box27686_1_gram549_run0_eq : (box27686_1_gram541_right.bind (run row27686Orientation.signs 32 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1ba81a4718471a341a431a0317031403132a0984097409140b3a843a781a371a321a390a380a38493b193a983a973a2735273914376a270a2a47184715371a341a431a031403132a098409740b3a843a797a387a375a381a371a380a3a27370a2a341a431a031403132a0a94084a743a787a3a27387a180a1a471a351a051a031)) = box27686_1_gram549_run0 := by decide +kernel

private def box27686_1_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram549_run0.bind (run row27686Orientation.signs 32 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1ba81a4718471a341a431a0317031403132a0984097409140b3a843a781a371a321a390a380a38493b193a983a973a2735273914376a270a2a47184715371a341))).map Grid.toRows)
private def box27686_1_gram549_run32 : Option (Grid 12) := box27686_1_gram549_run32Rows.map Grid.ofRows
private theorem box27686_1_gram549_run32_eq : (box27686_1_gram549_run0.bind (run row27686Orientation.signs 32 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1ba81a4718471a341a431a0317031403132a0984097409140b3a843a781a371a321a390a380a38493b193a983a973a2735273914376a270a2a47184715371a341)) = box27686_1_gram549_run32 := by decide +kernel

private def box27686_1_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram549_run32.bind (run row27686Orientation.signs 32 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1))).map Grid.toRows)
private def box27686_1_gram549_run64 : Option (Grid 12) := box27686_1_gram549_run64Rows.map Grid.ofRows
private theorem box27686_1_gram549_run64_eq : (box27686_1_gram549_run32.bind (run row27686Orientation.signs 32 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1)) = box27686_1_gram549_run64 := by decide +kernel

private def box27686_1_gram549_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram549_run64.bind (run row27686Orientation.signs 29 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573))).map Grid.toRows)
private def box27686_1_gram549_run96 : Option (Grid 12) := box27686_1_gram549_run96Rows.map Grid.ofRows
private theorem box27686_1_gram549_run96_eq : (box27686_1_gram549_run64.bind (run row27686Orientation.signs 29 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573)) = box27686_1_gram549_run96 := by decide +kernel

private theorem box27686_1_gram549_run : box27686_1_gram541_right.bind (run row27686Orientation.signs 125 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1ba81a4718471a341a431a0317031403132a0984097409140b3a843a781a371a321a390a380a38493b193a983a973a2735273914376a270a2a47184715371a341a431a031403132a098409740b3a843a797a387a375a381a371a380a3a27370a2a341a431a031403132a0a94084a743a787a3a27387a180a1a471a351a051a031) = box27686_1_gram549_run96 :=
  run_from_eq row27686Orientation.signs 32 93 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1ba81a4718471a341a431a0317031403132a0984097409140b3a843a781a371a321a390a380a38493b193a983a973a2735273914376a270a2a47184715371a341a431a031403132a098409740b3a843a797a387a375a381a371a380a3a27370a2a341a431a031403132a0a94084a743a787a3a27387a180a1a471a351a051a031 box27686_1_gram549_run0_eq (run_from_eq row27686Orientation.signs 32 61 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1ba81a4718471a341a431a0317031403132a0984097409140b3a843a781a371a321a390a380a38493b193a983a973a2735273914376a270a2a47184715371a341 box27686_1_gram549_run32_eq (run_from_eq row27686Orientation.signs 32 29 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1 box27686_1_gram549_run64_eq (box27686_1_gram549_run96_eq)))

def box27686_1_gram549 : Tree 12 := .close 125 0x52969675976575a392a3a97396739573a273527397537653635276325371a34132a0974063b9b39843a795b6b37575a390a3a983b783a973b573a27370a2a13287a1b781a471a051a341a431a031403196a032a0984097406320b7a8b39843a7a67575a390a380a38493b193a983a973a27391436052a13287a1ba81a4718471a341a431a0317031403132a0984097409140b3a843a781a371a321a390a380a38493b193a983a973a2735273914376a270a2a47184715371a341a431a031403132a098409740b3a843a797a387a375a381a371a380a3a27370a2a341a431a031403132a0a94084a743a787a3a27387a180a1a471a351a051a031
private theorem box27686_1_gram549_checked : box27686_1_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram541_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram549_run (by decide +kernel)

def box27686_1_gram541 : Tree 12 := .split 9 0x9230a9313270957450739143547143717031 1 10 (180405787128448) box27686_1_gram542 box27686_1_gram549
private theorem box27686_1_gram541_checked : box27686_1_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram541_run box27686_1_gram541_left_eq box27686_1_gram541_right_eq box27686_1_gram542_checked box27686_1_gram549_checked

private def box27686_1_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram540_right.bind (run row27686Orientation.signs 29 0x21732130321021732130321050414031213032a0923043a7a2732173a4715471a341a0315031327043a775a3a173a072a471a371537143717031))).map Grid.toRows)
private def box27686_1_gram550_run0 : Option (Grid 12) := box27686_1_gram550_run0Rows.map Grid.ofRows
private theorem box27686_1_gram550_run0_eq : (box27686_1_gram540_right.bind (run row27686Orientation.signs 29 0x21732130321021732130321050414031213032a0923043a7a2732173a4715471a341a0315031327043a775a3a173a072a471a371537143717031)) = box27686_1_gram550_run0 := by decide +kernel

private theorem box27686_1_gram550_run : box27686_1_gram540_right.bind (run row27686Orientation.signs 29 0x21732130321021732130321050414031213032a0923043a7a2732173a4715471a341a0315031327043a775a3a173a072a471a371537143717031) = box27686_1_gram550_run0 :=
  box27686_1_gram550_run0_eq

private def box27686_1_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram550_run0 0 0 1 10 (176991212816055) false).map Grid.toRows)
private def box27686_1_gram550_left : Option (Grid 12) := box27686_1_gram550_leftRows.map Grid.ofRows
private theorem box27686_1_gram550_left_eq : splitChild? row27686Orientation.signs box27686_1_gram550_run0 0 0 1 10 (176991212816055) false = box27686_1_gram550_left := by decide +kernel

private def box27686_1_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram550_run0 0 0 1 10 (176991212816055) true).map Grid.toRows)
private def box27686_1_gram550_right : Option (Grid 12) := box27686_1_gram550_rightRows.map Grid.ofRows
private theorem box27686_1_gram550_right_eq : splitChild? row27686Orientation.signs box27686_1_gram550_run0 0 0 1 10 (176991212816055) true = box27686_1_gram550_right := by decide +kernel

private def box27686_1_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram550_left.bind (run row27686Orientation.signs 14 0x32a075a3a273a03132a0a273a341a03132a043a787a1a471a051a341))).map Grid.toRows)
private def box27686_1_gram551_run0 : Option (Grid 12) := box27686_1_gram551_run0Rows.map Grid.ofRows
private theorem box27686_1_gram551_run0_eq : (box27686_1_gram550_left.bind (run row27686Orientation.signs 14 0x32a075a3a273a03132a0a273a341a03132a043a787a1a471a051a341)) = box27686_1_gram551_run0 := by decide +kernel

private theorem box27686_1_gram551_run : box27686_1_gram550_left.bind (run row27686Orientation.signs 14 0x32a075a3a273a03132a0a273a341a03132a043a787a1a471a051a341) = box27686_1_gram551_run0 :=
  box27686_1_gram551_run0_eq

private def box27686_1_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram551_run0 0 0 3 7 (22004502664668) false).map Grid.toRows)
private def box27686_1_gram551_left : Option (Grid 12) := box27686_1_gram551_leftRows.map Grid.ofRows
private theorem box27686_1_gram551_left_eq : splitChild? row27686Orientation.signs box27686_1_gram551_run0 0 0 3 7 (22004502664668) false = box27686_1_gram551_left := by decide +kernel

private def box27686_1_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram551_run0 0 0 3 7 (22004502664668) true).map Grid.toRows)
private def box27686_1_gram551_right : Option (Grid 12) := box27686_1_gram551_rightRows.map Grid.ofRows
private theorem box27686_1_gram551_right_eq : splitChild? row27686Orientation.signs box27686_1_gram551_run0 0 0 3 7 (22004502664668) true = box27686_1_gram551_right := by decide +kernel

private def box27686_1_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram551_left.bind (run row27686Orientation.signs 32 0x61a5a273217376a2a651a6212130321061a5a2732173a6212130321061a5a2732173a621213032102173984091402130321061a580a38493a051a3414031a62198402130321084a743a7a67587a375a380a3a273217350736152a34121306320321075a35273217380735371437170312130))).map Grid.toRows)
private def box27686_1_gram552_run0 : Option (Grid 12) := box27686_1_gram552_run0Rows.map Grid.ofRows
private theorem box27686_1_gram552_run0_eq : (box27686_1_gram551_left.bind (run row27686Orientation.signs 32 0x61a5a273217376a2a651a6212130321061a5a2732173a6212130321061a5a2732173a621213032102173984091402130321061a580a38493a051a3414031a62198402130321084a743a7a67587a375a380a3a273217350736152a34121306320321075a35273217380735371437170312130)) = box27686_1_gram552_run0 := by decide +kernel

private def box27686_1_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram552_run0.bind (run row27686Orientation.signs 25 0x61a5a273217376a2a651a6212130321061a5a2732173a6212130321061a5a2732173a6212130321021739840914021303210))).map Grid.toRows)
private def box27686_1_gram552_run32 : Option (Grid 12) := box27686_1_gram552_run32Rows.map Grid.ofRows
private theorem box27686_1_gram552_run32_eq : (box27686_1_gram552_run0.bind (run row27686Orientation.signs 25 0x61a5a273217376a2a651a6212130321061a5a2732173a6212130321061a5a2732173a6212130321021739840914021303210)) = box27686_1_gram552_run32 := by decide +kernel

private theorem box27686_1_gram552_run : box27686_1_gram551_left.bind (run row27686Orientation.signs 57 0x61a5a273217376a2a651a6212130321061a5a2732173a6212130321061a5a2732173a621213032102173984091402130321061a580a38493a051a3414031a62198402130321084a743a7a67587a375a380a3a273217350736152a34121306320321075a35273217380735371437170312130) = box27686_1_gram552_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x61a5a273217376a2a651a6212130321061a5a2732173a6212130321061a5a2732173a621213032102173984091402130321061a580a38493a051a3414031a62198402130321084a743a7a67587a375a380a3a273217350736152a34121306320321075a35273217380735371437170312130 box27686_1_gram552_run0_eq (box27686_1_gram552_run32_eq)

private def box27686_1_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram552_run32 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram552_left : Option (Grid 12) := box27686_1_gram552_leftRows.map Grid.ofRows
private theorem box27686_1_gram552_left_eq : splitChild? row27686Orientation.signs box27686_1_gram552_run32 0 0 1 7 (-73523893501957) false = box27686_1_gram552_left := by decide +kernel

private def box27686_1_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram552_run32 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram552_right : Option (Grid 12) := box27686_1_gram552_rightRows.map Grid.ofRows
private theorem box27686_1_gram552_right_eq : splitChild? row27686Orientation.signs box27686_1_gram552_run32 0 0 1 7 (-73523893501957) true = box27686_1_gram552_right := by decide +kernel

private def box27686_1_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram552_left.bind (run row27686Orientation.signs 32 0x9761765176216190974060a996b898b661a590a32173914360529671a651a0519741a34150314031a6218621762132a0a940984043a761a58493a273827352732173a0738073914382a1a4718471a37153714371a6517031a62121303210))).map Grid.toRows)
private def box27686_1_gram553_run0 : Option (Grid 12) := box27686_1_gram553_run0Rows.map Grid.ofRows
private theorem box27686_1_gram553_run0_eq : (box27686_1_gram552_left.bind (run row27686Orientation.signs 32 0x9761765176216190974060a996b898b661a590a32173914360529671a651a0519741a34150314031a6218621762132a0a940984043a761a58493a273827352732173a0738073914382a1a4718471a37153714371a6517031a62121303210)) = box27686_1_gram553_run0 := by decide +kernel

private def box27686_1_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram553_run0.bind (run row27686Orientation.signs 15 0x9761765176216190974060a996b898b661a590a32173914360529671a651))).map Grid.toRows)
private def box27686_1_gram553_run32 : Option (Grid 12) := box27686_1_gram553_run32Rows.map Grid.ofRows
private theorem box27686_1_gram553_run32_eq : (box27686_1_gram553_run0.bind (run row27686Orientation.signs 15 0x9761765176216190974060a996b898b661a590a32173914360529671a651)) = box27686_1_gram553_run32 := by decide +kernel

private theorem box27686_1_gram553_run : box27686_1_gram552_left.bind (run row27686Orientation.signs 47 0x9761765176216190974060a996b898b661a590a32173914360529671a651a0519741a34150314031a6218621762132a0a940984043a761a58493a273827352732173a0738073914382a1a4718471a37153714371a6517031a62121303210) = box27686_1_gram553_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x9761765176216190974060a996b898b661a590a32173914360529671a651a0519741a34150314031a6218621762132a0a940984043a761a58493a273827352732173a0738073914382a1a4718471a37153714371a6517031a62121303210 box27686_1_gram553_run0_eq (box27686_1_gram553_run32_eq)

def box27686_1_gram553 : Tree 12 := .close 47 0x9761765176216190974060a996b898b661a590a32173914360529671a651a0519741a34150314031a6218621762132a0a940984043a761a58493a273827352732173a0738073914382a1a4718471a37153714371a6517031a62121303210
private theorem box27686_1_gram553_checked : box27686_1_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram553_run (by decide +kernel)

private def box27686_1_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram552_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a6938573967197317621a9409840213032106375617587a375a384932173a0738073914387a1a4718471a37163715371437170317621))).map Grid.toRows)
private def box27686_1_gram554_run0 : Option (Grid 12) := box27686_1_gram554_run0Rows.map Grid.ofRows
private theorem box27686_1_gram554_run0_eq : (box27686_1_gram552_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a6938573967197317621a9409840213032106375617587a375a384932173a0738073914387a1a4718471a37163715371437170317621)) = box27686_1_gram554_run0 := by decide +kernel

private theorem box27686_1_gram554_run : box27686_1_gram552_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a6938573967197317621a9409840213032106375617587a375a384932173a0738073914387a1a4718471a37163715371437170317621) = box27686_1_gram554_run0 :=
  box27686_1_gram554_run0_eq

def box27686_1_gram554 : Tree 12 := .close 32 0x63b8b39898b686a563a5a6938573967197317621a9409840213032106375617587a375a384932173a0738073914387a1a4718471a37163715371437170317621
private theorem box27686_1_gram554_checked : box27686_1_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram554_run (by decide +kernel)

def box27686_1_gram552 : Tree 12 := .split 57 0x61a5a273217376a2a651a6212130321061a5a2732173a6212130321061a5a2732173a621213032102173984091402130321061a580a38493a051a3414031a62198402130321084a743a7a67587a375a380a3a273217350736152a34121306320321075a35273217380735371437170312130 1 7 (-73523893501957) box27686_1_gram553 box27686_1_gram554
private theorem box27686_1_gram552_checked : box27686_1_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram552_run box27686_1_gram552_left_eq box27686_1_gram552_right_eq box27686_1_gram553_checked box27686_1_gram554_checked

private def box27686_1_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram551_right.bind (run row27686Orientation.signs 32 0x61a5a65161a576a2a62132a0213061a5a27382a1a62132a0213061a5a2738273a62132a0213061a5a273a051a34150414031a62132a09840213084a743a761a5a67587a375a3a27321738073a6539143635254715371a34132a043a787a375a3a27352736372a07253717031))).map Grid.toRows)
private def box27686_1_gram555_run0 : Option (Grid 12) := box27686_1_gram555_run0Rows.map Grid.ofRows
private theorem box27686_1_gram555_run0_eq : (box27686_1_gram551_right.bind (run row27686Orientation.signs 32 0x61a5a65161a576a2a62132a0213061a5a27382a1a62132a0213061a5a2738273a62132a0213061a5a273a051a34150414031a62132a09840213084a743a761a5a67587a375a3a27321738073a6539143635254715371a34132a043a787a375a3a27352736372a07253717031)) = box27686_1_gram555_run0 := by decide +kernel

private def box27686_1_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram555_run0.bind (run row27686Orientation.signs 22 0x61a5a65161a576a2a62132a0213061a5a27382a1a62132a0213061a5a2738273a62132a0213061a5a273a051))).map Grid.toRows)
private def box27686_1_gram555_run32 : Option (Grid 12) := box27686_1_gram555_run32Rows.map Grid.ofRows
private theorem box27686_1_gram555_run32_eq : (box27686_1_gram555_run0.bind (run row27686Orientation.signs 22 0x61a5a65161a576a2a62132a0213061a5a27382a1a62132a0213061a5a2738273a62132a0213061a5a273a051)) = box27686_1_gram555_run32 := by decide +kernel

private theorem box27686_1_gram555_run : box27686_1_gram551_right.bind (run row27686Orientation.signs 54 0x61a5a65161a576a2a62132a0213061a5a27382a1a62132a0213061a5a2738273a62132a0213061a5a273a051a34150414031a62132a09840213084a743a761a5a67587a375a3a27321738073a6539143635254715371a34132a043a787a375a3a27352736372a07253717031) = box27686_1_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x61a5a65161a576a2a62132a0213061a5a27382a1a62132a0213061a5a2738273a62132a0213061a5a273a051a34150414031a62132a09840213084a743a761a5a67587a375a3a27321738073a6539143635254715371a34132a043a787a375a3a27352736372a07253717031 box27686_1_gram555_run0_eq (box27686_1_gram555_run32_eq)

private def box27686_1_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram555_run32 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram555_left : Option (Grid 12) := box27686_1_gram555_leftRows.map Grid.ofRows
private theorem box27686_1_gram555_left_eq : splitChild? row27686Orientation.signs box27686_1_gram555_run32 0 0 1 7 (-73523893501957) false = box27686_1_gram555_left := by decide +kernel

private def box27686_1_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram555_run32 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram555_right : Option (Grid 12) := box27686_1_gram555_rightRows.map Grid.ofRows
private theorem box27686_1_gram555_right_eq : splitChild? row27686Orientation.signs box27686_1_gram555_run32 0 0 1 7 (-73523893501957) true = box27686_1_gram555_right := by decide +kernel

private def box27686_1_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram555_left.bind (run row27686Orientation.signs 28 0x862186b996b898b661a59873827321739671a6218621762132a09840974084a761a584932173a07380739143a072a4714371a65197317031))).map Grid.toRows)
private def box27686_1_gram556_run0 : Option (Grid 12) := box27686_1_gram556_run0Rows.map Grid.ofRows
private theorem box27686_1_gram556_run0_eq : (box27686_1_gram555_left.bind (run row27686Orientation.signs 28 0x862186b996b898b661a59873827321739671a6218621762132a09840974084a761a584932173a07380739143a072a4714371a65197317031)) = box27686_1_gram556_run0 := by decide +kernel

private theorem box27686_1_gram556_run : box27686_1_gram555_left.bind (run row27686Orientation.signs 28 0x862186b996b898b661a59873827321739671a6218621762132a09840974084a761a584932173a07380739143a072a4714371a65197317031) = box27686_1_gram556_run0 :=
  box27686_1_gram556_run0_eq

def box27686_1_gram556 : Tree 12 := .close 28 0x862186b996b898b661a59873827321739671a6218621762132a09840974084a761a584932173a07380739143a072a4714371a65197317031
private theorem box27686_1_gram556_checked : box27686_1_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram556_run (by decide +kernel)

private def box27686_1_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram555_right.bind (run row27686Orientation.signs 32 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a042a032a0a9409740914086b943a798b661a5926575a392a390a3a693a2738273527321739543914395626352967154715371a6516451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a38493a27382735273217380739143a07287a1a471a371637153714371a6517031))).map Grid.toRows)
private def box27686_1_gram557_run0 : Option (Grid 12) := box27686_1_gram557_run0Rows.map Grid.ofRows
private theorem box27686_1_gram557_run0_eq : (box27686_1_gram555_right.bind (run row27686Orientation.signs 32 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a042a032a0a9409740914086b943a798b661a5926575a392a390a3a693a2738273527321739543914395626352967154715371a6516451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a38493a27382735273217380739143a07287a1a471a371637153714371a6517031)) = box27686_1_gram557_run0 := by decide +kernel

private def box27686_1_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram557_run0.bind (run row27686Orientation.signs 32 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a042a032a0a9409740914086b943a798b661a5926575a392a390a3a693a2738273527321739543914395626352967154715371a6516451a0519741a34197315031))).map Grid.toRows)
private def box27686_1_gram557_run32 : Option (Grid 12) := box27686_1_gram557_run32Rows.map Grid.ofRows
private theorem box27686_1_gram557_run32_eq : (box27686_1_gram557_run0.bind (run row27686Orientation.signs 32 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a042a032a0a9409740914086b943a798b661a5926575a392a390a3a693a2738273527321739543914395626352967154715371a6516451a0519741a34197315031)) = box27686_1_gram557_run32 := by decide +kernel

private def box27686_1_gram557_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram557_run32.bind (run row27686Orientation.signs 20 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a0))).map Grid.toRows)
private def box27686_1_gram557_run64 : Option (Grid 12) := box27686_1_gram557_run64Rows.map Grid.ofRows
private theorem box27686_1_gram557_run64_eq : (box27686_1_gram557_run32.bind (run row27686Orientation.signs 20 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a0)) = box27686_1_gram557_run64 := by decide +kernel

private theorem box27686_1_gram557_run : box27686_1_gram555_right.bind (run row27686Orientation.signs 84 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a042a032a0a9409740914086b943a798b661a5926575a392a390a3a693a2738273527321739543914395626352967154715371a6516451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a38493a27382735273217380739143a07287a1a471a371637153714371a6517031) = box27686_1_gram557_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a042a032a0a9409740914086b943a798b661a5926575a392a390a3a693a2738273527321739543914395626352967154715371a6516451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a38493a27382735273217380739143a07287a1a471a371637153714371a6517031 box27686_1_gram557_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a042a032a0a9409740914086b943a798b661a5926575a392a390a3a693a2738273527321739543914395626352967154715371a6516451a0519741a34197315031 box27686_1_gram557_run32_eq (box27686_1_gram557_run64_eq))

def box27686_1_gram557 : Tree 12 := .close 84 0x6094605490a364935493a9536492a3829562635260529671647154715371826150314031762192a042a032a0a9409740914086b943a798b661a5926575a392a390a3a693a2738273527321739543914395626352967154715371a6516451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a38493a27382735273217380739143a07287a1a471a371637153714371a6517031
private theorem box27686_1_gram557_checked : box27686_1_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram555_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram557_run (by decide +kernel)

def box27686_1_gram555 : Tree 12 := .split 54 0x61a5a65161a576a2a62132a0213061a5a27382a1a62132a0213061a5a2738273a62132a0213061a5a273a051a34150414031a62132a09840213084a743a761a5a67587a375a3a27321738073a6539143635254715371a34132a043a787a375a3a27352736372a07253717031 1 7 (-73523893501957) box27686_1_gram556 box27686_1_gram557
private theorem box27686_1_gram555_checked : box27686_1_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram551_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram555_run box27686_1_gram555_left_eq box27686_1_gram555_right_eq box27686_1_gram556_checked box27686_1_gram557_checked

def box27686_1_gram551 : Tree 12 := .split 14 0x32a075a3a273a03132a0a273a341a03132a043a787a1a471a051a341 3 7 (22004502664668) box27686_1_gram552 box27686_1_gram555
private theorem box27686_1_gram551_checked : box27686_1_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram550_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram551_run box27686_1_gram551_left_eq box27686_1_gram551_right_eq box27686_1_gram552_checked box27686_1_gram555_checked

private def box27686_1_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram550_right.bind (run row27686Orientation.signs 32 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a392a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a0313210))).map Grid.toRows)
private def box27686_1_gram558_run0 : Option (Grid 12) := box27686_1_gram558_run0Rows.map Grid.ofRows
private theorem box27686_1_gram558_run0_eq : (box27686_1_gram550_right.bind (run row27686Orientation.signs 32 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a392a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a0313210)) = box27686_1_gram558_run0 := by decide +kernel

private def box27686_1_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram558_run0.bind (run row27686Orientation.signs 24 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a392a352a3))).map Grid.toRows)
private def box27686_1_gram558_run32 : Option (Grid 12) := box27686_1_gram558_run32Rows.map Grid.ofRows
private theorem box27686_1_gram558_run32_eq : (box27686_1_gram558_run0.bind (run row27686Orientation.signs 24 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a392a352a3)) = box27686_1_gram558_run32 := by decide +kernel

private theorem box27686_1_gram558_run : box27686_1_gram550_right.bind (run row27686Orientation.signs 56 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a392a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a0313210) = box27686_1_gram558_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a392a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a0313210 box27686_1_gram558_run0_eq (box27686_1_gram558_run32_eq)

def box27686_1_gram558 : Tree 12 := .close 56 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a392a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a0313210
private theorem box27686_1_gram558_checked : box27686_1_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram550_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram558_run (by decide +kernel)

def box27686_1_gram550 : Tree 12 := .split 29 0x21732130321021732130321050414031213032a0923043a7a2732173a4715471a341a0315031327043a775a3a173a072a471a371537143717031 1 10 (176991212816055) box27686_1_gram551 box27686_1_gram558
private theorem box27686_1_gram550_checked : box27686_1_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram550_run box27686_1_gram550_left_eq box27686_1_gram550_right_eq box27686_1_gram551_checked box27686_1_gram558_checked

def box27686_1_gram540 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram541 box27686_1_gram550
theorem box27686_1_gram540_checked : box27686_1_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram539_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram540_run box27686_1_gram540_left_eq box27686_1_gram540_right_eq box27686_1_gram541_checked box27686_1_gram550_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
