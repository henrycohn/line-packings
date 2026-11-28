module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram396_right.bind (run row27686Orientation.signs 6 0x95415471a931923043a775a3))).map Grid.toRows)
private def box27686_12_gram406_run0 : Option (Grid 12) := box27686_12_gram406_run0Rows.map Grid.ofRows
private theorem box27686_12_gram406_run0_eq : (box27686_12_gram396_right.bind (run row27686Orientation.signs 6 0x95415471a931923043a775a3)) = box27686_12_gram406_run0 := by decide +kernel

private theorem box27686_12_gram406_run : box27686_12_gram396_right.bind (run row27686Orientation.signs 6 0x95415471a931923043a775a3) = box27686_12_gram406_run0 :=
  box27686_12_gram406_run0_eq

private def box27686_12_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram406_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram406_left : Option (Grid 12) := box27686_12_gram406_leftRows.map Grid.ofRows
private theorem box27686_12_gram406_left_eq : splitChild? row27686Orientation.signs box27686_12_gram406_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram406_left := by decide +kernel

private def box27686_12_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram406_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram406_right : Option (Grid 12) := box27686_12_gram406_rightRows.map Grid.ofRows
private theorem box27686_12_gram406_right_eq : splitChild? row27686Orientation.signs box27686_12_gram406_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram406_right := by decide +kernel

private def box27686_12_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram406_left.bind (run row27686Orientation.signs 1 0x5041))).map Grid.toRows)
private def box27686_12_gram407_run0 : Option (Grid 12) := box27686_12_gram407_run0Rows.map Grid.ofRows
private theorem box27686_12_gram407_run0_eq : (box27686_12_gram406_left.bind (run row27686Orientation.signs 1 0x5041)) = box27686_12_gram407_run0 := by decide +kernel

private theorem box27686_12_gram407_run : box27686_12_gram406_left.bind (run row27686Orientation.signs 1 0x5041) = box27686_12_gram407_run0 :=
  box27686_12_gram407_run0_eq

private def box27686_12_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram407_run0 0 0 1 10 (177390031540784) false).map Grid.toRows)
private def box27686_12_gram407_left : Option (Grid 12) := box27686_12_gram407_leftRows.map Grid.ofRows
private theorem box27686_12_gram407_left_eq : splitChild? row27686Orientation.signs box27686_12_gram407_run0 0 0 1 10 (177390031540784) false = box27686_12_gram407_left := by decide +kernel

private def box27686_12_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram407_run0 0 0 1 10 (177390031540784) true).map Grid.toRows)
private def box27686_12_gram407_right : Option (Grid 12) := box27686_12_gram407_rightRows.map Grid.ofRows
private theorem box27686_12_gram407_right_eq : splitChild? row27686Orientation.signs box27686_12_gram407_run0 0 0 1 10 (177390031540784) true = box27686_12_gram407_right := by decide +kernel

private def box27686_12_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram407_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031))).map Grid.toRows)
private def box27686_12_gram408_run0 : Option (Grid 12) := box27686_12_gram408_run0Rows.map Grid.ofRows
private theorem box27686_12_gram408_run0_eq : (box27686_12_gram407_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031)) = box27686_12_gram408_run0 := by decide +kernel

private theorem box27686_12_gram408_run : box27686_12_gram407_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031) = box27686_12_gram408_run0 :=
  box27686_12_gram408_run0_eq

private def box27686_12_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram408_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram408_left : Option (Grid 12) := box27686_12_gram408_leftRows.map Grid.ofRows
private theorem box27686_12_gram408_left_eq : splitChild? row27686Orientation.signs box27686_12_gram408_run0 0 0 3 7 (2293395587369) false = box27686_12_gram408_left := by decide +kernel

private def box27686_12_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram408_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram408_right : Option (Grid 12) := box27686_12_gram408_rightRows.map Grid.ofRows
private theorem box27686_12_gram408_right_eq : splitChild? row27686Orientation.signs box27686_12_gram408_run0 0 0 3 7 (2293395587369) true = box27686_12_gram408_right := by decide +kernel

private def box27686_12_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram408_left.bind (run row27686Orientation.signs 12 0x984080a38471a0314031327087a375a38493914343717031))).map Grid.toRows)
private def box27686_12_gram409_run0 : Option (Grid 12) := box27686_12_gram409_run0Rows.map Grid.ofRows
private theorem box27686_12_gram409_run0_eq : (box27686_12_gram408_left.bind (run row27686Orientation.signs 12 0x984080a38471a0314031327087a375a38493914343717031)) = box27686_12_gram409_run0 := by decide +kernel

private theorem box27686_12_gram409_run : box27686_12_gram408_left.bind (run row27686Orientation.signs 12 0x984080a38471a0314031327087a375a38493914343717031) = box27686_12_gram409_run0 :=
  box27686_12_gram409_run0_eq

private def box27686_12_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram409_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram409_left : Option (Grid 12) := box27686_12_gram409_leftRows.map Grid.ofRows
private theorem box27686_12_gram409_left_eq : splitChild? row27686Orientation.signs box27686_12_gram409_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram409_left := by decide +kernel

private def box27686_12_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram409_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram409_right : Option (Grid 12) := box27686_12_gram409_rightRows.map Grid.ofRows
private theorem box27686_12_gram409_right_eq : splitChild? row27686Orientation.signs box27686_12_gram409_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram409_right := by decide +kernel

private def box27686_12_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram409_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b352ba3292a0b7a852b6b265b2a3b573ba32b7a8b398b265ba83b7839873b57352739740b398b79492a390a38793b7839783a9739873a273874140313270974087a38493a983a07375a1a371437197417031))).map Grid.toRows)
private def box27686_12_gram410_run0 : Option (Grid 12) := box27686_12_gram410_run0Rows.map Grid.ofRows
private theorem box27686_12_gram410_run0_eq : (box27686_12_gram409_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b352ba3292a0b7a852b6b265b2a3b573ba32b7a8b398b265ba83b7839873b57352739740b398b79492a390a38793b7839783a9739873a273874140313270974087a38493a983a07375a1a371437197417031)) = box27686_12_gram410_run0 := by decide +kernel

private def box27686_12_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram410_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573b792b352ba3292a0b7a852b6b265b2a3b573ba32))).map Grid.toRows)
private def box27686_12_gram410_run32 : Option (Grid 12) := box27686_12_gram410_run32Rows.map Grid.ofRows
private theorem box27686_12_gram410_run32_eq : (box27686_12_gram410_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573b792b352ba3292a0b7a852b6b265b2a3b573ba32)) = box27686_12_gram410_run32 := by decide +kernel

private theorem box27686_12_gram410_run : box27686_12_gram409_left.bind (run row27686Orientation.signs 45 0x52b6b2a3b573b792b352ba3292a0b7a852b6b265b2a3b573ba32b7a8b398b265ba83b7839873b57352739740b398b79492a390a38793b7839783a9739873a273874140313270974087a38493a983a07375a1a371437197417031) = box27686_12_gram410_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3b573b792b352ba3292a0b7a852b6b265b2a3b573ba32b7a8b398b265ba83b7839873b57352739740b398b79492a390a38793b7839783a9739873a273874140313270974087a38493a983a07375a1a371437197417031 box27686_12_gram410_run0_eq (box27686_12_gram410_run32_eq)

def box27686_12_gram410 : Tree 12 := .close 45 0x52b6b2a3b573b792b352ba3292a0b7a852b6b265b2a3b573ba32b7a8b398b265ba83b7839873b57352739740b398b79492a390a38793b7839783a9739873a273874140313270974087a38493a983a07375a1a371437197417031
private theorem box27686_12_gram410_checked : box27686_12_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram409_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram410_run (by decide +kernel)

private def box27686_12_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram409_right.bind (run row27686Orientation.signs 32 0x529696a5a6939562635296a0a690a94096b860525031a621862161a5a67575a392a390a398739573a2738273527381732173a65363525371a051503132a0a9409740632075a390a3a273527360525371a0315031403132a0a94087a375a3a2735273a073507387a175a1a471a37163715371437197417031))).map Grid.toRows)
private def box27686_12_gram411_run0 : Option (Grid 12) := box27686_12_gram411_run0Rows.map Grid.ofRows
private theorem box27686_12_gram411_run0_eq : (box27686_12_gram409_right.bind (run row27686Orientation.signs 32 0x529696a5a6939562635296a0a690a94096b860525031a621862161a5a67575a392a390a398739573a2738273527381732173a65363525371a051503132a0a9409740632075a390a3a273527360525371a0315031403132a0a94087a375a3a2735273a073507387a175a1a471a37163715371437197417031)) = box27686_12_gram411_run0 := by decide +kernel

private def box27686_12_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram411_run0.bind (run row27686Orientation.signs 28 0x529696a5a6939562635296a0a690a94096b860525031a621862161a5a67575a392a390a398739573a2738273527381732173a65363525371))).map Grid.toRows)
private def box27686_12_gram411_run32 : Option (Grid 12) := box27686_12_gram411_run32Rows.map Grid.ofRows
private theorem box27686_12_gram411_run32_eq : (box27686_12_gram411_run0.bind (run row27686Orientation.signs 28 0x529696a5a6939562635296a0a690a94096b860525031a621862161a5a67575a392a390a398739573a2738273527381732173a65363525371)) = box27686_12_gram411_run32 := by decide +kernel

private theorem box27686_12_gram411_run : box27686_12_gram409_right.bind (run row27686Orientation.signs 60 0x529696a5a6939562635296a0a690a94096b860525031a621862161a5a67575a392a390a398739573a2738273527381732173a65363525371a051503132a0a9409740632075a390a3a273527360525371a0315031403132a0a94087a375a3a2735273a073507387a175a1a471a37163715371437197417031) = box27686_12_gram411_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x529696a5a6939562635296a0a690a94096b860525031a621862161a5a67575a392a390a398739573a2738273527381732173a65363525371a051503132a0a9409740632075a390a3a273527360525371a0315031403132a0a94087a375a3a2735273a073507387a175a1a471a37163715371437197417031 box27686_12_gram411_run0_eq (box27686_12_gram411_run32_eq)

def box27686_12_gram411 : Tree 12 := .close 60 0x529696a5a6939562635296a0a690a94096b860525031a621862161a5a67575a392a390a398739573a2738273527381732173a65363525371a051503132a0a9409740632075a390a3a273527360525371a0315031403132a0a94087a375a3a2735273a073507387a175a1a471a37163715371437197417031
private theorem box27686_12_gram411_checked : box27686_12_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram409_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram411_run (by decide +kernel)

def box27686_12_gram409 : Tree 12 := .split 12 0x984080a38471a0314031327087a375a38493914343717031 1 7 (-101493843031803) box27686_12_gram410 box27686_12_gram411
private theorem box27686_12_gram409_checked : box27686_12_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram408_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram409_run box27686_12_gram409_left_eq box27686_12_gram409_right_eq box27686_12_gram410_checked box27686_12_gram411_checked

private def box27686_12_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram408_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_12_gram412_run0 : Option (Grid 12) := box27686_12_gram412_run0Rows.map Grid.ofRows
private theorem box27686_12_gram412_run0_eq : (box27686_12_gram408_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_12_gram412_run0 := by decide +kernel

private theorem box27686_12_gram412_run : box27686_12_gram408_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_12_gram412_run0 :=
  box27686_12_gram412_run0_eq

private def box27686_12_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram412_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram412_left : Option (Grid 12) := box27686_12_gram412_leftRows.map Grid.ofRows
private theorem box27686_12_gram412_left_eq : splitChild? row27686Orientation.signs box27686_12_gram412_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram412_left := by decide +kernel

private def box27686_12_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram412_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram412_right : Option (Grid 12) := box27686_12_gram412_rightRows.map Grid.ofRows
private theorem box27686_12_gram412_right_eq : splitChild? row27686Orientation.signs box27686_12_gram412_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram412_right := by decide +kernel

private def box27686_12_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram412_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b398b26587939873b5735273a05150319740b7a875a3ba83b78390735371b39875a3879397839873974087a392a390a3a273a34140313270a94098408493a983a0738073a4718471a371437197417031))).map Grid.toRows)
private def box27686_12_gram413_run0 : Option (Grid 12) := box27686_12_gram413_run0Rows.map Grid.ofRows
private theorem box27686_12_gram413_run0_eq : (box27686_12_gram412_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b398b26587939873b5735273a05150319740b7a875a3ba83b78390735371b39875a3879397839873974087a392a390a3a273a34140313270a94098408493a983a0738073a4718471a371437197417031)) = box27686_12_gram413_run0 := by decide +kernel

private def box27686_12_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram413_run0.bind (run row27686Orientation.signs 24 0xb753b562b732b7a8b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b398b26587939873b5735273a0515031))).map Grid.toRows)
private def box27686_12_gram413_run32 : Option (Grid 12) := box27686_12_gram413_run32Rows.map Grid.ofRows
private theorem box27686_12_gram413_run32_eq : (box27686_12_gram413_run0.bind (run row27686Orientation.signs 24 0xb753b562b732b7a8b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b398b26587939873b5735273a0515031)) = box27686_12_gram413_run32 := by decide +kernel

private theorem box27686_12_gram413_run : box27686_12_gram412_left.bind (run row27686Orientation.signs 56 0xb753b562b732b7a8b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b398b26587939873b5735273a05150319740b7a875a3ba83b78390735371b39875a3879397839873974087a392a390a3a273a34140313270a94098408493a983a0738073a4718471a371437197417031) = box27686_12_gram413_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb753b562b732b7a8b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b398b26587939873b5735273a05150319740b7a875a3ba83b78390735371b39875a3879397839873974087a392a390a3a273a34140313270a94098408493a983a0738073a4718471a371437197417031 box27686_12_gram413_run0_eq (box27686_12_gram413_run32_eq)

def box27686_12_gram413 : Tree 12 := .close 56 0xb753b562b732b7a8b2a852b6b265b2a3b5738273b3a2b792ba3292a0a940b7a8b398b26587939873b5735273a05150319740b7a875a3ba83b78390735371b39875a3879397839873974087a392a390a3a273a34140313270a94098408493a983a0738073a4718471a371437197417031
private theorem box27686_12_gram413_checked : box27686_12_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram413_run (by decide +kernel)

private def box27686_12_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram412_right.bind (run row27686Orientation.signs 32 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a2738273217376a2a62132a0a94061a5a67575a390a3a2732173a653635282a1a051503132a0a94090a39873a27352735371a051503132a0a9409740632075a390a3a27360525371a051503132a0a94087a375a390a3a983a27352732173a0735371a34140313270a940984097a375a38493a073807350739143a4718471a371537143717031))).map Grid.toRows)
private def box27686_12_gram414_run0 : Option (Grid 12) := box27686_12_gram414_run0Rows.map Grid.ofRows
private theorem box27686_12_gram414_run0_eq : (box27686_12_gram412_right.bind (run row27686Orientation.signs 32 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a2738273217376a2a62132a0a94061a5a67575a390a3a2732173a653635282a1a051503132a0a94090a39873a27352735371a051503132a0a9409740632075a390a3a27360525371a051503132a0a94087a375a390a3a983a27352732173a0735371a34140313270a940984097a375a38493a073807350739143a4718471a371537143717031)) = box27686_12_gram414_run0 := by decide +kernel

private def box27686_12_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram414_run0.bind (run row27686Orientation.signs 32 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a2738273217376a2a62132a0a94061a5a67575a390a3a2732173a653635282a1a051503132a0a94090a39873a27352735371a051503132a0a9409740632075a390a3a2736052))).map Grid.toRows)
private def box27686_12_gram414_run32 : Option (Grid 12) := box27686_12_gram414_run32Rows.map Grid.ofRows
private theorem box27686_12_gram414_run32_eq : (box27686_12_gram414_run0.bind (run row27686Orientation.signs 32 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a2738273217376a2a62132a0a94061a5a67575a390a3a2732173a653635282a1a051503132a0a94090a39873a27352735371a051503132a0a9409740632075a390a3a2736052)) = box27686_12_gram414_run32 := by decide +kernel

private def box27686_12_gram414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram414_run32.bind (run row27686Orientation.signs 32 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a27382732173))).map Grid.toRows)
private def box27686_12_gram414_run64 : Option (Grid 12) := box27686_12_gram414_run64Rows.map Grid.ofRows
private theorem box27686_12_gram414_run64_eq : (box27686_12_gram414_run32.bind (run row27686Orientation.signs 32 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a27382732173)) = box27686_12_gram414_run64 := by decide +kernel

private def box27686_12_gram414_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram414_run64.bind (run row27686Orientation.signs 17 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621))).map Grid.toRows)
private def box27686_12_gram414_run96 : Option (Grid 12) := box27686_12_gram414_run96Rows.map Grid.ofRows
private theorem box27686_12_gram414_run96_eq : (box27686_12_gram414_run64.bind (run row27686Orientation.signs 17 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621)) = box27686_12_gram414_run96 := by decide +kernel

private theorem box27686_12_gram414_run : box27686_12_gram412_right.bind (run row27686Orientation.signs 113 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a2738273217376a2a62132a0a94061a5a67575a390a3a2732173a653635282a1a051503132a0a94090a39873a27352735371a051503132a0a9409740632075a390a3a27360525371a051503132a0a94087a375a390a3a983a27352732173a0735371a34140313270a940984097a375a38493a073807350739143a4718471a371537143717031) = box27686_12_gram414_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a2738273217376a2a62132a0a94061a5a67575a390a3a2732173a653635282a1a051503132a0a94090a39873a27352735371a051503132a0a9409740632075a390a3a27360525371a051503132a0a94087a375a390a3a983a27352732173a0735371a34140313270a940984097a375a38493a073807350739143a4718471a371537143717031 box27686_12_gram414_run0_eq (run_from_eq row27686Orientation.signs 32 49 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a2738273217376a2a62132a0a94061a5a67575a390a3a2732173a653635282a1a051503132a0a94090a39873a27352735371a051503132a0a9409740632075a390a3a2736052 box27686_12_gram414_run32_eq (run_from_eq row27686Orientation.signs 32 17 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a27382732173 box27686_12_gram414_run64_eq (box27686_12_gram414_run96_eq)))

def box27686_12_gram414 : Tree 12 := .close 113 0x9673769263729762769196819261862186b963b996b8b39898b661a59671a651a621862186b996b861a5217376929671a651a6218621974096b861a592a390a3a273827376929671a621862192a032a0a9409740914061a592a390a3a2738273217376a2a62132a0a94061a5a67575a390a3a2732173a653635282a1a051503132a0a94090a39873a27352735371a051503132a0a9409740632075a390a3a27360525371a051503132a0a94087a375a390a3a983a27352732173a0735371a34140313270a940984097a375a38493a073807350739143a4718471a371537143717031
private theorem box27686_12_gram414_checked : box27686_12_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram414_run (by decide +kernel)

def box27686_12_gram412 : Tree 12 := .split 1 0x87a3 1 7 (-101493843031803) box27686_12_gram413 box27686_12_gram414
private theorem box27686_12_gram412_checked : box27686_12_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram408_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram412_run box27686_12_gram412_left_eq box27686_12_gram412_right_eq box27686_12_gram413_checked box27686_12_gram414_checked

def box27686_12_gram408 : Tree 12 := .split 9 0x98a3a341a94084a787a387a1a471a051a031 3 7 (2293395587369) box27686_12_gram409 box27686_12_gram412
private theorem box27686_12_gram408_checked : box27686_12_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram407_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram408_run box27686_12_gram408_left_eq box27686_12_gram408_right_eq box27686_12_gram409_checked box27686_12_gram412_checked

private def box27686_12_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram407_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_12_gram415_run0 : Option (Grid 12) := box27686_12_gram415_run0Rows.map Grid.ofRows
private theorem box27686_12_gram415_run0_eq : (box27686_12_gram407_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_12_gram415_run0 := by decide +kernel

private theorem box27686_12_gram415_run : box27686_12_gram407_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_12_gram415_run0 :=
  box27686_12_gram415_run0_eq

def box27686_12_gram415 : Tree 12 := .close 1 0xa031
private theorem box27686_12_gram415_checked : box27686_12_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram407_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram415_run (by decide +kernel)

def box27686_12_gram407 : Tree 12 := .split 1 0x5041 1 10 (177390031540784) box27686_12_gram408 box27686_12_gram415
private theorem box27686_12_gram407_checked : box27686_12_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram406_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram407_run box27686_12_gram407_left_eq box27686_12_gram407_right_eq box27686_12_gram408_checked box27686_12_gram415_checked

private def box27686_12_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram406_right.bind (run row27686Orientation.signs 23 0x6320605232a050a3a2735273a34132a075a3a273a073a471a341a031503140313270a173a471a371537143717031))).map Grid.toRows)
private def box27686_12_gram416_run0 : Option (Grid 12) := box27686_12_gram416_run0Rows.map Grid.ofRows
private theorem box27686_12_gram416_run0_eq : (box27686_12_gram406_right.bind (run row27686Orientation.signs 23 0x6320605232a050a3a2735273a34132a075a3a273a073a471a341a031503140313270a173a471a371537143717031)) = box27686_12_gram416_run0 := by decide +kernel

private theorem box27686_12_gram416_run : box27686_12_gram406_right.bind (run row27686Orientation.signs 23 0x6320605232a050a3a2735273a34132a075a3a273a073a471a341a031503140313270a173a471a371537143717031) = box27686_12_gram416_run0 :=
  box27686_12_gram416_run0_eq

private def box27686_12_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram416_run0 0 0 1 10 (171832294582557) false).map Grid.toRows)
private def box27686_12_gram416_left : Option (Grid 12) := box27686_12_gram416_leftRows.map Grid.ofRows
private theorem box27686_12_gram416_left_eq : splitChild? row27686Orientation.signs box27686_12_gram416_run0 0 0 1 10 (171832294582557) false = box27686_12_gram416_left := by decide +kernel

private def box27686_12_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram416_run0 0 0 1 10 (171832294582557) true).map Grid.toRows)
private def box27686_12_gram416_right : Option (Grid 12) := box27686_12_gram416_rightRows.map Grid.ofRows
private theorem box27686_12_gram416_right_eq : splitChild? row27686Orientation.signs box27686_12_gram416_run0 0 0 1 10 (171832294582557) true = box27686_12_gram416_right := by decide +kernel

private def box27686_12_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram416_left.bind (run row27686Orientation.signs 27 0xa653635232a02130a273527332a0a940a273a03132a075a390a3a273a051a34132a0a94084a787a380a350a3a273a471a051a341a031))).map Grid.toRows)
private def box27686_12_gram417_run0 : Option (Grid 12) := box27686_12_gram417_run0Rows.map Grid.ofRows
private theorem box27686_12_gram417_run0_eq : (box27686_12_gram416_left.bind (run row27686Orientation.signs 27 0xa653635232a02130a273527332a0a940a273a03132a075a390a3a273a051a34132a0a94084a787a380a350a3a273a471a051a341a031)) = box27686_12_gram417_run0 := by decide +kernel

private theorem box27686_12_gram417_run : box27686_12_gram416_left.bind (run row27686Orientation.signs 27 0xa653635232a02130a273527332a0a940a273a03132a075a390a3a273a051a34132a0a94084a787a380a350a3a273a471a051a341a031) = box27686_12_gram417_run0 :=
  box27686_12_gram417_run0_eq

private def box27686_12_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram417_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram417_left : Option (Grid 12) := box27686_12_gram417_leftRows.map Grid.ofRows
private theorem box27686_12_gram417_left_eq : splitChild? row27686Orientation.signs box27686_12_gram417_run0 0 0 3 7 (2293395587369) false = box27686_12_gram417_left := by decide +kernel

private def box27686_12_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram417_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram417_right : Option (Grid 12) := box27686_12_gram417_rightRows.map Grid.ofRows
private theorem box27686_12_gram417_right_eq : splitChild? row27686Orientation.signs box27686_12_gram417_run0 0 0 3 7 (2293395587369) true = box27686_12_gram417_right := by decide +kernel

private def box27686_12_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram417_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a563a5a675957475a3a693a95397539562635276325471a341862196a092a032a0a9409840954081a761a5a67575a392a321a390a380a38493a273827352732173a0738073a65363526052763287a1a47184715471a37163715371437170315031403132a0a940984087a375a371a390a3a2735273a0738073537143717031))).map Grid.toRows)
private def box27686_12_gram418_run0 : Option (Grid 12) := box27686_12_gram418_run0Rows.map Grid.ofRows
private theorem box27686_12_gram418_run0_eq : (box27686_12_gram417_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a563a5a675957475a3a693a95397539562635276325471a341862196a092a032a0a9409840954081a761a5a67575a392a321a390a380a38493a273827352732173a0738073a65363526052763287a1a47184715471a37163715371437170315031403132a0a940984087a375a371a390a3a2735273a0738073537143717031)) = box27686_12_gram418_run0 := by decide +kernel

private def box27686_12_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram418_run0.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a563a5a675957475a3a693a95397539562635276325471a341862196a092a032a0a9409840954081a761a5a67575a392a321a390a380a38493a27382735273))).map Grid.toRows)
private def box27686_12_gram418_run32 : Option (Grid 12) := box27686_12_gram418_run32Rows.map Grid.ofRows
private theorem box27686_12_gram418_run32_eq : (box27686_12_gram418_run0.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a563a5a675957475a3a693a95397539562635276325471a341862196a092a032a0a9409840954081a761a5a67575a392a321a390a380a38493a27382735273)) = box27686_12_gram418_run32 := by decide +kernel

private def box27686_12_gram418_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram418_run32.bind (run row27686Orientation.signs 5 0x63a996b863b8b39898b6))).map Grid.toRows)
private def box27686_12_gram418_run64 : Option (Grid 12) := box27686_12_gram418_run64Rows.map Grid.ofRows
private theorem box27686_12_gram418_run64_eq : (box27686_12_gram418_run32.bind (run row27686Orientation.signs 5 0x63a996b863b8b39898b6)) = box27686_12_gram418_run64 := by decide +kernel

private theorem box27686_12_gram418_run : box27686_12_gram417_left.bind (run row27686Orientation.signs 69 0x63a996b863b8b39898b696a563a5a675957475a3a693a95397539562635276325471a341862196a092a032a0a9409840954081a761a5a67575a392a321a390a380a38493a273827352732173a0738073a65363526052763287a1a47184715471a37163715371437170315031403132a0a940984087a375a371a390a3a2735273a0738073537143717031) = box27686_12_gram418_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x63a996b863b8b39898b696a563a5a675957475a3a693a95397539562635276325471a341862196a092a032a0a9409840954081a761a5a67575a392a321a390a380a38493a273827352732173a0738073a65363526052763287a1a47184715471a37163715371437170315031403132a0a940984087a375a371a390a3a2735273a0738073537143717031 box27686_12_gram418_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x63a996b863b8b39898b696a563a5a675957475a3a693a95397539562635276325471a341862196a092a032a0a9409840954081a761a5a67575a392a321a390a380a38493a27382735273 box27686_12_gram418_run32_eq (box27686_12_gram418_run64_eq))

def box27686_12_gram418 : Tree 12 := .close 69 0x63a996b863b8b39898b696a563a5a675957475a3a693a95397539562635276325471a341862196a092a032a0a9409840954081a761a5a67575a392a321a390a380a38493a273827352732173a0738073a65363526052763287a1a47184715471a37163715371437170315031403132a0a940984087a375a371a390a3a2735273a0738073537143717031
private theorem box27686_12_gram418_checked : box27686_12_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram418_run (by decide +kernel)

private def box27686_12_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram417_right.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a0314031a621862196a032a0a9409840213043a761a5a67587a375a381a390a380a38493a273827352732173a0738073605287a182a18471a341a0314031a62132a0a9409840213043a761a5a67587a375a381a390a38493a27352732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031))).map Grid.toRows)
private def box27686_12_gram419_run0 : Option (Grid 12) := box27686_12_gram419_run0Rows.map Grid.ofRows
private theorem box27686_12_gram419_run0_eq : (box27686_12_gram417_right.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a0314031a621862196a032a0a9409840213043a761a5a67587a375a381a390a380a38493a273827352732173a0738073605287a182a18471a341a0314031a62132a0a9409840213043a761a5a67587a375a381a390a38493a27352732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031)) = box27686_12_gram419_run0 := by decide +kernel

private def box27686_12_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram419_run0.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a0314031a621862196a032a0a9409840213043a761a5a67587a375a381a390a380a38493a273827352732173a0738073605287a182a18471a341a0314031a62132a0))).map Grid.toRows)
private def box27686_12_gram419_run32 : Option (Grid 12) := box27686_12_gram419_run32Rows.map Grid.ofRows
private theorem box27686_12_gram419_run32_eq : (box27686_12_gram419_run0.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a0314031a621862196a032a0a9409840213043a761a5a67587a375a381a390a380a38493a273827352732173a0738073605287a182a18471a341a0314031a62132a0)) = box27686_12_gram419_run32 := by decide +kernel

private def box27686_12_gram419_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram419_run32.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a031))).map Grid.toRows)
private def box27686_12_gram419_run64 : Option (Grid 12) := box27686_12_gram419_run64Rows.map Grid.ofRows
private theorem box27686_12_gram419_run64_eq : (box27686_12_gram419_run32.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a031)) = box27686_12_gram419_run64 := by decide +kernel

private def box27686_12_gram419_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram419_run64.bind (run row27686Orientation.signs 15 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a5))).map Grid.toRows)
private def box27686_12_gram419_run96 : Option (Grid 12) := box27686_12_gram419_run96Rows.map Grid.ofRows
private theorem box27686_12_gram419_run96_eq : (box27686_12_gram419_run64.bind (run row27686Orientation.signs 15 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a5)) = box27686_12_gram419_run96 := by decide +kernel

private theorem box27686_12_gram419_run : box27686_12_gram417_right.bind (run row27686Orientation.signs 111 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a0314031a621862196a032a0a9409840213043a761a5a67587a375a381a390a380a38493a273827352732173a0738073605287a182a18471a341a0314031a62132a0a9409840213043a761a5a67587a375a381a390a38493a27352732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031) = box27686_12_gram419_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a0314031a621862196a032a0a9409840213043a761a5a67587a375a381a390a380a38493a273827352732173a0738073605287a182a18471a341a0314031a62132a0a9409840213043a761a5a67587a375a381a390a38493a27352732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031 box27686_12_gram419_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a0314031a621862196a032a0a9409840213043a761a5a67587a375a381a390a380a38493a273827352732173a0738073605287a182a18471a341a0314031a62132a0 box27686_12_gram419_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a031 box27686_12_gram419_run64_eq (box27686_12_gram419_run96_eq)))

def box27686_12_gram419 : Tree 12 := .close 111 0x529696a59574a6935273a9539753956263526371a65196a096b898b661a592a390a3a2737632a651a621862196a092a032a0a94098409540213086b996b861a581a390a380a38493a2738273527321736352605284715471a651a341a0314031a621862196a032a0a9409840213043a761a5a67587a375a381a390a380a38493a273827352732173a0738073605287a182a18471a341a0314031a62132a0a9409840213043a761a5a67587a375a381a390a38493a27352732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031
private theorem box27686_12_gram419_checked : box27686_12_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram417_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram419_run (by decide +kernel)

def box27686_12_gram417 : Tree 12 := .split 27 0xa653635232a02130a273527332a0a940a273a03132a075a390a3a273a051a34132a0a94084a787a380a350a3a273a471a051a341a031 3 7 (2293395587369) box27686_12_gram418 box27686_12_gram419
private theorem box27686_12_gram417_checked : box27686_12_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram417_run box27686_12_gram417_left_eq box27686_12_gram417_right_eq box27686_12_gram418_checked box27686_12_gram419_checked

private def box27686_12_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram416_right.bind (run row27686Orientation.signs 1 0x73a1))).map Grid.toRows)
private def box27686_12_gram420_run0 : Option (Grid 12) := box27686_12_gram420_run0Rows.map Grid.ofRows
private theorem box27686_12_gram420_run0_eq : (box27686_12_gram416_right.bind (run row27686Orientation.signs 1 0x73a1)) = box27686_12_gram420_run0 := by decide +kernel

private theorem box27686_12_gram420_run : box27686_12_gram416_right.bind (run row27686Orientation.signs 1 0x73a1) = box27686_12_gram420_run0 :=
  box27686_12_gram420_run0_eq

def box27686_12_gram420 : Tree 12 := .close 1 0x73a1
private theorem box27686_12_gram420_checked : box27686_12_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram416_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram420_run (by decide +kernel)

def box27686_12_gram416 : Tree 12 := .split 23 0x6320605232a050a3a2735273a34132a075a3a273a073a471a341a031503140313270a173a471a371537143717031 1 10 (171832294582557) box27686_12_gram417 box27686_12_gram420
private theorem box27686_12_gram416_checked : box27686_12_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram406_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram416_run box27686_12_gram416_left_eq box27686_12_gram416_right_eq box27686_12_gram417_checked box27686_12_gram420_checked

def box27686_12_gram406 : Tree 12 := .split 6 0x95415471a931923043a775a3 1 7 (-89861023753828) box27686_12_gram407 box27686_12_gram416
theorem box27686_12_gram406_checked : box27686_12_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram406_run box27686_12_gram406_left_eq box27686_12_gram406_right_eq box27686_12_gram407_checked box27686_12_gram416_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
