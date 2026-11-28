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
private def box27686_11_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram315_left.bind (run row27686Orientation.signs 4 0xa941954191434371))).map Grid.toRows)
private def box27686_11_gram316_run0 : Option (Grid 12) := box27686_11_gram316_run0Rows.map Grid.ofRows
private theorem box27686_11_gram316_run0_eq : (box27686_11_gram315_left.bind (run row27686Orientation.signs 4 0xa941954191434371)) = box27686_11_gram316_run0 := by decide +kernel

private theorem box27686_11_gram316_run : box27686_11_gram315_left.bind (run row27686Orientation.signs 4 0xa941954191434371) = box27686_11_gram316_run0 :=
  box27686_11_gram316_run0_eq

private def box27686_11_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram316_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram316_left : Option (Grid 12) := box27686_11_gram316_leftRows.map Grid.ofRows
private theorem box27686_11_gram316_left_eq : splitChild? row27686Orientation.signs box27686_11_gram316_run0 0 0 1 10 (136074157382387) false = box27686_11_gram316_left := by decide +kernel

private def box27686_11_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram316_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram316_right : Option (Grid 12) := box27686_11_gram316_rightRows.map Grid.ofRows
private theorem box27686_11_gram316_right_eq : splitChild? row27686Orientation.signs box27686_11_gram316_run0 0 0 1 10 (136074157382387) true = box27686_11_gram316_right := by decide +kernel

private theorem box27686_11_gram317_run : box27686_11_gram316_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram316_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram316_left

private def box27686_11_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram316_left 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram317_left : Option (Grid 12) := box27686_11_gram317_leftRows.map Grid.ofRows
private theorem box27686_11_gram317_left_eq : splitChild? row27686Orientation.signs box27686_11_gram316_left 0 0 3 7 (1871769474066) false = box27686_11_gram317_left := by decide +kernel

private def box27686_11_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram316_left 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram317_right : Option (Grid 12) := box27686_11_gram317_rightRows.map Grid.ofRows
private theorem box27686_11_gram317_right_eq : splitChild? row27686Orientation.signs box27686_11_gram316_left 0 0 3 7 (1871769474066) true = box27686_11_gram317_right := by decide +kernel

private def box27686_11_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram317_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_11_gram318_run0 : Option (Grid 12) := box27686_11_gram318_run0Rows.map Grid.ofRows
private theorem box27686_11_gram318_run0_eq : (box27686_11_gram317_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_11_gram318_run0 := by decide +kernel

private theorem box27686_11_gram318_run : box27686_11_gram317_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_11_gram318_run0 :=
  box27686_11_gram318_run0_eq

private def box27686_11_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram318_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram318_left : Option (Grid 12) := box27686_11_gram318_leftRows.map Grid.ofRows
private theorem box27686_11_gram318_left_eq : splitChild? row27686Orientation.signs box27686_11_gram318_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram318_left := by decide +kernel

private def box27686_11_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram318_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram318_right : Option (Grid 12) := box27686_11_gram318_rightRows.map Grid.ofRows
private theorem box27686_11_gram318_right_eq : splitChild? row27686Orientation.signs box27686_11_gram318_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram318_right := by decide +kernel

private def box27686_11_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram318_left.bind (run row27686Orientation.signs 16 0x40a880a7a09487938493a98380739871974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_11_gram319_run0 : Option (Grid 12) := box27686_11_gram319_run0Rows.map Grid.ofRows
private theorem box27686_11_gram319_run0_eq : (box27686_11_gram318_left.bind (run row27686Orientation.signs 16 0x40a880a7a09487938493a98380739871974087a3a073a471a371437197417031)) = box27686_11_gram319_run0 := by decide +kernel

private theorem box27686_11_gram319_run : box27686_11_gram318_left.bind (run row27686Orientation.signs 16 0x40a880a7a09487938493a98380739871974087a3a073a471a371437197417031) = box27686_11_gram319_run0 :=
  box27686_11_gram319_run0_eq

def box27686_11_gram319 : Tree 12 := .close 16 0x40a880a7a09487938493a98380739871974087a3a073a471a371437197417031
private theorem box27686_11_gram319_checked : box27686_11_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram319_run (by decide +kernel)

private def box27686_11_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram318_right.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382735273817387a1ba81b78153718741b398b198b193987381739740b398b79491748793849397839873a273217398718471403132709740843087a380a3a07375a1a371437197417031))).map Grid.toRows)
private def box27686_11_gram320_run0 : Option (Grid 12) := box27686_11_gram320_run0Rows.map Grid.ofRows
private theorem box27686_11_gram320_run0_eq : (box27686_11_gram318_right.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382735273817387a1ba81b78153718741b398b198b193987381739740b398b79491748793849397839873a273217398718471403132709740843087a380a3a07375a1a371437197417031)) = box27686_11_gram320_run0 := by decide +kernel

private def box27686_11_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram320_run0.bind (run row27686Orientation.signs 17 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382735273817387a1ba81))).map Grid.toRows)
private def box27686_11_gram320_run32 : Option (Grid 12) := box27686_11_gram320_run32Rows.map Grid.ofRows
private theorem box27686_11_gram320_run32_eq : (box27686_11_gram320_run0.bind (run row27686Orientation.signs 17 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382735273817387a1ba81)) = box27686_11_gram320_run32 := by decide +kernel

private theorem box27686_11_gram320_run : box27686_11_gram318_right.bind (run row27686Orientation.signs 49 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382735273817387a1ba81b78153718741b398b198b193987381739740b398b79491748793849397839873a273217398718471403132709740843087a380a3a07375a1a371437197417031) = box27686_11_gram320_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382735273817387a1ba81b78153718741b398b198b193987381739740b398b79491748793849397839873a273217398718471403132709740843087a380a3a07375a1a371437197417031 box27686_11_gram320_run0_eq (box27686_11_gram320_run32_eq)

def box27686_11_gram320 : Tree 12 := .close 49 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382735273817387a1ba81b78153718741b398b198b193987381739740b398b79491748793849397839873a273217398718471403132709740843087a380a3a07375a1a371437197417031
private theorem box27686_11_gram320_checked : box27686_11_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram318_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram320_run (by decide +kernel)

def box27686_11_gram318 : Tree 12 := .split 3 0x403191434371 1 7 (-101108986783526) box27686_11_gram319 box27686_11_gram320
private theorem box27686_11_gram318_checked : box27686_11_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram317_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram318_run box27686_11_gram318_left_eq box27686_11_gram318_right_eq box27686_11_gram319_checked box27686_11_gram320_checked

private theorem box27686_11_gram321_run : box27686_11_gram317_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram317_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram317_right

private def box27686_11_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram317_right 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram321_left : Option (Grid 12) := box27686_11_gram321_leftRows.map Grid.ofRows
private theorem box27686_11_gram321_left_eq : splitChild? row27686Orientation.signs box27686_11_gram317_right 0 0 1 7 (-101108986783526) false = box27686_11_gram321_left := by decide +kernel

private def box27686_11_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram317_right 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram321_right : Option (Grid 12) := box27686_11_gram321_rightRows.map Grid.ofRows
private theorem box27686_11_gram321_right_eq : splitChild? row27686Orientation.signs box27686_11_gram317_right 0 0 1 7 (-101108986783526) true = box27686_11_gram321_right := by decide +kernel

private def box27686_11_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram321_left.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a983a073907380739871974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_11_gram322_run0 : Option (Grid 12) := box27686_11_gram322_run0Rows.map Grid.ofRows
private theorem box27686_11_gram322_run0_eq : (box27686_11_gram321_left.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a983a073907380739871974087a3a471a371437197417031)) = box27686_11_gram322_run0 := by decide +kernel

private theorem box27686_11_gram322_run : box27686_11_gram321_left.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a983a073907380739871974087a3a471a371437197417031) = box27686_11_gram322_run0 :=
  box27686_11_gram322_run0_eq

def box27686_11_gram322 : Tree 12 := .close 17 0x40a880a7a09487938493a983a073907380739871974087a3a471a371437197417031
private theorem box27686_11_gram322_checked : box27686_11_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram321_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram322_run (by decide +kernel)

private def box27686_11_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram321_right.bind (run row27686Orientation.signs 32 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a27382738173807387a1ba81b7818741a341a4909740b398b198b193a983b083a083908398738173a07380919571857184718741a341a490a9409740b398b79491748493a983978398739173817390738471874184a0974087a38493978352732173a07380735073809198715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram323_run0 : Option (Grid 12) := box27686_11_gram323_run0Rows.map Grid.ofRows
private theorem box27686_11_gram323_run0_eq : (box27686_11_gram321_right.bind (run row27686Orientation.signs 32 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a27382738173807387a1ba81b7818741a341a4909740b398b198b193a983b083a083908398738173a07380919571857184718741a341a490a9409740b398b79491748493a983978398739173817390738471874184a0974087a38493978352732173a07380735073809198715371a34197314031327087a3914375a1a471a37143717031)) = box27686_11_gram323_run0 := by decide +kernel

private def box27686_11_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram323_run0.bind (run row27686Orientation.signs 32 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a27382738173807387a1ba81b7818741a341a4909740b398b198b193a983b083a083908398738173a07380919571857184718741a341a490a9409740b398b79491748493))).map Grid.toRows)
private def box27686_11_gram323_run32 : Option (Grid 12) := box27686_11_gram323_run32Rows.map Grid.ofRows
private theorem box27686_11_gram323_run32_eq : (box27686_11_gram323_run0.bind (run row27686Orientation.signs 32 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a27382738173807387a1ba81b7818741a341a4909740b398b198b193a983b083a083908398738173a07380919571857184718741a341a490a9409740b398b79491748493)) = box27686_11_gram323_run32 := by decide +kernel

private def box27686_11_gram323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram323_run32.bind (run row27686Orientation.signs 20 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a2738273))).map Grid.toRows)
private def box27686_11_gram323_run64 : Option (Grid 12) := box27686_11_gram323_run64Rows.map Grid.ofRows
private theorem box27686_11_gram323_run64_eq : (box27686_11_gram323_run32.bind (run row27686Orientation.signs 20 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a2738273)) = box27686_11_gram323_run64 := by decide +kernel

private theorem box27686_11_gram323_run : box27686_11_gram321_right.bind (run row27686Orientation.signs 84 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a27382738173807387a1ba81b7818741a341a4909740b398b198b193a983b083a083908398738173a07380919571857184718741a341a490a9409740b398b79491748493a983978398739173817390738471874184a0974087a38493978352732173a07380735073809198715371a34197314031327087a3914375a1a471a37143717031) = box27686_11_gram323_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a27382738173807387a1ba81b7818741a341a4909740b398b198b193a983b083a083908398738173a07380919571857184718741a341a490a9409740b398b79491748493a983978398739173817390738471874184a0974087a38493978352732173a07380735073809198715371a34197314031327087a3914375a1a471a37143717031 box27686_11_gram323_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a27382738173807387a1ba81b7818741a341a4909740b398b198b193a983b083a083908398738173a07380919571857184718741a341a490a9409740b398b79491748493 box27686_11_gram323_run32_eq (box27686_11_gram323_run64_eq))

def box27686_11_gram323 : Tree 12 := .close 84 0xb0626052b281b081508185b995b8b198b09852b6b1a5b2659174b2a397839873b5738573a27382738173807387a1ba81b7818741a341a4909740b398b198b193a983b083a083908398738173a07380919571857184718741a341a490a9409740b398b79491748493a983978398739173817390738471874184a0974087a38493978352732173a07380735073809198715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_11_gram323_checked : box27686_11_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram321_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram323_run (by decide +kernel)

def box27686_11_gram321 : Tree 12 := .split 0 0x0 1 7 (-101108986783526) box27686_11_gram322 box27686_11_gram323
private theorem box27686_11_gram321_checked : box27686_11_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram317_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram321_run box27686_11_gram321_left_eq box27686_11_gram321_right_eq box27686_11_gram322_checked box27686_11_gram323_checked

def box27686_11_gram317 : Tree 12 := .split 0 0x0 3 7 (1871769474066) box27686_11_gram318 box27686_11_gram321
private theorem box27686_11_gram317_checked : box27686_11_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram316_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram317_run box27686_11_gram317_left_eq box27686_11_gram317_right_eq box27686_11_gram318_checked box27686_11_gram321_checked

private theorem box27686_11_gram324_run : box27686_11_gram316_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram316_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram316_right

private def box27686_11_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram316_right 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram324_left : Option (Grid 12) := box27686_11_gram324_leftRows.map Grid.ofRows
private theorem box27686_11_gram324_left_eq : splitChild? row27686Orientation.signs box27686_11_gram316_right 0 0 3 7 (1871769474066) false = box27686_11_gram324_left := by decide +kernel

private def box27686_11_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram316_right 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram324_right : Option (Grid 12) := box27686_11_gram324_rightRows.map Grid.ofRows
private theorem box27686_11_gram324_right_eq : splitChild? row27686Orientation.signs box27686_11_gram316_right 0 0 3 7 (1871769474066) true = box27686_11_gram324_right := by decide +kernel

private def box27686_11_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram324_left.bind (run row27686Orientation.signs 4 0x403187a375a3a371))).map Grid.toRows)
private def box27686_11_gram325_run0 : Option (Grid 12) := box27686_11_gram325_run0Rows.map Grid.ofRows
private theorem box27686_11_gram325_run0_eq : (box27686_11_gram324_left.bind (run row27686Orientation.signs 4 0x403187a375a3a371)) = box27686_11_gram325_run0 := by decide +kernel

private theorem box27686_11_gram325_run : box27686_11_gram324_left.bind (run row27686Orientation.signs 4 0x403187a375a3a371) = box27686_11_gram325_run0 :=
  box27686_11_gram325_run0_eq

private def box27686_11_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram325_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram325_left : Option (Grid 12) := box27686_11_gram325_leftRows.map Grid.ofRows
private theorem box27686_11_gram325_left_eq : splitChild? row27686Orientation.signs box27686_11_gram325_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram325_left := by decide +kernel

private def box27686_11_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram325_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram325_right : Option (Grid 12) := box27686_11_gram325_rightRows.map Grid.ofRows
private theorem box27686_11_gram325_right_eq : splitChild? row27686Orientation.signs box27686_11_gram325_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram325_right := by decide +kernel

private def box27686_11_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram325_left.bind (run row27686Orientation.signs 22 0xb7839740b3988793987390739840974084a7879384938073987140313270974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_11_gram326_run0 : Option (Grid 12) := box27686_11_gram326_run0Rows.map Grid.ofRows
private theorem box27686_11_gram326_run0_eq : (box27686_11_gram325_left.bind (run row27686Orientation.signs 22 0xb7839740b3988793987390739840974084a7879384938073987140313270974087a3a471a371437197417031)) = box27686_11_gram326_run0 := by decide +kernel

private theorem box27686_11_gram326_run : box27686_11_gram325_left.bind (run row27686Orientation.signs 22 0xb7839740b3988793987390739840974084a7879384938073987140313270974087a3a471a371437197417031) = box27686_11_gram326_run0 :=
  box27686_11_gram326_run0_eq

private def box27686_11_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram326_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram326_left : Option (Grid 12) := box27686_11_gram326_leftRows.map Grid.ofRows
private theorem box27686_11_gram326_left_eq : splitChild? row27686Orientation.signs box27686_11_gram326_run0 0 0 1 10 (147729214248674) false = box27686_11_gram326_left := by decide +kernel

private def box27686_11_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram326_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram326_right : Option (Grid 12) := box27686_11_gram326_rightRows.map Grid.ofRows
private theorem box27686_11_gram326_right_eq : splitChild? row27686Orientation.signs box27686_11_gram326_run0 0 0 1 10 (147729214248674) true = box27686_11_gram326_right := by decide +kernel

private def box27686_11_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram326_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b3a9b398b7949873a94087a3a9835273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_11_gram327_run0 : Option (Grid 12) := box27686_11_gram327_run0Rows.map Grid.ofRows
private theorem box27686_11_gram327_run0_eq : (box27686_11_gram326_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b3a9b398b7949873a94087a3a9835273a07375a1a471a371a341)) = box27686_11_gram327_run0 := by decide +kernel

private theorem box27686_11_gram327_run : box27686_11_gram326_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b3a9b398b7949873a94087a3a9835273a07375a1a471a371a341) = box27686_11_gram327_run0 :=
  box27686_11_gram327_run0_eq

def box27686_11_gram327 : Tree 12 := .close 17 0x52b6b2a3b573a273b3a9b398b7949873a94087a3a9835273a07375a1a471a371a341
private theorem box27686_11_gram327_checked : box27686_11_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram326_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram327_run (by decide +kernel)

private def box27686_11_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram326_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b2a8b375b265b573ba32b781b7a8b198b265b193b573ba329140b7a8b398b375b265b7839873b5738173ba329740b398b265b794b78397839873b57382735273917390735371b398b79487a375a397839873a2735371a34187a375a1a471a371))).map Grid.toRows)
private def box27686_11_gram328_run0 : Option (Grid 12) := box27686_11_gram328_run0Rows.map Grid.ofRows
private theorem box27686_11_gram328_run0_eq : (box27686_11_gram326_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b2a8b375b265b573ba32b781b7a8b198b265b193b573ba329140b7a8b398b375b265b7839873b5738173ba329740b398b265b794b78397839873b57382735273917390735371b398b79487a375a397839873a2735371a34187a375a1a471a371)) = box27686_11_gram328_run0 := by decide +kernel

private def box27686_11_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram328_run0.bind (run row27686Orientation.signs 19 0x52b6b573b732b2a8b375b265b573ba32b781b7a8b198b265b193b573ba329140b7a8b398b375))).map Grid.toRows)
private def box27686_11_gram328_run32 : Option (Grid 12) := box27686_11_gram328_run32Rows.map Grid.ofRows
private theorem box27686_11_gram328_run32_eq : (box27686_11_gram328_run0.bind (run row27686Orientation.signs 19 0x52b6b573b732b2a8b375b265b573ba32b781b7a8b198b265b193b573ba329140b7a8b398b375)) = box27686_11_gram328_run32 := by decide +kernel

private theorem box27686_11_gram328_run : box27686_11_gram326_right.bind (run row27686Orientation.signs 51 0x52b6b573b732b2a8b375b265b573ba32b781b7a8b198b265b193b573ba329140b7a8b398b375b265b7839873b5738173ba329740b398b265b794b78397839873b57382735273917390735371b398b79487a375a397839873a2735371a34187a375a1a471a371) = box27686_11_gram328_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52b6b573b732b2a8b375b265b573ba32b781b7a8b198b265b193b573ba329140b7a8b398b375b265b7839873b5738173ba329740b398b265b794b78397839873b57382735273917390735371b398b79487a375a397839873a2735371a34187a375a1a471a371 box27686_11_gram328_run0_eq (box27686_11_gram328_run32_eq)

def box27686_11_gram328 : Tree 12 := .close 51 0x52b6b573b732b2a8b375b265b573ba32b781b7a8b198b265b193b573ba329140b7a8b398b375b265b7839873b5738173ba329740b398b265b794b78397839873b57382735273917390735371b398b79487a375a397839873a2735371a34187a375a1a471a371
private theorem box27686_11_gram328_checked : box27686_11_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram326_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram328_run (by decide +kernel)

def box27686_11_gram326 : Tree 12 := .split 22 0xb7839740b3988793987390739840974084a7879384938073987140313270974087a3a471a371437197417031 1 10 (147729214248674) box27686_11_gram327 box27686_11_gram328
private theorem box27686_11_gram326_checked : box27686_11_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram325_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram326_run box27686_11_gram326_left_eq box27686_11_gram326_right_eq box27686_11_gram327_checked box27686_11_gram328_checked

private def box27686_11_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram325_right.bind (run row27686Orientation.signs 32 0xa94063206052537175a38793927352739840974084932173807384715371a051503140313270984087a384938473807350739853954387a175a18571a4715471a3715371437197417031))).map Grid.toRows)
private def box27686_11_gram329_run0 : Option (Grid 12) := box27686_11_gram329_run0Rows.map Grid.ofRows
private theorem box27686_11_gram329_run0_eq : (box27686_11_gram325_right.bind (run row27686Orientation.signs 32 0xa94063206052537175a38793927352739840974084932173807384715371a051503140313270984087a384938473807350739853954387a175a18571a4715471a3715371437197417031)) = box27686_11_gram329_run0 := by decide +kernel

private def box27686_11_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram329_run0.bind (run row27686Orientation.signs 5 0xa94063206052537175a3))).map Grid.toRows)
private def box27686_11_gram329_run32 : Option (Grid 12) := box27686_11_gram329_run32Rows.map Grid.ofRows
private theorem box27686_11_gram329_run32_eq : (box27686_11_gram329_run0.bind (run row27686Orientation.signs 5 0xa94063206052537175a3)) = box27686_11_gram329_run32 := by decide +kernel

private theorem box27686_11_gram329_run : box27686_11_gram325_right.bind (run row27686Orientation.signs 37 0xa94063206052537175a38793927352739840974084932173807384715371a051503140313270984087a384938473807350739853954387a175a18571a4715471a3715371437197417031) = box27686_11_gram329_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa94063206052537175a38793927352739840974084932173807384715371a051503140313270984087a384938473807350739853954387a175a18571a4715471a3715371437197417031 box27686_11_gram329_run0_eq (box27686_11_gram329_run32_eq)

private def box27686_11_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram329_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram329_left : Option (Grid 12) := box27686_11_gram329_leftRows.map Grid.ofRows
private theorem box27686_11_gram329_left_eq : splitChild? row27686Orientation.signs box27686_11_gram329_run32 0 0 1 10 (147729214248674) false = box27686_11_gram329_left := by decide +kernel

private def box27686_11_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram329_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram329_right : Option (Grid 12) := box27686_11_gram329_rightRows.map Grid.ofRows
private theorem box27686_11_gram329_right_eq : splitChild? row27686Orientation.signs box27686_11_gram329_run32 0 0 1 10 (147729214248674) true = box27686_11_gram329_right := by decide +kernel

private def box27686_11_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram329_left.bind (run row27686Orientation.signs 32 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b7839873957382737692a62192a0a94091409610b39861a5b79497a387a392a390a38793a9839873a2739173a653635260525371a341a041974087a390a3a983527375a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram330_run0 : Option (Grid 12) := box27686_11_gram330_run0Rows.map Grid.ofRows
private theorem box27686_11_gram330_run0_eq : (box27686_11_gram329_left.bind (run row27686Orientation.signs 32 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b7839873957382737692a62192a0a94091409610b39861a5b79497a387a392a390a38793a9839873a2739173a653635260525371a341a041974087a390a3a983527375a1a471a371a051)) = box27686_11_gram330_run0 := by decide +kernel

private def box27686_11_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram330_run0.bind (run row27686Orientation.signs 30 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b7839873957382737692))).map Grid.toRows)
private def box27686_11_gram330_run32 : Option (Grid 12) := box27686_11_gram330_run32Rows.map Grid.ofRows
private theorem box27686_11_gram330_run32_eq : (box27686_11_gram330_run0.bind (run row27686Orientation.signs 30 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b7839873957382737692)) = box27686_11_gram330_run32 := by decide +kernel

private theorem box27686_11_gram330_run : box27686_11_gram329_left.bind (run row27686Orientation.signs 62 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b7839873957382737692a62192a0a94091409610b39861a5b79497a387a392a390a38793a9839873a2739173a653635260525371a341a041974087a390a3a983527375a1a471a371a051) = box27686_11_gram330_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b7839873957382737692a62192a0a94091409610b39861a5b79497a387a392a390a38793a9839873a2739173a653635260525371a341a041974087a390a3a983527375a1a471a371a051 box27686_11_gram330_run0_eq (box27686_11_gram330_run32_eq)

def box27686_11_gram330 : Tree 12 := .close 62 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b7839873957382737692a62192a0a94091409610b39861a5b79497a387a392a390a38793a9839873a2739173a653635260525371a341a041974087a390a3a983527375a1a471a371a051
private theorem box27686_11_gram330_checked : box27686_11_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram330_run (by decide +kernel)

private def box27686_11_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram329_right.bind (run row27686Orientation.signs 32 0x9762965276919681926197409140961086b960a996b895b661a5a67590a3b5736072b76276919681a0515031a621862192a0a94086b996b861a5b78398739671a651a621862197409140b39861a590a387939783987382735273917376a25371a0515031a62161a5a67587a375a3a9839573a273a65363525371a341527375a1a471))).map Grid.toRows)
private def box27686_11_gram331_run0 : Option (Grid 12) := box27686_11_gram331_run0Rows.map Grid.ofRows
private theorem box27686_11_gram331_run0_eq : (box27686_11_gram329_right.bind (run row27686Orientation.signs 32 0x9762965276919681926197409140961086b960a996b895b661a5a67590a3b5736072b76276919681a0515031a621862192a0a94086b996b861a5b78398739671a651a621862197409140b39861a590a387939783987382735273917376a25371a0515031a62161a5a67587a375a3a9839573a273a65363525371a341527375a1a471)) = box27686_11_gram331_run0 := by decide +kernel

private def box27686_11_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram331_run0.bind (run row27686Orientation.signs 32 0x9762965276919681926197409140961086b960a996b895b661a5a67590a3b5736072b76276919681a0515031a621862192a0a94086b996b861a5b78398739671a651))).map Grid.toRows)
private def box27686_11_gram331_run32 : Option (Grid 12) := box27686_11_gram331_run32Rows.map Grid.ofRows
private theorem box27686_11_gram331_run32_eq : (box27686_11_gram331_run0.bind (run row27686Orientation.signs 32 0x9762965276919681926197409140961086b960a996b895b661a5a67590a3b5736072b76276919681a0515031a621862192a0a94086b996b861a5b78398739671a651)) = box27686_11_gram331_run32 := by decide +kernel

private def box27686_11_gram331_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram331_run32.bind (run row27686Orientation.signs 1 0x9762))).map Grid.toRows)
private def box27686_11_gram331_run64 : Option (Grid 12) := box27686_11_gram331_run64Rows.map Grid.ofRows
private theorem box27686_11_gram331_run64_eq : (box27686_11_gram331_run32.bind (run row27686Orientation.signs 1 0x9762)) = box27686_11_gram331_run64 := by decide +kernel

private theorem box27686_11_gram331_run : box27686_11_gram329_right.bind (run row27686Orientation.signs 65 0x9762965276919681926197409140961086b960a996b895b661a5a67590a3b5736072b76276919681a0515031a621862192a0a94086b996b861a5b78398739671a651a621862197409140b39861a590a387939783987382735273917376a25371a0515031a62161a5a67587a375a3a9839573a273a65363525371a341527375a1a471) = box27686_11_gram331_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x9762965276919681926197409140961086b960a996b895b661a5a67590a3b5736072b76276919681a0515031a621862192a0a94086b996b861a5b78398739671a651a621862197409140b39861a590a387939783987382735273917376a25371a0515031a62161a5a67587a375a3a9839573a273a65363525371a341527375a1a471 box27686_11_gram331_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x9762965276919681926197409140961086b960a996b895b661a5a67590a3b5736072b76276919681a0515031a621862192a0a94086b996b861a5b78398739671a651 box27686_11_gram331_run32_eq (box27686_11_gram331_run64_eq))

def box27686_11_gram331 : Tree 12 := .close 65 0x9762965276919681926197409140961086b960a996b895b661a5a67590a3b5736072b76276919681a0515031a621862192a0a94086b996b861a5b78398739671a651a621862197409140b39861a590a387939783987382735273917376a25371a0515031a62161a5a67587a375a3a9839573a273a65363525371a341527375a1a471
private theorem box27686_11_gram331_checked : box27686_11_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram331_run (by decide +kernel)

def box27686_11_gram329 : Tree 12 := .split 37 0xa94063206052537175a38793927352739840974084932173807384715371a051503140313270984087a384938473807350739853954387a175a18571a4715471a3715371437197417031 1 10 (147729214248674) box27686_11_gram330 box27686_11_gram331
private theorem box27686_11_gram329_checked : box27686_11_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram325_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram329_run box27686_11_gram329_left_eq box27686_11_gram329_right_eq box27686_11_gram330_checked box27686_11_gram331_checked

def box27686_11_gram325 : Tree 12 := .split 4 0x403187a375a3a371 1 7 (-101108986783526) box27686_11_gram326 box27686_11_gram329
private theorem box27686_11_gram325_checked : box27686_11_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram324_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram325_run box27686_11_gram325_left_eq box27686_11_gram325_right_eq box27686_11_gram326_checked box27686_11_gram329_checked

private theorem box27686_11_gram332_run : box27686_11_gram324_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram324_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram324_right

private def box27686_11_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram324_right 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram332_left : Option (Grid 12) := box27686_11_gram332_leftRows.map Grid.ofRows
private theorem box27686_11_gram332_left_eq : splitChild? row27686Orientation.signs box27686_11_gram324_right 0 0 1 7 (-101108986783526) false = box27686_11_gram332_left := by decide +kernel

private def box27686_11_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram324_right 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram332_right : Option (Grid 12) := box27686_11_gram332_rightRows.map Grid.ofRows
private theorem box27686_11_gram332_right_eq : splitChild? row27686Orientation.signs box27686_11_gram324_right 0 0 1 7 (-101108986783526) true = box27686_11_gram332_right := by decide +kernel

private def box27686_11_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram332_left.bind (run row27686Orientation.signs 19 0x8493a940984084a787938493a0738073507398714031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_11_gram333_run0 : Option (Grid 12) := box27686_11_gram333_run0Rows.map Grid.ofRows
private theorem box27686_11_gram333_run0_eq : (box27686_11_gram332_left.bind (run row27686Orientation.signs 19 0x8493a940984084a787938493a0738073507398714031974087a39143a471a371437197417031)) = box27686_11_gram333_run0 := by decide +kernel

private theorem box27686_11_gram333_run : box27686_11_gram332_left.bind (run row27686Orientation.signs 19 0x8493a940984084a787938493a0738073507398714031974087a39143a471a371437197417031) = box27686_11_gram333_run0 :=
  box27686_11_gram333_run0_eq

private def box27686_11_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram333_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram333_left : Option (Grid 12) := box27686_11_gram333_leftRows.map Grid.ofRows
private theorem box27686_11_gram333_left_eq : splitChild? row27686Orientation.signs box27686_11_gram333_run0 0 0 1 10 (147729214248674) false = box27686_11_gram333_left := by decide +kernel

private def box27686_11_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram333_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram333_right : Option (Grid 12) := box27686_11_gram333_rightRows.map Grid.ofRows
private theorem box27686_11_gram333_right_eq : splitChild? row27686Orientation.signs box27686_11_gram333_run0 0 0 1 10 (147729214248674) true = box27686_11_gram333_right := by decide +kernel

private def box27686_11_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram333_left.bind (run row27686Orientation.signs 14 0x40a880a4a094a9838073a341a49087a390a3a983a471a371a051a341))).map Grid.toRows)
private def box27686_11_gram334_run0 : Option (Grid 12) := box27686_11_gram334_run0Rows.map Grid.ofRows
private theorem box27686_11_gram334_run0_eq : (box27686_11_gram333_left.bind (run row27686Orientation.signs 14 0x40a880a4a094a9838073a341a49087a390a3a983a471a371a051a341)) = box27686_11_gram334_run0 := by decide +kernel

private theorem box27686_11_gram334_run : box27686_11_gram333_left.bind (run row27686Orientation.signs 14 0x40a880a4a094a9838073a341a49087a390a3a983a471a371a051a341) = box27686_11_gram334_run0 :=
  box27686_11_gram334_run0_eq

def box27686_11_gram334 : Tree 12 := .close 14 0x40a880a4a094a9838073a341a49087a390a3a983a471a371a051a341
private theorem box27686_11_gram334_checked : box27686_11_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram333_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram334_run (by decide +kernel)

private def box27686_11_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram333_right.bind (run row27686Orientation.signs 18 0xb783a940b39887939873974090739740b79497839873a051503187a35371a34175a1a471))).map Grid.toRows)
private def box27686_11_gram335_run0 : Option (Grid 12) := box27686_11_gram335_run0Rows.map Grid.ofRows
private theorem box27686_11_gram335_run0_eq : (box27686_11_gram333_right.bind (run row27686Orientation.signs 18 0xb783a940b39887939873974090739740b79497839873a051503187a35371a34175a1a471)) = box27686_11_gram335_run0 := by decide +kernel

private theorem box27686_11_gram335_run : box27686_11_gram333_right.bind (run row27686Orientation.signs 18 0xb783a940b39887939873974090739740b79497839873a051503187a35371a34175a1a471) = box27686_11_gram335_run0 :=
  box27686_11_gram335_run0_eq

private def box27686_11_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram335_run0 0 0 3 7 (7875673271303) false).map Grid.toRows)
private def box27686_11_gram335_left : Option (Grid 12) := box27686_11_gram335_leftRows.map Grid.ofRows
private theorem box27686_11_gram335_left_eq : splitChild? row27686Orientation.signs box27686_11_gram335_run0 0 0 3 7 (7875673271303) false = box27686_11_gram335_left := by decide +kernel

private def box27686_11_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram335_run0 0 0 3 7 (7875673271303) true).map Grid.toRows)
private def box27686_11_gram335_right : Option (Grid 12) := box27686_11_gram335_rightRows.map Grid.ofRows
private theorem box27686_11_gram335_right_eq : splitChild? row27686Orientation.signs box27686_11_gram335_run0 0 0 3 7 (7875673271303) true = box27686_11_gram335_right := by decide +kernel

private def box27686_11_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram335_left.bind (run row27686Orientation.signs 32 0x75b3b7a3ba73b573b763b5626352763263b9b3a9b39852b6b375b265b794b2a3a983b78397839873b573a27352737653b79296726372ba32a34192a03270a9409740b398b375b265b79497a387a392a38793a983b7839873b573a2739273527390737653a371437170313270))).map Grid.toRows)
private def box27686_11_gram336_run0 : Option (Grid 12) := box27686_11_gram336_run0Rows.map Grid.ofRows
private theorem box27686_11_gram336_run0_eq : (box27686_11_gram335_left.bind (run row27686Orientation.signs 32 0x75b3b7a3ba73b573b763b5626352763263b9b3a9b39852b6b375b265b794b2a3a983b78397839873b573a27352737653b79296726372ba32a34192a03270a9409740b398b375b265b79497a387a392a38793a983b7839873b573a2739273527390737653a371437170313270)) = box27686_11_gram336_run0 := by decide +kernel

private def box27686_11_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram336_run0.bind (run row27686Orientation.signs 22 0x75b3b7a3ba73b573b763b5626352763263b9b3a9b39852b6b375b265b794b2a3a983b78397839873b573a273))).map Grid.toRows)
private def box27686_11_gram336_run32 : Option (Grid 12) := box27686_11_gram336_run32Rows.map Grid.ofRows
private theorem box27686_11_gram336_run32_eq : (box27686_11_gram336_run0.bind (run row27686Orientation.signs 22 0x75b3b7a3ba73b573b763b5626352763263b9b3a9b39852b6b375b265b794b2a3a983b78397839873b573a273)) = box27686_11_gram336_run32 := by decide +kernel

private theorem box27686_11_gram336_run : box27686_11_gram335_left.bind (run row27686Orientation.signs 54 0x75b3b7a3ba73b573b763b5626352763263b9b3a9b39852b6b375b265b794b2a3a983b78397839873b573a27352737653b79296726372ba32a34192a03270a9409740b398b375b265b79497a387a392a38793a983b7839873b573a2739273527390737653a371437170313270) = box27686_11_gram336_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x75b3b7a3ba73b573b763b5626352763263b9b3a9b39852b6b375b265b794b2a3a983b78397839873b573a27352737653b79296726372ba32a34192a03270a9409740b398b375b265b79497a387a392a38793a983b7839873b573a2739273527390737653a371437170313270 box27686_11_gram336_run0_eq (box27686_11_gram336_run32_eq)

def box27686_11_gram336 : Tree 12 := .close 54 0x75b3b7a3ba73b573b763b5626352763263b9b3a9b39852b6b375b265b794b2a3a983b78397839873b573a27352737653b79296726372ba32a34192a03270a9409740b398b375b265b79497a387a392a38793a983b7839873b573a2739273527390737653a371437170313270
private theorem box27686_11_gram336_checked : box27686_11_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram336_run (by decide +kernel)

private def box27686_11_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram335_right.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a27352733270b3a9b398a9839873a371))).map Grid.toRows)
private def box27686_11_gram337_run0 : Option (Grid 12) := box27686_11_gram337_run0Rows.map Grid.ofRows
private theorem box27686_11_gram337_run0_eq : (box27686_11_gram335_right.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a27352733270b3a9b398a9839873a371)) = box27686_11_gram337_run0 := by decide +kernel

private theorem box27686_11_gram337_run : box27686_11_gram335_right.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a27352733270b3a9b398a9839873a371) = box27686_11_gram337_run0 :=
  box27686_11_gram337_run0_eq

def box27686_11_gram337 : Tree 12 := .close 11 0x52b6b2a3b573a27352733270b3a9b398a9839873a371
private theorem box27686_11_gram337_checked : box27686_11_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram335_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram337_run (by decide +kernel)

def box27686_11_gram335 : Tree 12 := .split 18 0xb783a940b39887939873974090739740b79497839873a051503187a35371a34175a1a471 3 7 (7875673271303) box27686_11_gram336 box27686_11_gram337
private theorem box27686_11_gram335_checked : box27686_11_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram333_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram335_run box27686_11_gram335_left_eq box27686_11_gram335_right_eq box27686_11_gram336_checked box27686_11_gram337_checked

def box27686_11_gram333 : Tree 12 := .split 19 0x8493a940984084a787938493a0738073507398714031974087a39143a471a371437197417031 1 10 (147729214248674) box27686_11_gram334 box27686_11_gram335
private theorem box27686_11_gram333_checked : box27686_11_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram332_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram333_run box27686_11_gram333_left_eq box27686_11_gram333_right_eq box27686_11_gram334_checked box27686_11_gram335_checked

private def box27686_11_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram332_right.bind (run row27686Orientation.signs 21 0xb783879398408471a9408793849380739871974087a32173a073403132709143a471a371437197417031))).map Grid.toRows)
private def box27686_11_gram338_run0 : Option (Grid 12) := box27686_11_gram338_run0Rows.map Grid.ofRows
private theorem box27686_11_gram338_run0_eq : (box27686_11_gram332_right.bind (run row27686Orientation.signs 21 0xb783879398408471a9408793849380739871974087a32173a073403132709143a471a371437197417031)) = box27686_11_gram338_run0 := by decide +kernel

private theorem box27686_11_gram338_run : box27686_11_gram332_right.bind (run row27686Orientation.signs 21 0xb783879398408471a9408793849380739871974087a32173a073403132709143a471a371437197417031) = box27686_11_gram338_run0 :=
  box27686_11_gram338_run0_eq

private def box27686_11_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram338_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram338_left : Option (Grid 12) := box27686_11_gram338_leftRows.map Grid.ofRows
private theorem box27686_11_gram338_left_eq : splitChild? row27686Orientation.signs box27686_11_gram338_run0 0 0 1 10 (147729214248674) false = box27686_11_gram338_left := by decide +kernel

private def box27686_11_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram338_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram338_right : Option (Grid 12) := box27686_11_gram338_rightRows.map Grid.ofRows
private theorem box27686_11_gram338_right_eq : splitChild? row27686Orientation.signs box27686_11_gram338_run0 0 0 1 10 (147729214248674) true = box27686_11_gram338_right := by decide +kernel

private def box27686_11_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram338_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b3a9b398b79497a3a9839873a27352735371a341a94087a390a3a983a07375a1a471a371a341))).map Grid.toRows)
private def box27686_11_gram339_run0 : Option (Grid 12) := box27686_11_gram339_run0Rows.map Grid.ofRows
private theorem box27686_11_gram339_run0_eq : (box27686_11_gram338_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b3a9b398b79497a3a9839873a27352735371a341a94087a390a3a983a07375a1a471a371a341)) = box27686_11_gram339_run0 := by decide +kernel

private theorem box27686_11_gram339_run : box27686_11_gram338_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b3a9b398b79497a3a9839873a27352735371a341a94087a390a3a983a07375a1a471a371a341) = box27686_11_gram339_run0 :=
  box27686_11_gram339_run0_eq

def box27686_11_gram339 : Tree 12 := .close 22 0x52b6b2a3b573b3a9b398b79497a3a9839873a27352735371a341a94087a390a3a983a07375a1a471a371a341
private theorem box27686_11_gram339_checked : box27686_11_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram338_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram339_run (by decide +kernel)

private def box27686_11_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram338_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621632186b996b861a576a29671a621862161a576a2a621632061a597839873827360525031a62161a587a3a273527350735371a341a62161a5a675a27375a1a471a341))).map Grid.toRows)
private def box27686_11_gram340_run0 : Option (Grid 12) := box27686_11_gram340_run0Rows.map Grid.ofRows
private theorem box27686_11_gram340_run0_eq : (box27686_11_gram338_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621632186b996b861a576a29671a621862161a576a2a621632061a597839873827360525031a62161a587a3a273527350735371a341a62161a5a675a27375a1a471a341)) = box27686_11_gram340_run0 := by decide +kernel

private def box27686_11_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram340_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967186216321))).map Grid.toRows)
private def box27686_11_gram340_run32 : Option (Grid 12) := box27686_11_gram340_run32Rows.map Grid.ofRows
private theorem box27686_11_gram340_run32_eq : (box27686_11_gram340_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967186216321)) = box27686_11_gram340_run32 := by decide +kernel

private theorem box27686_11_gram340_run : box27686_11_gram338_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696718621632186b996b861a576a29671a621862161a576a2a621632061a597839873827360525031a62161a587a3a273527350735371a341a62161a5a675a27375a1a471a341) = box27686_11_gram340_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696718621632186b996b861a576a29671a621862161a576a2a621632061a597839873827360525031a62161a587a3a273527350735371a341a62161a5a675a27375a1a471a341 box27686_11_gram340_run0_eq (box27686_11_gram340_run32_eq)

def box27686_11_gram340 : Tree 12 := .close 39 0x63b996b8b39898b696718621632186b996b861a576a29671a621862161a576a2a621632061a597839873827360525031a62161a587a3a273527350735371a341a62161a5a675a27375a1a471a341
private theorem box27686_11_gram340_checked : box27686_11_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram340_run (by decide +kernel)

def box27686_11_gram338 : Tree 12 := .split 21 0xb783879398408471a9408793849380739871974087a32173a073403132709143a471a371437197417031 1 10 (147729214248674) box27686_11_gram339 box27686_11_gram340
private theorem box27686_11_gram338_checked : box27686_11_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram338_run box27686_11_gram338_left_eq box27686_11_gram338_right_eq box27686_11_gram339_checked box27686_11_gram340_checked

def box27686_11_gram332 : Tree 12 := .split 0 0x0 1 7 (-101108986783526) box27686_11_gram333 box27686_11_gram338
private theorem box27686_11_gram332_checked : box27686_11_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram324_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram332_run box27686_11_gram332_left_eq box27686_11_gram332_right_eq box27686_11_gram333_checked box27686_11_gram338_checked

def box27686_11_gram324 : Tree 12 := .split 0 0x0 3 7 (1871769474066) box27686_11_gram325 box27686_11_gram332
private theorem box27686_11_gram324_checked : box27686_11_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram316_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram324_run box27686_11_gram324_left_eq box27686_11_gram324_right_eq box27686_11_gram325_checked box27686_11_gram332_checked

def box27686_11_gram316 : Tree 12 := .split 4 0xa941954191434371 1 10 (136074157382387) box27686_11_gram317 box27686_11_gram324
theorem box27686_11_gram316_checked : box27686_11_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram315_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram316_run box27686_11_gram316_left_eq box27686_11_gram316_right_eq box27686_11_gram317_checked box27686_11_gram324_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
