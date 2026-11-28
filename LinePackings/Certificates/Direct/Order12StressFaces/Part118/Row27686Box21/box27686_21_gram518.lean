module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram502_right.bind (run row27686Orientation.signs 3 0x507343717031))).map Grid.toRows)
private def box27686_21_gram518_run0 : Option (Grid 12) := box27686_21_gram518_run0Rows.map Grid.ofRows
private theorem box27686_21_gram518_run0_eq : (box27686_21_gram502_right.bind (run row27686Orientation.signs 3 0x507343717031)) = box27686_21_gram518_run0 := by decide +kernel

private theorem box27686_21_gram518_run : box27686_21_gram502_right.bind (run row27686Orientation.signs 3 0x507343717031) = box27686_21_gram518_run0 :=
  box27686_21_gram518_run0_eq

private def box27686_21_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram518_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram518_left : Option (Grid 12) := box27686_21_gram518_leftRows.map Grid.ofRows
private theorem box27686_21_gram518_left_eq : splitChild? row27686Orientation.signs box27686_21_gram518_run0 0 0 1 10 (150695091889019) false = box27686_21_gram518_left := by decide +kernel

private def box27686_21_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram518_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram518_right : Option (Grid 12) := box27686_21_gram518_rightRows.map Grid.ofRows
private theorem box27686_21_gram518_right_eq : splitChild? row27686Orientation.signs box27686_21_gram518_run0 0 0 1 10 (150695091889019) true = box27686_21_gram518_right := by decide +kernel

private def box27686_21_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram518_left.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051))).map Grid.toRows)
private def box27686_21_gram519_run0 : Option (Grid 12) := box27686_21_gram519_run0Rows.map Grid.ofRows
private theorem box27686_21_gram519_run0_eq : (box27686_21_gram518_left.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051)) = box27686_21_gram519_run0 := by decide +kernel

private theorem box27686_21_gram519_run : box27686_21_gram518_left.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051) = box27686_21_gram519_run0 :=
  box27686_21_gram519_run0_eq

private def box27686_21_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram519_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram519_left : Option (Grid 12) := box27686_21_gram519_leftRows.map Grid.ofRows
private theorem box27686_21_gram519_left_eq : splitChild? row27686Orientation.signs box27686_21_gram519_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram519_left := by decide +kernel

private def box27686_21_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram519_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram519_right : Option (Grid 12) := box27686_21_gram519_rightRows.map Grid.ofRows
private theorem box27686_21_gram519_right_eq : splitChild? row27686Orientation.signs box27686_21_gram519_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram519_right := by decide +kernel

private def box27686_21_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram519_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573ba81b3a9b7a8b1988793b1938193ba83b78398739173a9409740b3a9b39897a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a341503140313270a9409810a0738073914375a1a471537143717031))).map Grid.toRows)
private def box27686_21_gram520_run0 : Option (Grid 12) := box27686_21_gram520_run0Rows.map Grid.ofRows
private theorem box27686_21_gram520_run0_eq : (box27686_21_gram519_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573ba81b3a9b7a8b1988793b1938193ba83b78398739173a9409740b3a9b39897a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a341503140313270a9409810a0738073914375a1a471537143717031)) = box27686_21_gram520_run0 := by decide +kernel

private def box27686_21_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram520_run0.bind (run row27686Orientation.signs 21 0x52b6b265b2a3b573ba81b3a9b7a8b1988793b1938193ba83b78398739173a9409740b3a9b39897a390a3))).map Grid.toRows)
private def box27686_21_gram520_run32 : Option (Grid 12) := box27686_21_gram520_run32Rows.map Grid.ofRows
private theorem box27686_21_gram520_run32_eq : (box27686_21_gram520_run0.bind (run row27686Orientation.signs 21 0x52b6b265b2a3b573ba81b3a9b7a8b1988793b1938193ba83b78398739173a9409740b3a9b39897a390a3)) = box27686_21_gram520_run32 := by decide +kernel

private theorem box27686_21_gram520_run : box27686_21_gram519_left.bind (run row27686Orientation.signs 53 0x52b6b265b2a3b573ba81b3a9b7a8b1988793b1938193ba83b78398739173a9409740b3a9b39897a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a341503140313270a9409810a0738073914375a1a471537143717031) = box27686_21_gram520_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b265b2a3b573ba81b3a9b7a8b1988793b1938193ba83b78398739173a9409740b3a9b39897a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a341503140313270a9409810a0738073914375a1a471537143717031 box27686_21_gram520_run0_eq (box27686_21_gram520_run32_eq)

def box27686_21_gram520 : Tree 12 := .close 53 0x52b6b265b2a3b573ba81b3a9b7a8b1988793b1938193ba83b78398739173a9409740b3a9b39897a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a341503140313270a9409810a0738073914375a1a471537143717031
private theorem box27686_21_gram520_checked : box27686_21_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram519_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram520_run (by decide +kernel)

private def box27686_21_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram519_right.bind (run row27686Orientation.signs 15 0xa940984084938471a341a0414031981084a78073914387a175a1a4714371))).map Grid.toRows)
private def box27686_21_gram521_run0 : Option (Grid 12) := box27686_21_gram521_run0Rows.map Grid.ofRows
private theorem box27686_21_gram521_run0_eq : (box27686_21_gram519_right.bind (run row27686Orientation.signs 15 0xa940984084938471a341a0414031981084a78073914387a175a1a4714371)) = box27686_21_gram521_run0 := by decide +kernel

private theorem box27686_21_gram521_run : box27686_21_gram519_right.bind (run row27686Orientation.signs 15 0xa940984084938471a341a0414031981084a78073914387a175a1a4714371) = box27686_21_gram521_run0 :=
  box27686_21_gram521_run0_eq

private def box27686_21_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram521_run0 0 0 3 7 (12071748093761) false).map Grid.toRows)
private def box27686_21_gram521_left : Option (Grid 12) := box27686_21_gram521_leftRows.map Grid.ofRows
private theorem box27686_21_gram521_left_eq : splitChild? row27686Orientation.signs box27686_21_gram521_run0 0 0 3 7 (12071748093761) false = box27686_21_gram521_left := by decide +kernel

private def box27686_21_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram521_run0 0 0 3 7 (12071748093761) true).map Grid.toRows)
private def box27686_21_gram521_right : Option (Grid 12) := box27686_21_gram521_rightRows.map Grid.ofRows
private theorem box27686_21_gram521_right_eq : splitChild? row27686Orientation.signs box27686_21_gram521_run0 0 0 3 7 (12071748093761) true = box27686_21_gram521_right := by decide +kernel

private def box27686_21_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram521_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6757691967186217621632186b996b861a576929671a621862161a5a62161a58173a62187939873827391737692615292a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270974097a387a3a371537143717031))).map Grid.toRows)
private def box27686_21_gram522_run0 : Option (Grid 12) := box27686_21_gram522_run0Rows.map Grid.ofRows
private theorem box27686_21_gram522_run0_eq : (box27686_21_gram521_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6757691967186217621632186b996b861a576929671a621862161a5a62161a58173a62187939873827391737692615292a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270974097a387a3a371537143717031)) = box27686_21_gram522_run0 := by decide +kernel

private def box27686_21_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram522_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a6757691967186217621632186b996b861a576929671a621862161a5a62161a58173a621))).map Grid.toRows)
private def box27686_21_gram522_run32 : Option (Grid 12) := box27686_21_gram522_run32Rows.map Grid.ofRows
private theorem box27686_21_gram522_run32_eq : (box27686_21_gram522_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a6757691967186217621632186b996b861a576929671a621862161a5a62161a58173a621)) = box27686_21_gram522_run32 := by decide +kernel

private theorem box27686_21_gram522_run : box27686_21_gram521_left.bind (run row27686Orientation.signs 53 0x63a996b898b6a6757691967186217621632186b996b861a576929671a621862161a5a62161a58173a62187939873827391737692615292a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270974097a387a3a371537143717031) = box27686_21_gram522_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63a996b898b6a6757691967186217621632186b996b861a576929671a621862161a5a62161a58173a62187939873827391737692615292a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270974097a387a3a371537143717031 box27686_21_gram522_run0_eq (box27686_21_gram522_run32_eq)

def box27686_21_gram522 : Tree 12 := .close 53 0x63a996b898b6a6757691967186217621632186b996b861a576929671a621862161a5a62161a58173a62187939873827391737692615292a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270974097a387a3a371537143717031
private theorem box27686_21_gram522_checked : box27686_21_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram521_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram522_run (by decide +kernel)

private def box27686_21_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram521_right.bind (run row27686Orientation.signs 32 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5b573b173ba92b792a621b7a8b2a861a5b375b265b193b573ba92b792ba32a62161a5b375b265b57382738173b792a62161a5b2658793b5739173a62192a0a940b398b783987361529740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974097a387a390a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_21_gram523_run0 : Option (Grid 12) := box27686_21_gram523_run0Rows.map Grid.ofRows
private theorem box27686_21_gram523_run0_eq : (box27686_21_gram521_right.bind (run row27686Orientation.signs 32 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5b573b173ba92b792a621b7a8b2a861a5b375b265b193b573ba92b792ba32a62161a5b375b265b57382738173b792a62161a5b2658793b5739173a62192a0a940b398b783987361529740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974097a387a390a3a983a073a371537143717031)) = box27686_21_gram523_run0 := by decide +kernel

private def box27686_21_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram523_run0.bind (run row27686Orientation.signs 32 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5b573b173ba92b792a621b7a8b2a861a5b375b265b193b573ba92b792ba32a62161a5b375b265b57382738173b792a62161a5b2658793b5739173a62192a0a940))).map Grid.toRows)
private def box27686_21_gram523_run32 : Option (Grid 12) := box27686_21_gram523_run32Rows.map Grid.ofRows
private theorem box27686_21_gram523_run32_eq : (box27686_21_gram523_run0.bind (run row27686Orientation.signs 32 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5b573b173ba92b792a621b7a8b2a861a5b375b265b193b573ba92b792ba32a62161a5b375b265b57382738173b792a62161a5b2658793b5739173a62192a0a940)) = box27686_21_gram523_run32 := by decide +kernel

private def box27686_21_gram523_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram523_run32.bind (run row27686Orientation.signs 12 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5))).map Grid.toRows)
private def box27686_21_gram523_run64 : Option (Grid 12) := box27686_21_gram523_run64Rows.map Grid.ofRows
private theorem box27686_21_gram523_run64_eq : (box27686_21_gram523_run32.bind (run row27686Orientation.signs 12 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5)) = box27686_21_gram523_run64 := by decide +kernel

private theorem box27686_21_gram523_run : box27686_21_gram521_right.bind (run row27686Orientation.signs 76 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5b573b173ba92b792a621b7a8b2a861a5b375b265b193b573ba92b792ba32a62161a5b375b265b57382738173b792a62161a5b2658793b5739173a62192a0a940b398b783987361529740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974097a387a390a3a983a073a371537143717031) = box27686_21_gram523_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5b573b173ba92b792a621b7a8b2a861a5b375b265b193b573ba92b792ba32a62161a5b375b265b57382738173b792a62161a5b2658793b5739173a62192a0a940b398b783987361529740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974097a387a390a3a983a073a371537143717031 box27686_21_gram523_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5b573b173ba92b792a621b7a8b2a861a5b375b265b193b573ba92b792ba32a62161a5b375b265b57382738173b792a62161a5b2658793b5739173a62192a0a940 box27686_21_gram523_run32_eq (box27686_21_gram523_run64_eq))

def box27686_21_gram523 : Tree 12 := .close 76 0x52b6b573b3a2b562b732b261b7a8b2a8b19852b6b1a561a5b573b173ba92b792a621b7a8b2a861a5b375b265b193b573ba92b792ba32a62161a5b375b265b57382738173b792a62161a5b2658793b5739173a62192a0a940b398b783987361529740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974097a387a390a3a983a073a371537143717031
private theorem box27686_21_gram523_checked : box27686_21_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram521_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram523_run (by decide +kernel)

def box27686_21_gram521 : Tree 12 := .split 15 0xa940984084938471a341a0414031981084a78073914387a175a1a4714371 3 7 (12071748093761) box27686_21_gram522 box27686_21_gram523
private theorem box27686_21_gram521_checked : box27686_21_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram519_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram521_run box27686_21_gram521_left_eq box27686_21_gram521_right_eq box27686_21_gram522_checked box27686_21_gram523_checked

def box27686_21_gram519 : Tree 12 := .split 5 0x87a3a34175a1a471a051 1 7 (-104969822908417) box27686_21_gram520 box27686_21_gram521
private theorem box27686_21_gram519_checked : box27686_21_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram518_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram519_run box27686_21_gram519_left_eq box27686_21_gram519_right_eq box27686_21_gram520_checked box27686_21_gram521_checked

private def box27686_21_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram518_right.bind (run row27686Orientation.signs 11 0x98a397a3a341a94084a787a387a175a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram524_run0 : Option (Grid 12) := box27686_21_gram524_run0Rows.map Grid.ofRows
private theorem box27686_21_gram524_run0_eq : (box27686_21_gram518_right.bind (run row27686Orientation.signs 11 0x98a397a3a341a94084a787a387a175a1a471a051a341)) = box27686_21_gram524_run0 := by decide +kernel

private theorem box27686_21_gram524_run : box27686_21_gram518_right.bind (run row27686Orientation.signs 11 0x98a397a3a341a94084a787a387a175a1a471a051a341) = box27686_21_gram524_run0 :=
  box27686_21_gram524_run0_eq

private def box27686_21_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram524_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram524_left : Option (Grid 12) := box27686_21_gram524_leftRows.map Grid.ofRows
private theorem box27686_21_gram524_left_eq : splitChild? row27686Orientation.signs box27686_21_gram524_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram524_left := by decide +kernel

private def box27686_21_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram524_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram524_right : Option (Grid 12) := box27686_21_gram524_rightRows.map Grid.ofRows
private theorem box27686_21_gram524_right_eq : splitChild? row27686Orientation.signs box27686_21_gram524_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram524_right := by decide +kernel

private def box27686_21_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram524_left.bind (run row27686Orientation.signs 13 0x974087a3a341403198408493807375a1a4718471537143717031))).map Grid.toRows)
private def box27686_21_gram525_run0 : Option (Grid 12) := box27686_21_gram525_run0Rows.map Grid.ofRows
private theorem box27686_21_gram525_run0_eq : (box27686_21_gram524_left.bind (run row27686Orientation.signs 13 0x974087a3a341403198408493807375a1a4718471537143717031)) = box27686_21_gram525_run0 := by decide +kernel

private theorem box27686_21_gram525_run : box27686_21_gram524_left.bind (run row27686Orientation.signs 13 0x974087a3a341403198408493807375a1a4718471537143717031) = box27686_21_gram525_run0 :=
  box27686_21_gram525_run0_eq

private def box27686_21_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram525_run0 0 0 3 7 (12071748093761) false).map Grid.toRows)
private def box27686_21_gram525_left : Option (Grid 12) := box27686_21_gram525_leftRows.map Grid.ofRows
private theorem box27686_21_gram525_left_eq : splitChild? row27686Orientation.signs box27686_21_gram525_run0 0 0 3 7 (12071748093761) false = box27686_21_gram525_left := by decide +kernel

private def box27686_21_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram525_run0 0 0 3 7 (12071748093761) true).map Grid.toRows)
private def box27686_21_gram525_right : Option (Grid 12) := box27686_21_gram525_rightRows.map Grid.ofRows
private theorem box27686_21_gram525_right_eq : splitChild? row27686Orientation.signs box27686_21_gram525_run0 0 0 3 7 (12071748093761) true = box27686_21_gram525_right := by decide +kernel

private def box27686_21_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram525_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573ba81b781a940b7a8b398b1988793b193ba839873a2738273527391738173a0739073a341403132709740b39887a375a387939873907343717031))).map Grid.toRows)
private def box27686_21_gram526_run0 : Option (Grid 12) := box27686_21_gram526_run0Rows.map Grid.ofRows
private theorem box27686_21_gram526_run0_eq : (box27686_21_gram525_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573ba81b781a940b7a8b398b1988793b193ba839873a2738273527391738173a0739073a341403132709740b39887a375a387939873907343717031)) = box27686_21_gram526_run0 := by decide +kernel

private def box27686_21_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram526_run0.bind (run row27686Orientation.signs 8 0xb253b562b352b532b3a9a9b8b2a852b6))).map Grid.toRows)
private def box27686_21_gram526_run32 : Option (Grid 12) := box27686_21_gram526_run32Rows.map Grid.ofRows
private theorem box27686_21_gram526_run32_eq : (box27686_21_gram526_run0.bind (run row27686Orientation.signs 8 0xb253b562b352b532b3a9a9b8b2a852b6)) = box27686_21_gram526_run32 := by decide +kernel

private theorem box27686_21_gram526_run : box27686_21_gram525_left.bind (run row27686Orientation.signs 40 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573ba81b781a940b7a8b398b1988793b193ba839873a2738273527391738173a0739073a341403132709740b39887a375a387939873907343717031) = box27686_21_gram526_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573ba81b781a940b7a8b398b1988793b193ba839873a2738273527391738173a0739073a341403132709740b39887a375a387939873907343717031 box27686_21_gram526_run0_eq (box27686_21_gram526_run32_eq)

def box27686_21_gram526 : Tree 12 := .close 40 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b573ba81b781a940b7a8b398b1988793b193ba839873a2738273527391738173a0739073a341403132709740b39887a375a387939873907343717031
private theorem box27686_21_gram526_checked : box27686_21_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram525_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram526_run (by decide +kernel)

private def box27686_21_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram525_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b7a8b398b375b265b783ba739873b57352739740b7a8b39887a38793ba83b7839873a2739073a341403132709740b39887a3879398739073537143717031))).map Grid.toRows)
private def box27686_21_gram527_run0 : Option (Grid 12) := box27686_21_gram527_run0Rows.map Grid.ofRows
private theorem box27686_21_gram527_run0_eq : (box27686_21_gram525_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b7a8b398b375b265b783ba739873b57352739740b7a8b39887a38793ba83b7839873a2739073a341403132709740b39887a3879398739073537143717031)) = box27686_21_gram527_run0 := by decide +kernel

private def box27686_21_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram527_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba32))).map Grid.toRows)
private def box27686_21_gram527_run32 : Option (Grid 12) := box27686_21_gram527_run32Rows.map Grid.ofRows
private theorem box27686_21_gram527_run32_eq : (box27686_21_gram527_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba32)) = box27686_21_gram527_run32 := by decide +kernel

private theorem box27686_21_gram527_run : box27686_21_gram525_right.bind (run row27686Orientation.signs 36 0x52b6b2a3b573ba32b732b7a8b398b375b265b783ba739873b57352739740b7a8b39887a38793ba83b7839873a2739073a341403132709740b39887a3879398739073537143717031) = box27686_21_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b2a3b573ba32b732b7a8b398b375b265b783ba739873b57352739740b7a8b39887a38793ba83b7839873a2739073a341403132709740b39887a3879398739073537143717031 box27686_21_gram527_run0_eq (box27686_21_gram527_run32_eq)

def box27686_21_gram527 : Tree 12 := .close 36 0x52b6b2a3b573ba32b732b7a8b398b375b265b783ba739873b57352739740b7a8b39887a38793ba83b7839873a2739073a341403132709740b39887a3879398739073537143717031
private theorem box27686_21_gram527_checked : box27686_21_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram525_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram527_run (by decide +kernel)

def box27686_21_gram525 : Tree 12 := .split 13 0x974087a3a341403198408493807375a1a4718471537143717031 3 7 (12071748093761) box27686_21_gram526 box27686_21_gram527
private theorem box27686_21_gram525_checked : box27686_21_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram524_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram525_run box27686_21_gram525_left_eq box27686_21_gram525_right_eq box27686_21_gram526_checked box27686_21_gram527_checked

private def box27686_21_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram524_right.bind (run row27686Orientation.signs 27 0xa940974090a3a94090a3a05150315371a3414031a940984061a5a67575a38493a073807387a175a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram528_run0 : Option (Grid 12) := box27686_21_gram528_run0Rows.map Grid.ofRows
private theorem box27686_21_gram528_run0_eq : (box27686_21_gram524_right.bind (run row27686Orientation.signs 27 0xa940974090a3a94090a3a05150315371a3414031a940984061a5a67575a38493a073807387a175a1a4718471a3716371537143717031)) = box27686_21_gram528_run0 := by decide +kernel

private theorem box27686_21_gram528_run : box27686_21_gram524_right.bind (run row27686Orientation.signs 27 0xa940974090a3a94090a3a05150315371a3414031a940984061a5a67575a38493a073807387a175a1a4718471a3716371537143717031) = box27686_21_gram528_run0 :=
  box27686_21_gram528_run0_eq

private def box27686_21_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram528_run0 0 0 3 7 (12071748093761) false).map Grid.toRows)
private def box27686_21_gram528_left : Option (Grid 12) := box27686_21_gram528_leftRows.map Grid.ofRows
private theorem box27686_21_gram528_left_eq : splitChild? row27686Orientation.signs box27686_21_gram528_run0 0 0 3 7 (12071748093761) false = box27686_21_gram528_left := by decide +kernel

private def box27686_21_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram528_run0 0 0 3 7 (12071748093761) true).map Grid.toRows)
private def box27686_21_gram528_right : Option (Grid 12) := box27686_21_gram528_rightRows.map Grid.ofRows
private theorem box27686_21_gram528_right_eq : splitChild? row27686Orientation.signs box27686_21_gram528_run0 0 0 3 7 (12071748093761) true = box27686_21_gram528_right := by decide +kernel

private def box27686_21_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram528_left.bind (run row27686Orientation.signs 32 0x9681986196318621632186b963a996b863b8b39898b661a59673769276919671a6218621632192a096b861a592a3a621862161a59873827391738173a65376536352a9409740914087a390a387939873a2735273217363725371a34140313270a9409740a67587a375a390a38793a073537143717031))).map Grid.toRows)
private def box27686_21_gram529_run0 : Option (Grid 12) := box27686_21_gram529_run0Rows.map Grid.ofRows
private theorem box27686_21_gram529_run0_eq : (box27686_21_gram528_left.bind (run row27686Orientation.signs 32 0x9681986196318621632186b963a996b863b8b39898b661a59673769276919671a6218621632192a096b861a592a3a621862161a59873827391738173a65376536352a9409740914087a390a387939873a2735273217363725371a34140313270a9409740a67587a375a390a38793a073537143717031)) = box27686_21_gram529_run0 := by decide +kernel

private def box27686_21_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram529_run0.bind (run row27686Orientation.signs 27 0x9681986196318621632186b963a996b863b8b39898b661a59673769276919671a6218621632192a096b861a592a3a621862161a59873))).map Grid.toRows)
private def box27686_21_gram529_run32 : Option (Grid 12) := box27686_21_gram529_run32Rows.map Grid.ofRows
private theorem box27686_21_gram529_run32_eq : (box27686_21_gram529_run0.bind (run row27686Orientation.signs 27 0x9681986196318621632186b963a996b863b8b39898b661a59673769276919671a6218621632192a096b861a592a3a621862161a59873)) = box27686_21_gram529_run32 := by decide +kernel

private theorem box27686_21_gram529_run : box27686_21_gram528_left.bind (run row27686Orientation.signs 59 0x9681986196318621632186b963a996b863b8b39898b661a59673769276919671a6218621632192a096b861a592a3a621862161a59873827391738173a65376536352a9409740914087a390a387939873a2735273217363725371a34140313270a9409740a67587a375a390a38793a073537143717031) = box27686_21_gram529_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9681986196318621632186b963a996b863b8b39898b661a59673769276919671a6218621632192a096b861a592a3a621862161a59873827391738173a65376536352a9409740914087a390a387939873a2735273217363725371a34140313270a9409740a67587a375a390a38793a073537143717031 box27686_21_gram529_run0_eq (box27686_21_gram529_run32_eq)

def box27686_21_gram529 : Tree 12 := .close 59 0x9681986196318621632186b963a996b863b8b39898b661a59673769276919671a6218621632192a096b861a592a3a621862161a59873827391738173a65376536352a9409740914087a390a387939873a2735273217363725371a34140313270a9409740a67587a375a390a38793a073537143717031
private theorem box27686_21_gram529_checked : box27686_21_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram529_run (by decide +kernel)

private def box27686_21_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram528_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5987381739671a651a621862176219740914096b861a590a387939873917376a2a6218621a940974061a58173a62161a590a3879398738273a621a9409740a67587a375a3a2732173a073a3414031327043717031))).map Grid.toRows)
private def box27686_21_gram530_run0 : Option (Grid 12) := box27686_21_gram530_run0Rows.map Grid.ofRows
private theorem box27686_21_gram530_run0_eq : (box27686_21_gram528_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5987381739671a651a621862176219740914096b861a590a387939873917376a2a6218621a940974061a58173a62161a590a3879398738273a621a9409740a67587a375a3a2732173a073a3414031327043717031)) = box27686_21_gram530_run0 := by decide +kernel

private def box27686_21_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram530_run0.bind (run row27686Orientation.signs 15 0x826186b996b898b661a5987381739671a651a621862176219740914096b8))).map Grid.toRows)
private def box27686_21_gram530_run32 : Option (Grid 12) := box27686_21_gram530_run32Rows.map Grid.ofRows
private theorem box27686_21_gram530_run32_eq : (box27686_21_gram530_run0.bind (run row27686Orientation.signs 15 0x826186b996b898b661a5987381739671a651a621862176219740914096b8)) = box27686_21_gram530_run32 := by decide +kernel

private theorem box27686_21_gram530_run : box27686_21_gram528_right.bind (run row27686Orientation.signs 47 0x826186b996b898b661a5987381739671a651a621862176219740914096b861a590a387939873917376a2a6218621a940974061a58173a62161a590a3879398738273a621a9409740a67587a375a3a2732173a073a3414031327043717031) = box27686_21_gram530_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b898b661a5987381739671a651a621862176219740914096b861a590a387939873917376a2a6218621a940974061a58173a62161a590a3879398738273a621a9409740a67587a375a3a2732173a073a3414031327043717031 box27686_21_gram530_run0_eq (box27686_21_gram530_run32_eq)

def box27686_21_gram530 : Tree 12 := .close 47 0x826186b996b898b661a5987381739671a651a621862176219740914096b861a590a387939873917376a2a6218621a940974061a58173a62161a590a3879398738273a621a9409740a67587a375a3a2732173a073a3414031327043717031
private theorem box27686_21_gram530_checked : box27686_21_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram528_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram530_run (by decide +kernel)

def box27686_21_gram528 : Tree 12 := .split 27 0xa940974090a3a94090a3a05150315371a3414031a940984061a5a67575a38493a073807387a175a1a4718471a3716371537143717031 3 7 (12071748093761) box27686_21_gram529 box27686_21_gram530
private theorem box27686_21_gram528_checked : box27686_21_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram524_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram528_run box27686_21_gram528_left_eq box27686_21_gram528_right_eq box27686_21_gram529_checked box27686_21_gram530_checked

def box27686_21_gram524 : Tree 12 := .split 11 0x98a397a3a341a94084a787a387a175a1a471a051a341 1 7 (-104969822908417) box27686_21_gram525 box27686_21_gram528
private theorem box27686_21_gram524_checked : box27686_21_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram518_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram524_run box27686_21_gram524_left_eq box27686_21_gram524_right_eq box27686_21_gram525_checked box27686_21_gram528_checked

def box27686_21_gram518 : Tree 12 := .split 3 0x507343717031 1 10 (150695091889019) box27686_21_gram519 box27686_21_gram524
theorem box27686_21_gram518_checked : box27686_21_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram502_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram518_run box27686_21_gram518_left_eq box27686_21_gram518_right_eq box27686_21_gram519_checked box27686_21_gram524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
