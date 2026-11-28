module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

/-! # Gram checks for row 30129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_14_gram25_run : box30129_14_gram24_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram24_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram24_left

private def box30129_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram24_left 0 0 5 8 (-112293668944570) false).map Grid.toRows)
private def box30129_14_gram25_left : Option (Grid 12) := box30129_14_gram25_leftRows.map Grid.ofRows
private theorem box30129_14_gram25_left_eq : splitChild? row30129Orientation.signs box30129_14_gram24_left 0 0 5 8 (-112293668944570) false = box30129_14_gram25_left := by decide +kernel

private def box30129_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram24_left 0 0 5 8 (-112293668944570) true).map Grid.toRows)
private def box30129_14_gram25_right : Option (Grid 12) := box30129_14_gram25_rightRows.map Grid.ofRows
private theorem box30129_14_gram25_right_eq : splitChild? row30129Orientation.signs box30129_14_gram24_left 0 0 5 8 (-112293668944570) true = box30129_14_gram25_right := by decide +kernel

private def box30129_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram25_left.bind (run row30129Orientation.signs 32 0x612061baa6b860b886b580b52185b0628652805260a1ba815061b251b051a051502185ba61baa1b581b521b52185b265b084605465826152ba81a081405185ba21baa6b864b854b8a6b586b5a1b581b5a2852185b26565828652ba81508185ba86b5a1b581b5ba85b19465828652805285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_14_gram26_run0 : Option (Grid 12) := box30129_14_gram26_run0Rows.map Grid.ofRows
private theorem box30129_14_gram26_run0_eq : (box30129_14_gram25_left.bind (run row30129Orientation.signs 32 0x612061baa6b860b886b580b52185b0628652805260a1ba815061b251b051a051502185ba61baa1b581b521b52185b265b084605465826152ba81a081405185ba21baa6b864b854b8a6b586b5a1b581b5a2852185b26565828652ba81508185ba86b5a1b581b5ba85b19465828652805285bab5a8ba85b485b185)) = box30129_14_gram26_run0 := by decide +kernel

private def box30129_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram26_run0.bind (run row30129Orientation.signs 29 0x612061baa6b860b886b580b52185b0628652805260a1ba815061b251b051a051502185ba61baa1b581b521b52185b265b084605465826152ba81))).map Grid.toRows)
private def box30129_14_gram26_run32 : Option (Grid 12) := box30129_14_gram26_run32Rows.map Grid.ofRows
private theorem box30129_14_gram26_run32_eq : (box30129_14_gram26_run0.bind (run row30129Orientation.signs 29 0x612061baa6b860b886b580b52185b0628652805260a1ba815061b251b051a051502185ba61baa1b581b521b52185b265b084605465826152ba81)) = box30129_14_gram26_run32 := by decide +kernel

private theorem box30129_14_gram26_run : box30129_14_gram25_left.bind (run row30129Orientation.signs 61 0x612061baa6b860b886b580b52185b0628652805260a1ba815061b251b051a051502185ba61baa1b581b521b52185b265b084605465826152ba81a081405185ba21baa6b864b854b8a6b586b5a1b581b5a2852185b26565828652ba81508185ba86b5a1b581b5ba85b19465828652805285bab5a8ba85b485b185) = box30129_14_gram26_run32 :=
  run_from_eq row30129Orientation.signs 32 29 0x612061baa6b860b886b580b52185b0628652805260a1ba815061b251b051a051502185ba61baa1b581b521b52185b265b084605465826152ba81a081405185ba21baa6b864b854b8a6b586b5a1b581b5a2852185b26565828652ba81508185ba86b5a1b581b5ba85b19465828652805285bab5a8ba85b485b185 box30129_14_gram26_run0_eq (box30129_14_gram26_run32_eq)

def box30129_14_gram26 : Tree 12 := .close 61 0x612061baa6b860b886b580b52185b0628652805260a1ba815061b251b051a051502185ba61baa1b581b521b52185b265b084605465826152ba81a081405185ba21baa6b864b854b8a6b586b5a1b581b5a2852185b26565828652ba81508185ba86b5a1b581b5ba85b19465828652805285bab5a8ba85b485b185
private theorem box30129_14_gram26_checked : box30129_14_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram26_run (by decide +kernel)

private theorem box30129_14_gram27_run : box30129_14_gram25_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram25_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram25_right

private def box30129_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram25_right 0 0 4 5 (96116716691252) false).map Grid.toRows)
private def box30129_14_gram27_left : Option (Grid 12) := box30129_14_gram27_leftRows.map Grid.ofRows
private theorem box30129_14_gram27_left_eq : splitChild? row30129Orientation.signs box30129_14_gram25_right 0 0 4 5 (96116716691252) false = box30129_14_gram27_left := by decide +kernel

private def box30129_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram25_right 0 0 4 5 (96116716691252) true).map Grid.toRows)
private def box30129_14_gram27_right : Option (Grid 12) := box30129_14_gram27_rightRows.map Grid.ofRows
private theorem box30129_14_gram27_right_eq : splitChild? row30129Orientation.signs box30129_14_gram25_right 0 0 4 5 (96116716691252) true = box30129_14_gram27_right := by decide +kernel

private def box30129_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram27_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_14_gram28_run0 : Option (Grid 12) := box30129_14_gram28_run0Rows.map Grid.ofRows
private theorem box30129_14_gram28_run0_eq : (box30129_14_gram27_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_14_gram28_run0 := by decide +kernel

private theorem box30129_14_gram28_run : box30129_14_gram27_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_14_gram28_run0 :=
  box30129_14_gram28_run0_eq

private def box30129_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram28_run0 0 0 2 8 (-192303802735192) false).map Grid.toRows)
private def box30129_14_gram28_left : Option (Grid 12) := box30129_14_gram28_leftRows.map Grid.ofRows
private theorem box30129_14_gram28_left_eq : splitChild? row30129Orientation.signs box30129_14_gram28_run0 0 0 2 8 (-192303802735192) false = box30129_14_gram28_left := by decide +kernel

private def box30129_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram28_run0 0 0 2 8 (-192303802735192) true).map Grid.toRows)
private def box30129_14_gram28_right : Option (Grid 12) := box30129_14_gram28_rightRows.map Grid.ofRows
private theorem box30129_14_gram28_right_eq : splitChild? row30129Orientation.signs box30129_14_gram28_run0 0 0 2 8 (-192303802735192) true = box30129_14_gram28_right := by decide +kernel

private def box30129_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram28_left.bind (run row30129Orientation.signs 5 0x86526582865265828652))).map Grid.toRows)
private def box30129_14_gram29_run0 : Option (Grid 12) := box30129_14_gram29_run0Rows.map Grid.ofRows
private theorem box30129_14_gram29_run0_eq : (box30129_14_gram28_left.bind (run row30129Orientation.signs 5 0x86526582865265828652)) = box30129_14_gram29_run0 := by decide +kernel

private theorem box30129_14_gram29_run : box30129_14_gram28_left.bind (run row30129Orientation.signs 5 0x86526582865265828652) = box30129_14_gram29_run0 :=
  box30129_14_gram29_run0_eq

private def box30129_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram29_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram29_left : Option (Grid 12) := box30129_14_gram29_leftRows.map Grid.ofRows
private theorem box30129_14_gram29_left_eq : splitChild? row30129Orientation.signs box30129_14_gram29_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram29_left := by decide +kernel

private def box30129_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram29_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram29_right : Option (Grid 12) := box30129_14_gram29_rightRows.map Grid.ofRows
private theorem box30129_14_gram29_right_eq : splitChild? row30129Orientation.signs box30129_14_gram29_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram29_right := by decide +kernel

private def box30129_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram29_left.bind (run row30129Orientation.signs 5 0x856265b8b5a886b56582))).map Grid.toRows)
private def box30129_14_gram30_run0 : Option (Grid 12) := box30129_14_gram30_run0Rows.map Grid.ofRows
private theorem box30129_14_gram30_run0_eq : (box30129_14_gram29_left.bind (run row30129Orientation.signs 5 0x856265b8b5a886b56582)) = box30129_14_gram30_run0 := by decide +kernel

private theorem box30129_14_gram30_run : box30129_14_gram29_left.bind (run row30129Orientation.signs 5 0x856265b8b5a886b56582) = box30129_14_gram30_run0 :=
  box30129_14_gram30_run0_eq

def box30129_14_gram30 : Tree 12 := .close 5 0x856265b8b5a886b56582
private theorem box30129_14_gram30_checked : box30129_14_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram30_run (by decide +kernel)

private def box30129_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram29_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_14_gram31_run0 : Option (Grid 12) := box30129_14_gram31_run0Rows.map Grid.ofRows
private theorem box30129_14_gram31_run0_eq : (box30129_14_gram29_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_14_gram31_run0 := by decide +kernel

private theorem box30129_14_gram31_run : box30129_14_gram29_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_14_gram31_run0 :=
  box30129_14_gram31_run0_eq

def box30129_14_gram31 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_14_gram31_checked : box30129_14_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram31_run (by decide +kernel)

def box30129_14_gram29 : Tree 12 := .split 5 0x86526582865265828652 5 8 (-99718656973712) box30129_14_gram30 box30129_14_gram31
private theorem box30129_14_gram29_checked : box30129_14_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram29_run box30129_14_gram29_left_eq box30129_14_gram29_right_eq box30129_14_gram30_checked box30129_14_gram31_checked

private def box30129_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram28_right.bind (run row30129Orientation.signs 1 0x6582))).map Grid.toRows)
private def box30129_14_gram32_run0 : Option (Grid 12) := box30129_14_gram32_run0Rows.map Grid.ofRows
private theorem box30129_14_gram32_run0_eq : (box30129_14_gram28_right.bind (run row30129Orientation.signs 1 0x6582)) = box30129_14_gram32_run0 := by decide +kernel

private theorem box30129_14_gram32_run : box30129_14_gram28_right.bind (run row30129Orientation.signs 1 0x6582) = box30129_14_gram32_run0 :=
  box30129_14_gram32_run0_eq

private def box30129_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram32_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram32_left : Option (Grid 12) := box30129_14_gram32_leftRows.map Grid.ofRows
private theorem box30129_14_gram32_left_eq : splitChild? row30129Orientation.signs box30129_14_gram32_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram32_left := by decide +kernel

private def box30129_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram32_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram32_right : Option (Grid 12) := box30129_14_gram32_rightRows.map Grid.ofRows
private theorem box30129_14_gram32_right_eq : splitChild? row30129Orientation.signs box30129_14_gram32_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram32_right := by decide +kernel

private def box30129_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram32_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061b821b572a57195816575a46073706365828652764260a161baa6b864b8a2b842b842a8b1a6b28686b572a5a6856485a465a16575a476846582a06286526152a05264b8a2b861b8b1a6b28686b5a685a4652154a682658286526152a6b864b886b581b5ba85b19421946582865242b8b5a8b2a886b5b485a485a2852185b26565828652))).map Grid.toRows)
private def box30129_14_gram33_run0 : Option (Grid 12) := box30129_14_gram33_run0Rows.map Grid.ofRows
private theorem box30129_14_gram33_run0_eq : (box30129_14_gram32_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061b821b572a57195816575a46073706365828652764260a161baa6b864b8a2b842b842a8b1a6b28686b572a5a6856485a465a16575a476846582a06286526152a05264b8a2b861b8b1a6b28686b5a685a4652154a682658286526152a6b864b886b581b5ba85b19421946582865242b8b5a8b2a886b5b485a485a2852185b26565828652)) = box30129_14_gram33_run0 := by decide +kernel

private def box30129_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram33_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061b821b572a57195816575a46073706365828652764260a161baa6b864b8a2b842b842a8b1a6b28686b572a5a6856485a465a16575a476846582a06286526152a05264b8))).map Grid.toRows)
private def box30129_14_gram33_run32 : Option (Grid 12) := box30129_14_gram33_run32Rows.map Grid.ofRows
private theorem box30129_14_gram33_run32_eq : (box30129_14_gram33_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061b821b572a57195816575a46073706365828652764260a161baa6b864b8a2b842b842a8b1a6b28686b572a5a6856485a465a16575a476846582a06286526152a05264b8)) = box30129_14_gram33_run32 := by decide +kernel

private def box30129_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram33_run32.bind (run row30129Orientation.signs 7 0x6021217071206120721061b821b5))).map Grid.toRows)
private def box30129_14_gram33_run64 : Option (Grid 12) := box30129_14_gram33_run64Rows.map Grid.ofRows
private theorem box30129_14_gram33_run64_eq : (box30129_14_gram33_run32.bind (run row30129Orientation.signs 7 0x6021217071206120721061b821b5)) = box30129_14_gram33_run64 := by decide +kernel

private theorem box30129_14_gram33_run : box30129_14_gram32_left.bind (run row30129Orientation.signs 71 0x6021217071206120721061b821b572a57195816575a46073706365828652764260a161baa6b864b8a2b842b842a8b1a6b28686b572a5a6856485a465a16575a476846582a06286526152a05264b8a2b861b8b1a6b28686b5a685a4652154a682658286526152a6b864b886b581b5ba85b19421946582865242b8b5a8b2a886b5b485a485a2852185b26565828652) = box30129_14_gram33_run64 :=
  run_from_eq row30129Orientation.signs 32 39 0x6021217071206120721061b821b572a57195816575a46073706365828652764260a161baa6b864b8a2b842b842a8b1a6b28686b572a5a6856485a465a16575a476846582a06286526152a05264b8a2b861b8b1a6b28686b5a685a4652154a682658286526152a6b864b886b581b5ba85b19421946582865242b8b5a8b2a886b5b485a485a2852185b26565828652 box30129_14_gram33_run0_eq (run_from_eq row30129Orientation.signs 32 7 0x6021217071206120721061b821b572a57195816575a46073706365828652764260a161baa6b864b8a2b842b842a8b1a6b28686b572a5a6856485a465a16575a476846582a06286526152a05264b8 box30129_14_gram33_run32_eq (box30129_14_gram33_run64_eq))

def box30129_14_gram33 : Tree 12 := .close 71 0x6021217071206120721061b821b572a57195816575a46073706365828652764260a161baa6b864b8a2b842b842a8b1a6b28686b572a5a6856485a465a16575a476846582a06286526152a05264b8a2b861b8b1a6b28686b5a685a4652154a682658286526152a6b864b886b581b5ba85b19421946582865242b8b5a8b2a886b5b485a485a2852185b26565828652
private theorem box30129_14_gram33_checked : box30129_14_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram33_run (by decide +kernel)

private def box30129_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram32_right.bind (run row30129Orientation.signs 32 0x76307085608570638062805250b160515041876476545082b0628062406260a142b8b1a6b28686b5a16575a47684a0746582a0628652645161baa685a465615221baa6b864b8b28686b56582865286b5a685a68265828652b2a886b5ba85a285b18565828652))).map Grid.toRows)
private def box30129_14_gram34_run0 : Option (Grid 12) := box30129_14_gram34_run0Rows.map Grid.ofRows
private theorem box30129_14_gram34_run0_eq : (box30129_14_gram32_right.bind (run row30129Orientation.signs 32 0x76307085608570638062805250b160515041876476545082b0628062406260a142b8b1a6b28686b5a16575a47684a0746582a0628652645161baa685a465615221baa6b864b8b28686b56582865286b5a685a68265828652b2a886b5ba85a285b18565828652)) = box30129_14_gram34_run0 := by decide +kernel

private def box30129_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram34_run0.bind (run row30129Orientation.signs 19 0x76307085608570638062805250b160515041876476545082b0628062406260a142b8b1a6b286))).map Grid.toRows)
private def box30129_14_gram34_run32 : Option (Grid 12) := box30129_14_gram34_run32Rows.map Grid.ofRows
private theorem box30129_14_gram34_run32_eq : (box30129_14_gram34_run0.bind (run row30129Orientation.signs 19 0x76307085608570638062805250b160515041876476545082b0628062406260a142b8b1a6b286)) = box30129_14_gram34_run32 := by decide +kernel

private theorem box30129_14_gram34_run : box30129_14_gram32_right.bind (run row30129Orientation.signs 51 0x76307085608570638062805250b160515041876476545082b0628062406260a142b8b1a6b28686b5a16575a47684a0746582a0628652645161baa685a465615221baa6b864b8b28686b56582865286b5a685a68265828652b2a886b5ba85a285b18565828652) = box30129_14_gram34_run32 :=
  run_from_eq row30129Orientation.signs 32 19 0x76307085608570638062805250b160515041876476545082b0628062406260a142b8b1a6b28686b5a16575a47684a0746582a0628652645161baa685a465615221baa6b864b8b28686b56582865286b5a685a68265828652b2a886b5ba85a285b18565828652 box30129_14_gram34_run0_eq (box30129_14_gram34_run32_eq)

def box30129_14_gram34 : Tree 12 := .close 51 0x76307085608570638062805250b160515041876476545082b0628062406260a142b8b1a6b28686b5a16575a47684a0746582a0628652645161baa685a465615221baa6b864b8b28686b56582865286b5a685a68265828652b2a886b5ba85a285b18565828652
private theorem box30129_14_gram34_checked : box30129_14_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram34_run (by decide +kernel)

def box30129_14_gram32 : Tree 12 := .split 1 0x6582 5 8 (-99718656973712) box30129_14_gram33 box30129_14_gram34
private theorem box30129_14_gram32_checked : box30129_14_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram32_run box30129_14_gram32_left_eq box30129_14_gram32_right_eq box30129_14_gram33_checked box30129_14_gram34_checked

def box30129_14_gram28 : Tree 12 := .split 1 0x9154 2 8 (-192303802735192) box30129_14_gram29 box30129_14_gram32
private theorem box30129_14_gram28_checked : box30129_14_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram28_run box30129_14_gram28_left_eq box30129_14_gram28_right_eq box30129_14_gram29_checked box30129_14_gram32_checked

private def box30129_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_14_gram35_run0 : Option (Grid 12) := box30129_14_gram35_run0Rows.map Grid.ofRows
private theorem box30129_14_gram35_run0_eq : (box30129_14_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_14_gram35_run0 := by decide +kernel

private theorem box30129_14_gram35_run : box30129_14_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_14_gram35_run0 :=
  box30129_14_gram35_run0_eq

private def box30129_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram35_run0 0 0 2 8 (-192303802735192) false).map Grid.toRows)
private def box30129_14_gram35_left : Option (Grid 12) := box30129_14_gram35_leftRows.map Grid.ofRows
private theorem box30129_14_gram35_left_eq : splitChild? row30129Orientation.signs box30129_14_gram35_run0 0 0 2 8 (-192303802735192) false = box30129_14_gram35_left := by decide +kernel

private def box30129_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram35_run0 0 0 2 8 (-192303802735192) true).map Grid.toRows)
private def box30129_14_gram35_right : Option (Grid 12) := box30129_14_gram35_rightRows.map Grid.ofRows
private theorem box30129_14_gram35_right_eq : splitChild? row30129Orientation.signs box30129_14_gram35_run0 0 0 2 8 (-192303802735192) true = box30129_14_gram35_right := by decide +kernel

private def box30129_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram35_left.bind (run row30129Orientation.signs 6 0xa6b864b86582865265828652))).map Grid.toRows)
private def box30129_14_gram36_run0 : Option (Grid 12) := box30129_14_gram36_run0Rows.map Grid.ofRows
private theorem box30129_14_gram36_run0_eq : (box30129_14_gram35_left.bind (run row30129Orientation.signs 6 0xa6b864b86582865265828652)) = box30129_14_gram36_run0 := by decide +kernel

private theorem box30129_14_gram36_run : box30129_14_gram35_left.bind (run row30129Orientation.signs 6 0xa6b864b86582865265828652) = box30129_14_gram36_run0 :=
  box30129_14_gram36_run0_eq

private def box30129_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram36_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram36_left : Option (Grid 12) := box30129_14_gram36_leftRows.map Grid.ofRows
private theorem box30129_14_gram36_left_eq : splitChild? row30129Orientation.signs box30129_14_gram36_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram36_left := by decide +kernel

private def box30129_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram36_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram36_right : Option (Grid 12) := box30129_14_gram36_rightRows.map Grid.ofRows
private theorem box30129_14_gram36_right_eq : splitChild? row30129Orientation.signs box30129_14_gram36_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram36_right := by decide +kernel

private def box30129_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram36_left.bind (run row30129Orientation.signs 6 0x54b664b5b4856485b5846582))).map Grid.toRows)
private def box30129_14_gram37_run0 : Option (Grid 12) := box30129_14_gram37_run0Rows.map Grid.ofRows
private theorem box30129_14_gram37_run0_eq : (box30129_14_gram36_left.bind (run row30129Orientation.signs 6 0x54b664b5b4856485b5846582)) = box30129_14_gram37_run0 := by decide +kernel

private theorem box30129_14_gram37_run : box30129_14_gram36_left.bind (run row30129Orientation.signs 6 0x54b664b5b4856485b5846582) = box30129_14_gram37_run0 :=
  box30129_14_gram37_run0_eq

def box30129_14_gram37 : Tree 12 := .close 6 0x54b664b5b4856485b5846582
private theorem box30129_14_gram37_checked : box30129_14_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram37_run (by decide +kernel)

private def box30129_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram36_right.bind (run row30129Orientation.signs 14 0x615221ba65b861b861a8b28686b581b5ba85a285b185218565828652))).map Grid.toRows)
private def box30129_14_gram38_run0 : Option (Grid 12) := box30129_14_gram38_run0Rows.map Grid.ofRows
private theorem box30129_14_gram38_run0_eq : (box30129_14_gram36_right.bind (run row30129Orientation.signs 14 0x615221ba65b861b861a8b28686b581b5ba85a285b185218565828652)) = box30129_14_gram38_run0 := by decide +kernel

private theorem box30129_14_gram38_run : box30129_14_gram36_right.bind (run row30129Orientation.signs 14 0x615221ba65b861b861a8b28686b581b5ba85a285b185218565828652) = box30129_14_gram38_run0 :=
  box30129_14_gram38_run0_eq

def box30129_14_gram38 : Tree 12 := .close 14 0x615221ba65b861b861a8b28686b581b5ba85a285b185218565828652
private theorem box30129_14_gram38_checked : box30129_14_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram38_run (by decide +kernel)

def box30129_14_gram36 : Tree 12 := .split 6 0xa6b864b86582865265828652 5 8 (-99718656973712) box30129_14_gram37 box30129_14_gram38
private theorem box30129_14_gram36_checked : box30129_14_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram36_run box30129_14_gram36_left_eq box30129_14_gram36_right_eq box30129_14_gram37_checked box30129_14_gram38_checked

private def box30129_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram35_right.bind (run row30129Orientation.signs 10 0x86b56582865286b5658286b56582865265828652))).map Grid.toRows)
private def box30129_14_gram39_run0 : Option (Grid 12) := box30129_14_gram39_run0Rows.map Grid.ofRows
private theorem box30129_14_gram39_run0_eq : (box30129_14_gram35_right.bind (run row30129Orientation.signs 10 0x86b56582865286b5658286b56582865265828652)) = box30129_14_gram39_run0 := by decide +kernel

private theorem box30129_14_gram39_run : box30129_14_gram35_right.bind (run row30129Orientation.signs 10 0x86b56582865286b5658286b56582865265828652) = box30129_14_gram39_run0 :=
  box30129_14_gram39_run0_eq

private def box30129_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram39_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram39_left : Option (Grid 12) := box30129_14_gram39_leftRows.map Grid.ofRows
private theorem box30129_14_gram39_left_eq : splitChild? row30129Orientation.signs box30129_14_gram39_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram39_left := by decide +kernel

private def box30129_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram39_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram39_right : Option (Grid 12) := box30129_14_gram39_rightRows.map Grid.ofRows
private theorem box30129_14_gram39_right_eq : splitChild? row30129Orientation.signs box30129_14_gram39_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram39_right := by decide +kernel

private def box30129_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram39_left.bind (run row30129Orientation.signs 12 0x826565b4b594b564658264b886b5b4856485b58465828652))).map Grid.toRows)
private def box30129_14_gram40_run0 : Option (Grid 12) := box30129_14_gram40_run0Rows.map Grid.ofRows
private theorem box30129_14_gram40_run0_eq : (box30129_14_gram39_left.bind (run row30129Orientation.signs 12 0x826565b4b594b564658264b886b5b4856485b58465828652)) = box30129_14_gram40_run0 := by decide +kernel

private theorem box30129_14_gram40_run : box30129_14_gram39_left.bind (run row30129Orientation.signs 12 0x826565b4b594b564658264b886b5b4856485b58465828652) = box30129_14_gram40_run0 :=
  box30129_14_gram40_run0_eq

def box30129_14_gram40 : Tree 12 := .close 12 0x826565b4b594b564658264b886b5b4856485b58465828652
private theorem box30129_14_gram40_checked : box30129_14_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram40_run (by decide +kernel)

private def box30129_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram39_right.bind (run row30129Orientation.signs 30 0x6152658161b881b6b1a686b5a685a185816565828652615261baa6b886b5a685a68265828652614221ba64b842b8b2a8b28686b5ba85a2854285b185))).map Grid.toRows)
private def box30129_14_gram41_run0 : Option (Grid 12) := box30129_14_gram41_run0Rows.map Grid.ofRows
private theorem box30129_14_gram41_run0_eq : (box30129_14_gram39_right.bind (run row30129Orientation.signs 30 0x6152658161b881b6b1a686b5a685a185816565828652615261baa6b886b5a685a68265828652614221ba64b842b8b2a8b28686b5ba85a2854285b185)) = box30129_14_gram41_run0 := by decide +kernel

private theorem box30129_14_gram41_run : box30129_14_gram39_right.bind (run row30129Orientation.signs 30 0x6152658161b881b6b1a686b5a685a185816565828652615261baa6b886b5a685a68265828652614221ba64b842b8b2a8b28686b5ba85a2854285b185) = box30129_14_gram41_run0 :=
  box30129_14_gram41_run0_eq

def box30129_14_gram41 : Tree 12 := .close 30 0x6152658161b881b6b1a686b5a685a185816565828652615261baa6b886b5a685a68265828652614221ba64b842b8b2a8b28686b5ba85a2854285b185
private theorem box30129_14_gram41_checked : box30129_14_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram41_run (by decide +kernel)

def box30129_14_gram39 : Tree 12 := .split 10 0x86b56582865286b5658286b56582865265828652 5 8 (-99718656973712) box30129_14_gram40 box30129_14_gram41
private theorem box30129_14_gram39_checked : box30129_14_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram39_run box30129_14_gram39_left_eq box30129_14_gram39_right_eq box30129_14_gram40_checked box30129_14_gram41_checked

def box30129_14_gram35 : Tree 12 := .split 3 0xb194b4859154 2 8 (-192303802735192) box30129_14_gram36 box30129_14_gram39
private theorem box30129_14_gram35_checked : box30129_14_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram35_run box30129_14_gram35_left_eq box30129_14_gram35_right_eq box30129_14_gram36_checked box30129_14_gram39_checked

def box30129_14_gram27 : Tree 12 := .split 0 0x0 4 5 (96116716691252) box30129_14_gram28 box30129_14_gram35
private theorem box30129_14_gram27_checked : box30129_14_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram27_run box30129_14_gram27_left_eq box30129_14_gram27_right_eq box30129_14_gram28_checked box30129_14_gram35_checked

def box30129_14_gram25 : Tree 12 := .split 0 0x0 5 8 (-112293668944570) box30129_14_gram26 box30129_14_gram27
theorem box30129_14_gram25_checked : box30129_14_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram25_run box30129_14_gram25_left_eq box30129_14_gram25_right_eq box30129_14_gram26_checked box30129_14_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
