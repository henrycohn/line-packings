module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_15_gram25_run : box30129_15_gram24_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram24_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram24_left

private def box30129_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram24_left 0 0 5 8 (-112421498256568) false).map Grid.toRows)
private def box30129_15_gram25_left : Option (Grid 12) := box30129_15_gram25_leftRows.map Grid.ofRows
private theorem box30129_15_gram25_left_eq : splitChild? row30129Orientation.signs box30129_15_gram24_left 0 0 5 8 (-112421498256568) false = box30129_15_gram25_left := by decide +kernel

private def box30129_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram24_left 0 0 5 8 (-112421498256568) true).map Grid.toRows)
private def box30129_15_gram25_right : Option (Grid 12) := box30129_15_gram25_rightRows.map Grid.ofRows
private theorem box30129_15_gram25_right_eq : splitChild? row30129Orientation.signs box30129_15_gram24_left 0 0 5 8 (-112421498256568) true = box30129_15_gram25_right := by decide +kernel

private def box30129_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram25_left.bind (run row30129Orientation.signs 32 0x612061baa6b8218560b2b062865260a1ba81a081b251b05185ba61baa6b8a6b5a1b5b08486526152a052ba815081408185ba21baa1b581b5ba85a285b265b194658286528052b5a8b485b185))).map Grid.toRows)
private def box30129_15_gram26_run0 : Option (Grid 12) := box30129_15_gram26_run0Rows.map Grid.ofRows
private theorem box30129_15_gram26_run0_eq : (box30129_15_gram25_left.bind (run row30129Orientation.signs 32 0x612061baa6b8218560b2b062865260a1ba81a081b251b05185ba61baa6b8a6b5a1b5b08486526152a052ba815081408185ba21baa1b581b5ba85a285b265b194658286528052b5a8b485b185)) = box30129_15_gram26_run0 := by decide +kernel

private def box30129_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram26_run0.bind (run row30129Orientation.signs 6 0x612061baa6b8218560b2b062))).map Grid.toRows)
private def box30129_15_gram26_run32 : Option (Grid 12) := box30129_15_gram26_run32Rows.map Grid.ofRows
private theorem box30129_15_gram26_run32_eq : (box30129_15_gram26_run0.bind (run row30129Orientation.signs 6 0x612061baa6b8218560b2b062)) = box30129_15_gram26_run32 := by decide +kernel

private theorem box30129_15_gram26_run : box30129_15_gram25_left.bind (run row30129Orientation.signs 38 0x612061baa6b8218560b2b062865260a1ba81a081b251b05185ba61baa6b8a6b5a1b5b08486526152a052ba815081408185ba21baa1b581b5ba85a285b265b194658286528052b5a8b485b185) = box30129_15_gram26_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0x612061baa6b8218560b2b062865260a1ba81a081b251b05185ba61baa6b8a6b5a1b5b08486526152a052ba815081408185ba21baa1b581b5ba85a285b265b194658286528052b5a8b485b185 box30129_15_gram26_run0_eq (box30129_15_gram26_run32_eq)

def box30129_15_gram26 : Tree 12 := .close 38 0x612061baa6b8218560b2b062865260a1ba81a081b251b05185ba61baa6b8a6b5a1b5b08486526152a052ba815081408185ba21baa1b581b5ba85a285b265b194658286528052b5a8b485b185
private theorem box30129_15_gram26_checked : box30129_15_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram26_run (by decide +kernel)

private theorem box30129_15_gram27_run : box30129_15_gram25_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram25_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram25_right

private def box30129_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram25_right 0 0 4 5 (96400643942885) false).map Grid.toRows)
private def box30129_15_gram27_left : Option (Grid 12) := box30129_15_gram27_leftRows.map Grid.ofRows
private theorem box30129_15_gram27_left_eq : splitChild? row30129Orientation.signs box30129_15_gram25_right 0 0 4 5 (96400643942885) false = box30129_15_gram27_left := by decide +kernel

private def box30129_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram25_right 0 0 4 5 (96400643942885) true).map Grid.toRows)
private def box30129_15_gram27_right : Option (Grid 12) := box30129_15_gram27_rightRows.map Grid.ofRows
private theorem box30129_15_gram27_right_eq : splitChild? row30129Orientation.signs box30129_15_gram25_right 0 0 4 5 (96400643942885) true = box30129_15_gram27_right := by decide +kernel

private theorem box30129_15_gram28_run : box30129_15_gram27_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram27_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram27_left

private def box30129_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram27_left 0 0 2 8 (-192890811999156) false).map Grid.toRows)
private def box30129_15_gram28_left : Option (Grid 12) := box30129_15_gram28_leftRows.map Grid.ofRows
private theorem box30129_15_gram28_left_eq : splitChild? row30129Orientation.signs box30129_15_gram27_left 0 0 2 8 (-192890811999156) false = box30129_15_gram28_left := by decide +kernel

private def box30129_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram27_left 0 0 2 8 (-192890811999156) true).map Grid.toRows)
private def box30129_15_gram28_right : Option (Grid 12) := box30129_15_gram28_rightRows.map Grid.ofRows
private theorem box30129_15_gram28_right_eq : splitChild? row30129Orientation.signs box30129_15_gram27_left 0 0 2 8 (-192890811999156) true = box30129_15_gram28_right := by decide +kernel

private def box30129_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram28_left.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_15_gram29_run0 : Option (Grid 12) := box30129_15_gram29_run0Rows.map Grid.ofRows
private theorem box30129_15_gram29_run0_eq : (box30129_15_gram28_left.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_15_gram29_run0 := by decide +kernel

private theorem box30129_15_gram29_run : box30129_15_gram28_left.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_15_gram29_run0 :=
  box30129_15_gram29_run0_eq

private def box30129_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram29_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram29_left : Option (Grid 12) := box30129_15_gram29_leftRows.map Grid.ofRows
private theorem box30129_15_gram29_left_eq : splitChild? row30129Orientation.signs box30129_15_gram29_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram29_left := by decide +kernel

private def box30129_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram29_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram29_right : Option (Grid 12) := box30129_15_gram29_rightRows.map Grid.ofRows
private theorem box30129_15_gram29_right_eq : splitChild? row30129Orientation.signs box30129_15_gram29_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram29_right := by decide +kernel

private def box30129_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram29_left.bind (run row30129Orientation.signs 5 0xb56265b8b5a8b2a8a285))).map Grid.toRows)
private def box30129_15_gram30_run0 : Option (Grid 12) := box30129_15_gram30_run0Rows.map Grid.ofRows
private theorem box30129_15_gram30_run0_eq : (box30129_15_gram29_left.bind (run row30129Orientation.signs 5 0xb56265b8b5a8b2a8a285)) = box30129_15_gram30_run0 := by decide +kernel

private theorem box30129_15_gram30_run : box30129_15_gram29_left.bind (run row30129Orientation.signs 5 0xb56265b8b5a8b2a8a285) = box30129_15_gram30_run0 :=
  box30129_15_gram30_run0_eq

def box30129_15_gram30 : Tree 12 := .close 5 0xb56265b8b5a8b2a8a285
private theorem box30129_15_gram30_checked : box30129_15_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram30_run (by decide +kernel)

private def box30129_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram29_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_15_gram31_run0 : Option (Grid 12) := box30129_15_gram31_run0Rows.map Grid.ofRows
private theorem box30129_15_gram31_run0_eq : (box30129_15_gram29_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_15_gram31_run0 := by decide +kernel

private theorem box30129_15_gram31_run : box30129_15_gram29_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_15_gram31_run0 :=
  box30129_15_gram31_run0_eq

def box30129_15_gram31 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_15_gram31_checked : box30129_15_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram31_run (by decide +kernel)

def box30129_15_gram29 : Tree 12 := .split 4 0x6582865265828652 5 8 (-100068816658213) box30129_15_gram30 box30129_15_gram31
private theorem box30129_15_gram29_checked : box30129_15_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram29_run box30129_15_gram29_left_eq box30129_15_gram29_right_eq box30129_15_gram30_checked box30129_15_gram31_checked

private theorem box30129_15_gram32_run : box30129_15_gram28_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram28_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram28_right

private def box30129_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram28_right 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram32_left : Option (Grid 12) := box30129_15_gram32_leftRows.map Grid.ofRows
private theorem box30129_15_gram32_left_eq : splitChild? row30129Orientation.signs box30129_15_gram28_right 0 0 5 8 (-100068816658213) false = box30129_15_gram32_left := by decide +kernel

private def box30129_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram28_right 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram32_right : Option (Grid 12) := box30129_15_gram32_rightRows.map Grid.ofRows
private theorem box30129_15_gram32_right_eq : splitChild? row30129Orientation.signs box30129_15_gram28_right 0 0 5 8 (-100068816658213) true = box30129_15_gram32_right := by decide +kernel

private def box30129_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram32_left.bind (run row30129Orientation.signs 32 0x206160515021217071206120721061b821b572a57195816575a47063764260a1a081a2b842b861b8b1a621a6b28686b572a5a6856485a465a165816575a47684a682658286526152a052805261baa6b864b8b1a686b5a465a68265828652615221baa6b864b886b5ba85b265b19465828652b5a8b2a8b485a28521856582))).map Grid.toRows)
private def box30129_15_gram33_run0 : Option (Grid 12) := box30129_15_gram33_run0Rows.map Grid.ofRows
private theorem box30129_15_gram33_run0_eq : (box30129_15_gram32_left.bind (run row30129Orientation.signs 32 0x206160515021217071206120721061b821b572a57195816575a47063764260a1a081a2b842b861b8b1a621a6b28686b572a5a6856485a465a165816575a47684a682658286526152a052805261baa6b864b8b1a686b5a465a68265828652615221baa6b864b886b5ba85b265b19465828652b5a8b2a8b485a28521856582)) = box30129_15_gram33_run0 := by decide +kernel

private def box30129_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram33_run0.bind (run row30129Orientation.signs 31 0x206160515021217071206120721061b821b572a57195816575a47063764260a1a081a2b842b861b8b1a621a6b28686b572a5a6856485a465a165816575a4))).map Grid.toRows)
private def box30129_15_gram33_run32 : Option (Grid 12) := box30129_15_gram33_run32Rows.map Grid.ofRows
private theorem box30129_15_gram33_run32_eq : (box30129_15_gram33_run0.bind (run row30129Orientation.signs 31 0x206160515021217071206120721061b821b572a57195816575a47063764260a1a081a2b842b861b8b1a621a6b28686b572a5a6856485a465a165816575a4)) = box30129_15_gram33_run32 := by decide +kernel

private theorem box30129_15_gram33_run : box30129_15_gram32_left.bind (run row30129Orientation.signs 63 0x206160515021217071206120721061b821b572a57195816575a47063764260a1a081a2b842b861b8b1a621a6b28686b572a5a6856485a465a165816575a47684a682658286526152a052805261baa6b864b8b1a686b5a465a68265828652615221baa6b864b886b5ba85b265b19465828652b5a8b2a8b485a28521856582) = box30129_15_gram33_run32 :=
  run_from_eq row30129Orientation.signs 32 31 0x206160515021217071206120721061b821b572a57195816575a47063764260a1a081a2b842b861b8b1a621a6b28686b572a5a6856485a465a165816575a47684a682658286526152a052805261baa6b864b8b1a686b5a465a68265828652615221baa6b864b886b5ba85b265b19465828652b5a8b2a8b485a28521856582 box30129_15_gram33_run0_eq (box30129_15_gram33_run32_eq)

def box30129_15_gram33 : Tree 12 := .close 63 0x206160515021217071206120721061b821b572a57195816575a47063764260a1a081a2b842b861b8b1a621a6b28686b572a5a6856485a465a165816575a47684a682658286526152a052805261baa6b864b8b1a686b5a465a68265828652615221baa6b864b886b5ba85b265b19465828652b5a8b2a8b485a28521856582
private theorem box30129_15_gram33_checked : box30129_15_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram33_run (by decide +kernel)

private def box30129_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram32_right.bind (run row30129Orientation.signs 32 0x50646054607350b140515087b1a6708570635082b0628062805250b160515041b084876476545082b0628062406260a14081645161baa165816575a4a074a06261baa6b8b1a6a685a46586526152805221baa6b864b8b28686b5a6856582865286b56582865286b56582865286b5a6826582865242b8b2a886b5ba85a285b1852185b26565828652))).map Grid.toRows)
private def box30129_15_gram34_run0 : Option (Grid 12) := box30129_15_gram34_run0Rows.map Grid.ofRows
private theorem box30129_15_gram34_run0_eq : (box30129_15_gram32_right.bind (run row30129Orientation.signs 32 0x50646054607350b140515087b1a6708570635082b0628062805250b160515041b084876476545082b0628062406260a14081645161baa165816575a4a074a06261baa6b8b1a6a685a46586526152805221baa6b864b8b28686b5a6856582865286b56582865286b56582865286b5a6826582865242b8b2a886b5ba85a285b1852185b26565828652)) = box30129_15_gram34_run0 := by decide +kernel

private def box30129_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram34_run0.bind (run row30129Orientation.signs 32 0x50646054607350b140515087b1a6708570635082b0628062805250b160515041b084876476545082b0628062406260a14081645161baa165816575a4a074a06261baa6b8b1a6a685))).map Grid.toRows)
private def box30129_15_gram34_run32 : Option (Grid 12) := box30129_15_gram34_run32Rows.map Grid.ofRows
private theorem box30129_15_gram34_run32_eq : (box30129_15_gram34_run0.bind (run row30129Orientation.signs 32 0x50646054607350b140515087b1a6708570635082b0628062805250b160515041b084876476545082b0628062406260a14081645161baa165816575a4a074a06261baa6b8b1a6a685)) = box30129_15_gram34_run32 := by decide +kernel

private def box30129_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram34_run32.bind (run row30129Orientation.signs 4 0x50646054607350b1))).map Grid.toRows)
private def box30129_15_gram34_run64 : Option (Grid 12) := box30129_15_gram34_run64Rows.map Grid.ofRows
private theorem box30129_15_gram34_run64_eq : (box30129_15_gram34_run32.bind (run row30129Orientation.signs 4 0x50646054607350b1)) = box30129_15_gram34_run64 := by decide +kernel

private theorem box30129_15_gram34_run : box30129_15_gram32_right.bind (run row30129Orientation.signs 68 0x50646054607350b140515087b1a6708570635082b0628062805250b160515041b084876476545082b0628062406260a14081645161baa165816575a4a074a06261baa6b8b1a6a685a46586526152805221baa6b864b8b28686b5a6856582865286b56582865286b56582865286b5a6826582865242b8b2a886b5ba85a285b1852185b26565828652) = box30129_15_gram34_run64 :=
  run_from_eq row30129Orientation.signs 32 36 0x50646054607350b140515087b1a6708570635082b0628062805250b160515041b084876476545082b0628062406260a14081645161baa165816575a4a074a06261baa6b8b1a6a685a46586526152805221baa6b864b8b28686b5a6856582865286b56582865286b56582865286b5a6826582865242b8b2a886b5ba85a285b1852185b26565828652 box30129_15_gram34_run0_eq (run_from_eq row30129Orientation.signs 32 4 0x50646054607350b140515087b1a6708570635082b0628062805250b160515041b084876476545082b0628062406260a14081645161baa165816575a4a074a06261baa6b8b1a6a685 box30129_15_gram34_run32_eq (box30129_15_gram34_run64_eq))

def box30129_15_gram34 : Tree 12 := .close 68 0x50646054607350b140515087b1a6708570635082b0628062805250b160515041b084876476545082b0628062406260a14081645161baa165816575a4a074a06261baa6b8b1a6a685a46586526152805221baa6b864b8b28686b5a6856582865286b56582865286b56582865286b5a6826582865242b8b2a886b5ba85a285b1852185b26565828652
private theorem box30129_15_gram34_checked : box30129_15_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram34_run (by decide +kernel)

def box30129_15_gram32 : Tree 12 := .split 0 0x0 5 8 (-100068816658213) box30129_15_gram33 box30129_15_gram34
private theorem box30129_15_gram32_checked : box30129_15_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram32_run box30129_15_gram32_left_eq box30129_15_gram32_right_eq box30129_15_gram33_checked box30129_15_gram34_checked

def box30129_15_gram28 : Tree 12 := .split 0 0x0 2 8 (-192890811999156) box30129_15_gram29 box30129_15_gram32
private theorem box30129_15_gram28_checked : box30129_15_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram28_run box30129_15_gram28_left_eq box30129_15_gram28_right_eq box30129_15_gram29_checked box30129_15_gram32_checked

private def box30129_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_15_gram35_run0 : Option (Grid 12) := box30129_15_gram35_run0Rows.map Grid.ofRows
private theorem box30129_15_gram35_run0_eq : (box30129_15_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_15_gram35_run0 := by decide +kernel

private theorem box30129_15_gram35_run : box30129_15_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_15_gram35_run0 :=
  box30129_15_gram35_run0_eq

private def box30129_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram35_run0 0 0 2 8 (-192890811999156) false).map Grid.toRows)
private def box30129_15_gram35_left : Option (Grid 12) := box30129_15_gram35_leftRows.map Grid.ofRows
private theorem box30129_15_gram35_left_eq : splitChild? row30129Orientation.signs box30129_15_gram35_run0 0 0 2 8 (-192890811999156) false = box30129_15_gram35_left := by decide +kernel

private def box30129_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram35_run0 0 0 2 8 (-192890811999156) true).map Grid.toRows)
private def box30129_15_gram35_right : Option (Grid 12) := box30129_15_gram35_rightRows.map Grid.ofRows
private theorem box30129_15_gram35_right_eq : splitChild? row30129Orientation.signs box30129_15_gram35_run0 0 0 2 8 (-192890811999156) true = box30129_15_gram35_right := by decide +kernel

private def box30129_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram35_left.bind (run row30129Orientation.signs 6 0xa6b864b86582865265828652))).map Grid.toRows)
private def box30129_15_gram36_run0 : Option (Grid 12) := box30129_15_gram36_run0Rows.map Grid.ofRows
private theorem box30129_15_gram36_run0_eq : (box30129_15_gram35_left.bind (run row30129Orientation.signs 6 0xa6b864b86582865265828652)) = box30129_15_gram36_run0 := by decide +kernel

private theorem box30129_15_gram36_run : box30129_15_gram35_left.bind (run row30129Orientation.signs 6 0xa6b864b86582865265828652) = box30129_15_gram36_run0 :=
  box30129_15_gram36_run0_eq

private def box30129_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram36_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram36_left : Option (Grid 12) := box30129_15_gram36_leftRows.map Grid.ofRows
private theorem box30129_15_gram36_left_eq : splitChild? row30129Orientation.signs box30129_15_gram36_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram36_left := by decide +kernel

private def box30129_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram36_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram36_right : Option (Grid 12) := box30129_15_gram36_rightRows.map Grid.ofRows
private theorem box30129_15_gram36_right_eq : splitChild? row30129Orientation.signs box30129_15_gram36_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram36_right := by decide +kernel

private def box30129_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram36_left.bind (run row30129Orientation.signs 13 0x42b642a6a6b564b5ba85a4856485b285a2854285b265b5846582))).map Grid.toRows)
private def box30129_15_gram37_run0 : Option (Grid 12) := box30129_15_gram37_run0Rows.map Grid.ofRows
private theorem box30129_15_gram37_run0_eq : (box30129_15_gram36_left.bind (run row30129Orientation.signs 13 0x42b642a6a6b564b5ba85a4856485b285a2854285b265b5846582)) = box30129_15_gram37_run0 := by decide +kernel

private theorem box30129_15_gram37_run : box30129_15_gram36_left.bind (run row30129Orientation.signs 13 0x42b642a6a6b564b5ba85a4856485b285a2854285b265b5846582) = box30129_15_gram37_run0 :=
  box30129_15_gram37_run0_eq

def box30129_15_gram37 : Tree 12 := .close 13 0x42b642a6a6b564b5ba85a4856485b285a2854285b265b5846582
private theorem box30129_15_gram37_checked : box30129_15_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram37_run (by decide +kernel)

private def box30129_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram36_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_15_gram38_run0 : Option (Grid 12) := box30129_15_gram38_run0Rows.map Grid.ofRows
private theorem box30129_15_gram38_run0_eq : (box30129_15_gram36_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_15_gram38_run0 := by decide +kernel

private theorem box30129_15_gram38_run : box30129_15_gram36_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_15_gram38_run0 :=
  box30129_15_gram38_run0_eq

def box30129_15_gram38 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_15_gram38_checked : box30129_15_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram38_run (by decide +kernel)

def box30129_15_gram36 : Tree 12 := .split 6 0xa6b864b86582865265828652 5 8 (-100068816658213) box30129_15_gram37 box30129_15_gram38
private theorem box30129_15_gram36_checked : box30129_15_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram36_run box30129_15_gram36_left_eq box30129_15_gram36_right_eq box30129_15_gram37_checked box30129_15_gram38_checked

private def box30129_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram35_right.bind (run row30129Orientation.signs 5 0xa6b88652658286526582))).map Grid.toRows)
private def box30129_15_gram39_run0 : Option (Grid 12) := box30129_15_gram39_run0Rows.map Grid.ofRows
private theorem box30129_15_gram39_run0_eq : (box30129_15_gram35_right.bind (run row30129Orientation.signs 5 0xa6b88652658286526582)) = box30129_15_gram39_run0 := by decide +kernel

private theorem box30129_15_gram39_run : box30129_15_gram35_right.bind (run row30129Orientation.signs 5 0xa6b88652658286526582) = box30129_15_gram39_run0 :=
  box30129_15_gram39_run0_eq

private def box30129_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram39_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram39_left : Option (Grid 12) := box30129_15_gram39_leftRows.map Grid.ofRows
private theorem box30129_15_gram39_left_eq : splitChild? row30129Orientation.signs box30129_15_gram39_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram39_left := by decide +kernel

private def box30129_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram39_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram39_right : Option (Grid 12) := box30129_15_gram39_rightRows.map Grid.ofRows
private theorem box30129_15_gram39_right_eq : splitChild? row30129Orientation.signs box30129_15_gram39_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram39_right := by decide +kernel

private def box30129_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram39_left.bind (run row30129Orientation.signs 15 0x615261ba21ba65b8a6b586b5a1b561b5ba85a285b1852185b265b5846582))).map Grid.toRows)
private def box30129_15_gram40_run0 : Option (Grid 12) := box30129_15_gram40_run0Rows.map Grid.ofRows
private theorem box30129_15_gram40_run0_eq : (box30129_15_gram39_left.bind (run row30129Orientation.signs 15 0x615261ba21ba65b8a6b586b5a1b561b5ba85a285b1852185b265b5846582)) = box30129_15_gram40_run0 := by decide +kernel

private theorem box30129_15_gram40_run : box30129_15_gram39_left.bind (run row30129Orientation.signs 15 0x615261ba21ba65b8a6b586b5a1b561b5ba85a285b1852185b265b5846582) = box30129_15_gram40_run0 :=
  box30129_15_gram40_run0_eq

def box30129_15_gram40 : Tree 12 := .close 15 0x615261ba21ba65b8a6b586b5a1b561b5ba85a285b1852185b265b5846582
private theorem box30129_15_gram40_checked : box30129_15_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram40_run (by decide +kernel)

private def box30129_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram39_right.bind (run row30129Orientation.signs 30 0x6152658161b881b6b1a6a685a185816565828652615261baa6b886b5a68565828652615221ba86b5b265a6826582865286b5ba85a285218565828652))).map Grid.toRows)
private def box30129_15_gram41_run0 : Option (Grid 12) := box30129_15_gram41_run0Rows.map Grid.ofRows
private theorem box30129_15_gram41_run0_eq : (box30129_15_gram39_right.bind (run row30129Orientation.signs 30 0x6152658161b881b6b1a6a685a185816565828652615261baa6b886b5a68565828652615221ba86b5b265a6826582865286b5ba85a285218565828652)) = box30129_15_gram41_run0 := by decide +kernel

private theorem box30129_15_gram41_run : box30129_15_gram39_right.bind (run row30129Orientation.signs 30 0x6152658161b881b6b1a6a685a185816565828652615261baa6b886b5a68565828652615221ba86b5b265a6826582865286b5ba85a285218565828652) = box30129_15_gram41_run0 :=
  box30129_15_gram41_run0_eq

def box30129_15_gram41 : Tree 12 := .close 30 0x6152658161b881b6b1a6a685a185816565828652615261baa6b886b5a68565828652615221ba86b5b265a6826582865286b5ba85a285218565828652
private theorem box30129_15_gram41_checked : box30129_15_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram41_run (by decide +kernel)

def box30129_15_gram39 : Tree 12 := .split 5 0xa6b88652658286526582 5 8 (-100068816658213) box30129_15_gram40 box30129_15_gram41
private theorem box30129_15_gram39_checked : box30129_15_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram39_run box30129_15_gram39_left_eq box30129_15_gram39_right_eq box30129_15_gram40_checked box30129_15_gram41_checked

def box30129_15_gram35 : Tree 12 := .split 3 0xb194b4859154 2 8 (-192890811999156) box30129_15_gram36 box30129_15_gram39
private theorem box30129_15_gram35_checked : box30129_15_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram35_run box30129_15_gram35_left_eq box30129_15_gram35_right_eq box30129_15_gram36_checked box30129_15_gram39_checked

def box30129_15_gram27 : Tree 12 := .split 0 0x0 4 5 (96400643942885) box30129_15_gram28 box30129_15_gram35
private theorem box30129_15_gram27_checked : box30129_15_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram27_run box30129_15_gram27_left_eq box30129_15_gram27_right_eq box30129_15_gram28_checked box30129_15_gram35_checked

def box30129_15_gram25 : Tree 12 := .split 0 0x0 5 8 (-112421498256568) box30129_15_gram26 box30129_15_gram27
theorem box30129_15_gram25_checked : box30129_15_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram25_run box30129_15_gram25_left_eq box30129_15_gram25_right_eq box30129_15_gram26_checked box30129_15_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
