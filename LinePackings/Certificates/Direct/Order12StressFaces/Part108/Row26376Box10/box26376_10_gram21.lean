module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds

/-! # Gram checks for row 26376 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26376_10_gram21_run : box26376_10_gram20_left.bind (run row26376Orientation.signs 0 0x0) = box26376_10_gram20_left :=
  run_from_zero row26376Orientation.signs 0 box26376_10_gram20_left

private def box26376_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram20_left 0 0 3 11 (-44305792773804) false).map Grid.toRows)
private def box26376_10_gram21_left : Option (Grid 12) := box26376_10_gram21_leftRows.map Grid.ofRows
private theorem box26376_10_gram21_left_eq : splitChild? row26376Orientation.signs box26376_10_gram20_left 0 0 3 11 (-44305792773804) false = box26376_10_gram21_left := by decide +kernel

private def box26376_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram20_left 0 0 3 11 (-44305792773804) true).map Grid.toRows)
private def box26376_10_gram21_right : Option (Grid 12) := box26376_10_gram21_rightRows.map Grid.ofRows
private theorem box26376_10_gram21_right_eq : splitChild? row26376Orientation.signs box26376_10_gram20_left 0 0 3 11 (-44305792773804) true = box26376_10_gram21_right := by decide +kernel

private def box26376_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram21_left.bind (run row26376Orientation.signs 1 0x91b3))).map Grid.toRows)
private def box26376_10_gram22_run0 : Option (Grid 12) := box26376_10_gram22_run0Rows.map Grid.ofRows
private theorem box26376_10_gram22_run0_eq : (box26376_10_gram21_left.bind (run row26376Orientation.signs 1 0x91b3)) = box26376_10_gram22_run0 := by decide +kernel

private theorem box26376_10_gram22_run : box26376_10_gram21_left.bind (run row26376Orientation.signs 1 0x91b3) = box26376_10_gram22_run0 :=
  box26376_10_gram22_run0_eq

private def box26376_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram22_run0 0 0 1 11 (99165437788760) false).map Grid.toRows)
private def box26376_10_gram22_left : Option (Grid 12) := box26376_10_gram22_leftRows.map Grid.ofRows
private theorem box26376_10_gram22_left_eq : splitChild? row26376Orientation.signs box26376_10_gram22_run0 0 0 1 11 (99165437788760) false = box26376_10_gram22_left := by decide +kernel

private def box26376_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram22_run0 0 0 1 11 (99165437788760) true).map Grid.toRows)
private def box26376_10_gram22_right : Option (Grid 12) := box26376_10_gram22_rightRows.map Grid.ofRows
private theorem box26376_10_gram22_right_eq : splitChild? row26376Orientation.signs box26376_10_gram22_run0 0 0 1 11 (99165437788760) true = box26376_10_gram22_right := by decide +kernel

private def box26376_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram22_left.bind (run row26376Orientation.signs 19 0x92a7a297a9b185baa3b8a1b5ba53ba8121b0a39563b491b381b3b953a9b153b1ba81b431b031))).map Grid.toRows)
private def box26376_10_gram23_run0 : Option (Grid 12) := box26376_10_gram23_run0Rows.map Grid.ofRows
private theorem box26376_10_gram23_run0_eq : (box26376_10_gram22_left.bind (run row26376Orientation.signs 19 0x92a7a297a9b185baa3b8a1b5ba53ba8121b0a39563b491b381b3b953a9b153b1ba81b431b031)) = box26376_10_gram23_run0 := by decide +kernel

private theorem box26376_10_gram23_run : box26376_10_gram22_left.bind (run row26376Orientation.signs 19 0x92a7a297a9b185baa3b8a1b5ba53ba8121b0a39563b491b381b3b953a9b153b1ba81b431b031) = box26376_10_gram23_run0 :=
  box26376_10_gram23_run0_eq

private def box26376_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram23_run0 0 0 3 11 (-54255829728581) false).map Grid.toRows)
private def box26376_10_gram23_left : Option (Grid 12) := box26376_10_gram23_leftRows.map Grid.ofRows
private theorem box26376_10_gram23_left_eq : splitChild? row26376Orientation.signs box26376_10_gram23_run0 0 0 3 11 (-54255829728581) false = box26376_10_gram23_left := by decide +kernel

private def box26376_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram23_run0 0 0 3 11 (-54255829728581) true).map Grid.toRows)
private def box26376_10_gram23_right : Option (Grid 12) := box26376_10_gram23_rightRows.map Grid.ofRows
private theorem box26376_10_gram23_right_eq : splitChild? row26376Orientation.signs box26376_10_gram23_run0 0 0 3 11 (-54255829728581) true = box26376_10_gram23_right := by decide +kernel

private def box26376_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram23_left.bind (run row26376Orientation.signs 32 0x312032b921b992a7a297b9a591a5a9b3ba83ba53a2b192b1b2a1ba81b26121b0a3b893b892a7a297a1b5b9a598a5a3956194a9b396b385b381b3ba83ba53b95353b1b031))).map Grid.toRows)
private def box26376_10_gram24_run0 : Option (Grid 12) := box26376_10_gram24_run0Rows.map Grid.ofRows
private theorem box26376_10_gram24_run0_eq : (box26376_10_gram23_left.bind (run row26376Orientation.signs 32 0x312032b921b992a7a297b9a591a5a9b3ba83ba53a2b192b1b2a1ba81b26121b0a3b893b892a7a297a1b5b9a598a5a3956194a9b396b385b381b3ba83ba53b95353b1b031)) = box26376_10_gram24_run0 := by decide +kernel

private def box26376_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram24_run0.bind (run row26376Orientation.signs 2 0x312032b9))).map Grid.toRows)
private def box26376_10_gram24_run32 : Option (Grid 12) := box26376_10_gram24_run32Rows.map Grid.ofRows
private theorem box26376_10_gram24_run32_eq : (box26376_10_gram24_run0.bind (run row26376Orientation.signs 2 0x312032b9)) = box26376_10_gram24_run32 := by decide +kernel

private theorem box26376_10_gram24_run : box26376_10_gram23_left.bind (run row26376Orientation.signs 34 0x312032b921b992a7a297b9a591a5a9b3ba83ba53a2b192b1b2a1ba81b26121b0a3b893b892a7a297a1b5b9a598a5a3956194a9b396b385b381b3ba83ba53b95353b1b031) = box26376_10_gram24_run32 :=
  run_from_eq row26376Orientation.signs 32 2 0x312032b921b992a7a297b9a591a5a9b3ba83ba53a2b192b1b2a1ba81b26121b0a3b893b892a7a297a1b5b9a598a5a3956194a9b396b385b381b3ba83ba53b95353b1b031 box26376_10_gram24_run0_eq (box26376_10_gram24_run32_eq)

def box26376_10_gram24 : Tree 12 := .close 34 0x312032b921b992a7a297b9a591a5a9b3ba83ba53a2b192b1b2a1ba81b26121b0a3b893b892a7a297a1b5b9a598a5a3956194a9b396b385b381b3ba83ba53b95353b1b031
private theorem box26376_10_gram24_checked : box26376_10_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram24_run (by decide +kernel)

private def box26376_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram23_right.bind (run row26376Orientation.signs 19 0x321032b921b992a7a29791a5a2b192b1ba81b26121b0b2106194a9b396b381b3b95353b1b031))).map Grid.toRows)
private def box26376_10_gram25_run0 : Option (Grid 12) := box26376_10_gram25_run0Rows.map Grid.ofRows
private theorem box26376_10_gram25_run0_eq : (box26376_10_gram23_right.bind (run row26376Orientation.signs 19 0x321032b921b992a7a29791a5a2b192b1ba81b26121b0b2106194a9b396b381b3b95353b1b031)) = box26376_10_gram25_run0 := by decide +kernel

private theorem box26376_10_gram25_run : box26376_10_gram23_right.bind (run row26376Orientation.signs 19 0x321032b921b992a7a29791a5a2b192b1ba81b26121b0b2106194a9b396b381b3b95353b1b031) = box26376_10_gram25_run0 :=
  box26376_10_gram25_run0_eq

def box26376_10_gram25 : Tree 12 := .close 19 0x321032b921b992a7a29791a5a2b192b1ba81b26121b0b2106194a9b396b381b3b95353b1b031
private theorem box26376_10_gram25_checked : box26376_10_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram25_run (by decide +kernel)

def box26376_10_gram23 : Tree 12 := .split 19 0x92a7a297a9b185baa3b8a1b5ba53ba8121b0a39563b491b381b3b953a9b153b1ba81b431b031 3 11 (-54255829728581) box26376_10_gram24 box26376_10_gram25
private theorem box26376_10_gram23_checked : box26376_10_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram23_run box26376_10_gram23_left_eq box26376_10_gram23_right_eq box26376_10_gram24_checked box26376_10_gram25_checked

private def box26376_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram22_right.bind (run row26376Orientation.signs 23 0x98b1985385b18561a3b8ba5386b1a395a9b381b3ba83814365b1a3b861b5a39584b3b953a9b153b1ba81b261b431))).map Grid.toRows)
private def box26376_10_gram26_run0 : Option (Grid 12) := box26376_10_gram26_run0Rows.map Grid.ofRows
private theorem box26376_10_gram26_run0_eq : (box26376_10_gram22_right.bind (run row26376Orientation.signs 23 0x98b1985385b18561a3b8ba5386b1a395a9b381b3ba83814365b1a3b861b5a39584b3b953a9b153b1ba81b261b431)) = box26376_10_gram26_run0 := by decide +kernel

private theorem box26376_10_gram26_run : box26376_10_gram22_right.bind (run row26376Orientation.signs 23 0x98b1985385b18561a3b8ba5386b1a395a9b381b3ba83814365b1a3b861b5a39584b3b953a9b153b1ba81b261b431) = box26376_10_gram26_run0 :=
  box26376_10_gram26_run0_eq

private def box26376_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram26_run0 0 0 3 11 (-54255829728581) false).map Grid.toRows)
private def box26376_10_gram26_left : Option (Grid 12) := box26376_10_gram26_leftRows.map Grid.ofRows
private theorem box26376_10_gram26_left_eq : splitChild? row26376Orientation.signs box26376_10_gram26_run0 0 0 3 11 (-54255829728581) false = box26376_10_gram26_left := by decide +kernel

private def box26376_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram26_run0 0 0 3 11 (-54255829728581) true).map Grid.toRows)
private def box26376_10_gram26_right : Option (Grid 12) := box26376_10_gram26_rightRows.map Grid.ofRows
private theorem box26376_10_gram26_right_eq : splitChild? row26376Orientation.signs box26376_10_gram26_run0 0 0 3 11 (-54255829728581) true = box26376_10_gram26_right := by decide +kernel

private def box26376_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram26_left.bind (run row26376Orientation.signs 32 0x706276a1a6717180762071987098609498b3a6b396b3706287a176a187b971b9b7a9a9b8a6b8a3b8b798a1b5b9a5b7a571a563946094a9b398b396b386b3ba83ba53b953a6539143904380439041603175a9a9b8a3b893b8b9a598a5a395a98563b4a9b398b385b384b391b381b3ba83ba5363b153b1b431))).map Grid.toRows)
private def box26376_10_gram27_run0 : Option (Grid 12) := box26376_10_gram27_run0Rows.map Grid.ofRows
private theorem box26376_10_gram27_run0_eq : (box26376_10_gram26_left.bind (run row26376Orientation.signs 32 0x706276a1a6717180762071987098609498b3a6b396b3706287a176a187b971b9b7a9a9b8a6b8a3b8b798a1b5b9a5b7a571a563946094a9b398b396b386b3ba83ba53b953a6539143904380439041603175a9a9b8a3b893b8b9a598a5a395a98563b4a9b398b385b384b391b381b3ba83ba5363b153b1b431)) = box26376_10_gram27_run0 := by decide +kernel

private def box26376_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram27_run0.bind (run row26376Orientation.signs 28 0x706276a1a6717180762071987098609498b3a6b396b3706287a176a187b971b9b7a9a9b8a6b8a3b8b798a1b5b9a5b7a571a563946094a9b3))).map Grid.toRows)
private def box26376_10_gram27_run32 : Option (Grid 12) := box26376_10_gram27_run32Rows.map Grid.ofRows
private theorem box26376_10_gram27_run32_eq : (box26376_10_gram27_run0.bind (run row26376Orientation.signs 28 0x706276a1a6717180762071987098609498b3a6b396b3706287a176a187b971b9b7a9a9b8a6b8a3b8b798a1b5b9a5b7a571a563946094a9b3)) = box26376_10_gram27_run32 := by decide +kernel

private theorem box26376_10_gram27_run : box26376_10_gram26_left.bind (run row26376Orientation.signs 60 0x706276a1a6717180762071987098609498b3a6b396b3706287a176a187b971b9b7a9a9b8a6b8a3b8b798a1b5b9a5b7a571a563946094a9b398b396b386b3ba83ba53b953a6539143904380439041603175a9a9b8a3b893b8b9a598a5a395a98563b4a9b398b385b384b391b381b3ba83ba5363b153b1b431) = box26376_10_gram27_run32 :=
  run_from_eq row26376Orientation.signs 32 28 0x706276a1a6717180762071987098609498b3a6b396b3706287a176a187b971b9b7a9a9b8a6b8a3b8b798a1b5b9a5b7a571a563946094a9b398b396b386b3ba83ba53b953a6539143904380439041603175a9a9b8a3b893b8b9a598a5a395a98563b4a9b398b385b384b391b381b3ba83ba5363b153b1b431 box26376_10_gram27_run0_eq (box26376_10_gram27_run32_eq)

def box26376_10_gram27 : Tree 12 := .close 60 0x706276a1a6717180762071987098609498b3a6b396b3706287a176a187b971b9b7a9a9b8a6b8a3b8b798a1b5b9a5b7a571a563946094a9b398b396b386b3ba83ba53b953a6539143904380439041603175a9a9b8a3b893b8b9a598a5a395a98563b4a9b398b385b384b391b381b3ba83ba5363b153b1b431
private theorem box26376_10_gram27_checked : box26376_10_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram27_run (by decide +kernel)

private def box26376_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram26_right.bind (run row26376Orientation.signs 32 0x321032b9219892a7a297b261a26182619280213032655293a6818261526190413210a9b8a6b892a7a297a1b586b365b3ba53a653804321b0a9b892a7a29782b698a5a39563b4a9b398b385b384b381b3ba83b95363b153b1b431b031))).map Grid.toRows)
private def box26376_10_gram28_run0 : Option (Grid 12) := box26376_10_gram28_run0Rows.map Grid.ofRows
private theorem box26376_10_gram28_run0_eq : (box26376_10_gram26_right.bind (run row26376Orientation.signs 32 0x321032b9219892a7a297b261a26182619280213032655293a6818261526190413210a9b8a6b892a7a297a1b586b365b3ba53a653804321b0a9b892a7a29782b698a5a39563b4a9b398b385b384b381b3ba83b95363b153b1b431b031)) = box26376_10_gram28_run0 := by decide +kernel

private def box26376_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram28_run0.bind (run row26376Orientation.signs 14 0x321032b9219892a7a297b261a26182619280213032655293a6818261))).map Grid.toRows)
private def box26376_10_gram28_run32 : Option (Grid 12) := box26376_10_gram28_run32Rows.map Grid.ofRows
private theorem box26376_10_gram28_run32_eq : (box26376_10_gram28_run0.bind (run row26376Orientation.signs 14 0x321032b9219892a7a297b261a26182619280213032655293a6818261)) = box26376_10_gram28_run32 := by decide +kernel

private theorem box26376_10_gram28_run : box26376_10_gram26_right.bind (run row26376Orientation.signs 46 0x321032b9219892a7a297b261a26182619280213032655293a6818261526190413210a9b8a6b892a7a297a1b586b365b3ba53a653804321b0a9b892a7a29782b698a5a39563b4a9b398b385b384b381b3ba83b95363b153b1b431b031) = box26376_10_gram28_run32 :=
  run_from_eq row26376Orientation.signs 32 14 0x321032b9219892a7a297b261a26182619280213032655293a6818261526190413210a9b8a6b892a7a297a1b586b365b3ba53a653804321b0a9b892a7a29782b698a5a39563b4a9b398b385b384b381b3ba83b95363b153b1b431b031 box26376_10_gram28_run0_eq (box26376_10_gram28_run32_eq)

def box26376_10_gram28 : Tree 12 := .close 46 0x321032b9219892a7a297b261a26182619280213032655293a6818261526190413210a9b8a6b892a7a297a1b586b365b3ba53a653804321b0a9b892a7a29782b698a5a39563b4a9b398b385b384b381b3ba83b95363b153b1b431b031
private theorem box26376_10_gram28_checked : box26376_10_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram28_run (by decide +kernel)

def box26376_10_gram26 : Tree 12 := .split 23 0x98b1985385b18561a3b8ba5386b1a395a9b381b3ba83814365b1a3b861b5a39584b3b953a9b153b1ba81b261b431 3 11 (-54255829728581) box26376_10_gram27 box26376_10_gram28
private theorem box26376_10_gram26_checked : box26376_10_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram26_run box26376_10_gram26_left_eq box26376_10_gram26_right_eq box26376_10_gram27_checked box26376_10_gram28_checked

def box26376_10_gram22 : Tree 12 := .split 1 0x91b3 1 11 (99165437788760) box26376_10_gram23 box26376_10_gram26
private theorem box26376_10_gram22_checked : box26376_10_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram22_run box26376_10_gram22_left_eq box26376_10_gram22_right_eq box26376_10_gram23_checked box26376_10_gram26_checked

private def box26376_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram21_right.bind (run row26376Orientation.signs 3 0xa0b550b1b031))).map Grid.toRows)
private def box26376_10_gram29_run0 : Option (Grid 12) := box26376_10_gram29_run0Rows.map Grid.ofRows
private theorem box26376_10_gram29_run0_eq : (box26376_10_gram21_right.bind (run row26376Orientation.signs 3 0xa0b550b1b031)) = box26376_10_gram29_run0 := by decide +kernel

private theorem box26376_10_gram29_run : box26376_10_gram21_right.bind (run row26376Orientation.signs 3 0xa0b550b1b031) = box26376_10_gram29_run0 :=
  box26376_10_gram29_run0_eq

private def box26376_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram29_run0 0 0 1 11 (99165437788760) false).map Grid.toRows)
private def box26376_10_gram29_left : Option (Grid 12) := box26376_10_gram29_leftRows.map Grid.ofRows
private theorem box26376_10_gram29_left_eq : splitChild? row26376Orientation.signs box26376_10_gram29_run0 0 0 1 11 (99165437788760) false = box26376_10_gram29_left := by decide +kernel

private def box26376_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram29_run0 0 0 1 11 (99165437788760) true).map Grid.toRows)
private def box26376_10_gram29_right : Option (Grid 12) := box26376_10_gram29_rightRows.map Grid.ofRows
private theorem box26376_10_gram29_right_eq : splitChild? row26376Orientation.signs box26376_10_gram29_run0 0 0 1 11 (99165437788760) true = box26376_10_gram29_right := by decide +kernel

private def box26376_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram29_left.bind (run row26376Orientation.signs 28 0xa297a2b1b2619240214092304230321092a742b632b663b4619496b391b3b953a9b121b0b490b21093b463b490b453b1ba81b431b03121b0))).map Grid.toRows)
private def box26376_10_gram30_run0 : Option (Grid 12) := box26376_10_gram30_run0Rows.map Grid.ofRows
private theorem box26376_10_gram30_run0_eq : (box26376_10_gram29_left.bind (run row26376Orientation.signs 28 0xa297a2b1b2619240214092304230321092a742b632b663b4619496b391b3b953a9b121b0b490b21093b463b490b453b1ba81b431b03121b0)) = box26376_10_gram30_run0 := by decide +kernel

private theorem box26376_10_gram30_run : box26376_10_gram29_left.bind (run row26376Orientation.signs 28 0xa297a2b1b2619240214092304230321092a742b632b663b4619496b391b3b953a9b121b0b490b21093b463b490b453b1ba81b431b03121b0) = box26376_10_gram30_run0 :=
  box26376_10_gram30_run0_eq

def box26376_10_gram30 : Tree 12 := .close 28 0xa297a2b1b2619240214092304230321092a742b632b663b4619496b391b3b953a9b121b0b490b21093b463b490b453b1ba81b431b03121b0
private theorem box26376_10_gram30_checked : box26376_10_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram30_run (by decide +kernel)

private def box26376_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram29_right.bind (run row26376Orientation.signs 24 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a6b861b563b491b3b953a9b186b153b1ba81b261b431b031))).map Grid.toRows)
private def box26376_10_gram31_run0 : Option (Grid 12) := box26376_10_gram31_run0Rows.map Grid.ofRows
private theorem box26376_10_gram31_run0_eq : (box26376_10_gram29_right.bind (run row26376Orientation.signs 24 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a6b861b563b491b3b953a9b186b153b1ba81b261b431b031)) = box26376_10_gram31_run0 := by decide +kernel

private theorem box26376_10_gram31_run : box26376_10_gram29_right.bind (run row26376Orientation.signs 24 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a6b861b563b491b3b953a9b186b153b1ba81b261b431b031) = box26376_10_gram31_run0 :=
  box26376_10_gram31_run0_eq

private def box26376_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram31_run0 0 0 3 11 (-34355755819027) false).map Grid.toRows)
private def box26376_10_gram31_left : Option (Grid 12) := box26376_10_gram31_leftRows.map Grid.ofRows
private theorem box26376_10_gram31_left_eq : splitChild? row26376Orientation.signs box26376_10_gram31_run0 0 0 3 11 (-34355755819027) false = box26376_10_gram31_left := by decide +kernel

private def box26376_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram31_run0 0 0 3 11 (-34355755819027) true).map Grid.toRows)
private def box26376_10_gram31_right : Option (Grid 12) := box26376_10_gram31_rightRows.map Grid.ofRows
private theorem box26376_10_gram31_right_eq : splitChild? row26376Orientation.signs box26376_10_gram31_run0 0 0 3 11 (-34355755819027) true = box26376_10_gram31_right := by decide +kernel

private def box26376_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram31_left.bind (run row26376Orientation.signs 32 0x906490a260a2a972a062906292b1a0b1a681a281a081ba61b2618261a6216021218092a7a297a1b596b386b3925381438043a9b1a0b182a1ba81a681a28182615261603121b0a29782b632b663b486b365b384b382b391b381b353b192b1b431b03121b03210))).map Grid.toRows)
private def box26376_10_gram32_run0 : Option (Grid 12) := box26376_10_gram32_run0Rows.map Grid.ofRows
private theorem box26376_10_gram32_run0_eq : (box26376_10_gram31_left.bind (run row26376Orientation.signs 32 0x906490a260a2a972a062906292b1a0b1a681a281a081ba61b2618261a6216021218092a7a297a1b596b386b3925381438043a9b1a0b182a1ba81a681a28182615261603121b0a29782b632b663b486b365b384b382b391b381b353b192b1b431b03121b03210)) = box26376_10_gram32_run0 := by decide +kernel

private def box26376_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram32_run0.bind (run row26376Orientation.signs 19 0x906490a260a2a972a062906292b1a0b1a681a281a081ba61b2618261a6216021218092a7a297))).map Grid.toRows)
private def box26376_10_gram32_run32 : Option (Grid 12) := box26376_10_gram32_run32Rows.map Grid.ofRows
private theorem box26376_10_gram32_run32_eq : (box26376_10_gram32_run0.bind (run row26376Orientation.signs 19 0x906490a260a2a972a062906292b1a0b1a681a281a081ba61b2618261a6216021218092a7a297)) = box26376_10_gram32_run32 := by decide +kernel

private theorem box26376_10_gram32_run : box26376_10_gram31_left.bind (run row26376Orientation.signs 51 0x906490a260a2a972a062906292b1a0b1a681a281a081ba61b2618261a6216021218092a7a297a1b596b386b3925381438043a9b1a0b182a1ba81a681a28182615261603121b0a29782b632b663b486b365b384b382b391b381b353b192b1b431b03121b03210) = box26376_10_gram32_run32 :=
  run_from_eq row26376Orientation.signs 32 19 0x906490a260a2a972a062906292b1a0b1a681a281a081ba61b2618261a6216021218092a7a297a1b596b386b3925381438043a9b1a0b182a1ba81a681a28182615261603121b0a29782b632b663b486b365b384b382b391b381b353b192b1b431b03121b03210 box26376_10_gram32_run0_eq (box26376_10_gram32_run32_eq)

def box26376_10_gram32 : Tree 12 := .close 51 0x906490a260a2a972a062906292b1a0b1a681a281a081ba61b2618261a6216021218092a7a297a1b596b386b3925381438043a9b1a0b182a1ba81a681a28182615261603121b0a29782b632b663b486b365b384b382b391b381b353b192b1b431b03121b03210
private theorem box26376_10_gram32_checked : box26376_10_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram32_run (by decide +kernel)

private def box26376_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram31_right.bind (run row26376Orientation.signs 27 0x321021a8a29782b6a16592b3b261a6213240214042303210a29742b632b665b392b3b953a9b1a681b26121b0b210321063b4b431b031))).map Grid.toRows)
private def box26376_10_gram33_run0 : Option (Grid 12) := box26376_10_gram33_run0Rows.map Grid.ofRows
private theorem box26376_10_gram33_run0_eq : (box26376_10_gram31_right.bind (run row26376Orientation.signs 27 0x321021a8a29782b6a16592b3b261a6213240214042303210a29742b632b665b392b3b953a9b1a681b26121b0b210321063b4b431b031)) = box26376_10_gram33_run0 := by decide +kernel

private theorem box26376_10_gram33_run : box26376_10_gram31_right.bind (run row26376Orientation.signs 27 0x321021a8a29782b6a16592b3b261a6213240214042303210a29742b632b665b392b3b953a9b1a681b26121b0b210321063b4b431b031) = box26376_10_gram33_run0 :=
  box26376_10_gram33_run0_eq

def box26376_10_gram33 : Tree 12 := .close 27 0x321021a8a29782b6a16592b3b261a6213240214042303210a29742b632b665b392b3b953a9b1a681b26121b0b210321063b4b431b031
private theorem box26376_10_gram33_checked : box26376_10_gram33.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram33_run (by decide +kernel)

def box26376_10_gram31 : Tree 12 := .split 24 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a6b861b563b491b3b953a9b186b153b1ba81b261b431b031 3 11 (-34355755819027) box26376_10_gram32 box26376_10_gram33
private theorem box26376_10_gram31_checked : box26376_10_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram31_run box26376_10_gram31_left_eq box26376_10_gram31_right_eq box26376_10_gram32_checked box26376_10_gram33_checked

def box26376_10_gram29 : Tree 12 := .split 3 0xa0b550b1b031 1 11 (99165437788760) box26376_10_gram30 box26376_10_gram31
private theorem box26376_10_gram29_checked : box26376_10_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram29_run box26376_10_gram29_left_eq box26376_10_gram29_right_eq box26376_10_gram30_checked box26376_10_gram31_checked

def box26376_10_gram21 : Tree 12 := .split 0 0x0 3 11 (-44305792773804) box26376_10_gram22 box26376_10_gram29
theorem box26376_10_gram21_checked : box26376_10_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram21_run box26376_10_gram21_left_eq box26376_10_gram21_right_eq box26376_10_gram22_checked box26376_10_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
