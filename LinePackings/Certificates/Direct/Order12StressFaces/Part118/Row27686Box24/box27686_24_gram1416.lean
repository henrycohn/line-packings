module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1415_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371))).map Grid.toRows)
private def box27686_24_gram1416_run0 : Option (Grid 12) := box27686_24_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1416_run0_eq : (box27686_24_gram1415_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371)) = box27686_24_gram1416_run0 := by decide +kernel

private theorem box27686_24_gram1416_run : box27686_24_gram1415_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371) = box27686_24_gram1416_run0 :=
  box27686_24_gram1416_run0_eq

private def box27686_24_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1416_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1416_left : Option (Grid 12) := box27686_24_gram1416_leftRows.map Grid.ofRows
private theorem box27686_24_gram1416_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1416_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1416_left := by decide +kernel

private def box27686_24_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1416_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1416_right : Option (Grid 12) := box27686_24_gram1416_rightRows.map Grid.ofRows
private theorem box27686_24_gram1416_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1416_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1416_right := by decide +kernel

private def box27686_24_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1416_left.bind (run row27686Orientation.signs 10 0x9840403184a043a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1417_run0 : Option (Grid 12) := box27686_24_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1417_run0_eq : (box27686_24_gram1416_left.bind (run row27686Orientation.signs 10 0x9840403184a043a7a073807387a175a1a471a371)) = box27686_24_gram1417_run0 := by decide +kernel

private theorem box27686_24_gram1417_run : box27686_24_gram1416_left.bind (run row27686Orientation.signs 10 0x9840403184a043a7a073807387a175a1a471a371) = box27686_24_gram1417_run0 :=
  box27686_24_gram1417_run0_eq

private def box27686_24_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1417_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1417_left : Option (Grid 12) := box27686_24_gram1417_leftRows.map Grid.ofRows
private theorem box27686_24_gram1417_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1417_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1417_left := by decide +kernel

private def box27686_24_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1417_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1417_right : Option (Grid 12) := box27686_24_gram1417_rightRows.map Grid.ofRows
private theorem box27686_24_gram1417_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1417_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1417_right := by decide +kernel

private def box27686_24_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1417_left.bind (run row27686Orientation.signs 22 0x637276536372b398984084a08073849340313270984043a787a38493a073807376536372a072a37143717031))).map Grid.toRows)
private def box27686_24_gram1418_run0 : Option (Grid 12) := box27686_24_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1418_run0_eq : (box27686_24_gram1417_left.bind (run row27686Orientation.signs 22 0x637276536372b398984084a08073849340313270984043a787a38493a073807376536372a072a37143717031)) = box27686_24_gram1418_run0 := by decide +kernel

private theorem box27686_24_gram1418_run : box27686_24_gram1417_left.bind (run row27686Orientation.signs 22 0x637276536372b398984084a08073849340313270984043a787a38493a073807376536372a072a37143717031) = box27686_24_gram1418_run0 :=
  box27686_24_gram1418_run0_eq

private def box27686_24_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1418_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1418_left : Option (Grid 12) := box27686_24_gram1418_leftRows.map Grid.ofRows
private theorem box27686_24_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1418_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1418_left := by decide +kernel

private def box27686_24_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1418_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1418_right : Option (Grid 12) := box27686_24_gram1418_rightRows.map Grid.ofRows
private theorem box27686_24_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1418_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1418_right := by decide +kernel

private def box27686_24_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1418_left.bind (run row27686Orientation.signs 32 0xb176b7956175b792b562b781b281957195419731762192a0b198b597b297b19761a591749783a2738273527381732173a6539843b792635287a1b78195715471973184a092a082a0b18063703270a940b740b098b18487a384938193a9839783b083a2735273a07380737653984391439043a072607287a175a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1419_run0 : Option (Grid 12) := box27686_24_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1419_run0_eq : (box27686_24_gram1418_left.bind (run row27686Orientation.signs 32 0xb176b7956175b792b562b781b281957195419731762192a0b198b597b297b19761a591749783a2738273527381732173a6539843b792635287a1b78195715471973184a092a082a0b18063703270a940b740b098b18487a384938193a9839783b083a2735273a07380737653984391439043a072607287a175a1a4718471a371537143717031)) = box27686_24_gram1419_run0 := by decide +kernel

private def box27686_24_gram1419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1419_run0.bind (run row27686Orientation.signs 32 0xb176b7956175b792b562b781b281957195419731762192a0b198b597b297b19761a591749783a2738273527381732173a6539843b792635287a1b78195715471973184a092a0))).map Grid.toRows)
private def box27686_24_gram1419_run32 : Option (Grid 12) := box27686_24_gram1419_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1419_run32_eq : (box27686_24_gram1419_run0.bind (run row27686Orientation.signs 32 0xb176b7956175b792b562b781b281957195419731762192a0b198b597b297b19761a591749783a2738273527381732173a6539843b792635287a1b78195715471973184a092a0)) = box27686_24_gram1419_run32 := by decide +kernel

private def box27686_24_gram1419_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1419_run32.bind (run row27686Orientation.signs 3 0xb176b7956175))).map Grid.toRows)
private def box27686_24_gram1419_run64 : Option (Grid 12) := box27686_24_gram1419_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1419_run64_eq : (box27686_24_gram1419_run32.bind (run row27686Orientation.signs 3 0xb176b7956175)) = box27686_24_gram1419_run64 := by decide +kernel

private theorem box27686_24_gram1419_run : box27686_24_gram1418_left.bind (run row27686Orientation.signs 67 0xb176b7956175b792b562b781b281957195419731762192a0b198b597b297b19761a591749783a2738273527381732173a6539843b792635287a1b78195715471973184a092a082a0b18063703270a940b740b098b18487a384938193a9839783b083a2735273a07380737653984391439043a072607287a175a1a4718471a371537143717031) = box27686_24_gram1419_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb176b7956175b792b562b781b281957195419731762192a0b198b597b297b19761a591749783a2738273527381732173a6539843b792635287a1b78195715471973184a092a082a0b18063703270a940b740b098b18487a384938193a9839783b083a2735273a07380737653984391439043a072607287a175a1a4718471a371537143717031 box27686_24_gram1419_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb176b7956175b792b562b781b281957195419731762192a0b198b597b297b19761a591749783a2738273527381732173a6539843b792635287a1b78195715471973184a092a0 box27686_24_gram1419_run32_eq (box27686_24_gram1419_run64_eq))

def box27686_24_gram1419 : Tree 12 := .close 67 0xb176b7956175b792b562b781b281957195419731762192a0b198b597b297b19761a591749783a2738273527381732173a6539843b792635287a1b78195715471973184a092a082a0b18063703270a940b740b098b18487a384938193a9839783b083a2735273a07380737653984391439043a072607287a175a1a4718471a371537143717031
private theorem box27686_24_gram1419_checked : box27686_24_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1418_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1419_run (by decide +kernel)

private def box27686_24_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1418_right.bind (run row27686Orientation.signs 32 0x98b69675867597839843857195418541762184a096b886a561a5817321738073a6539843635287a185715471537184a0327087a38493819352739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1420_run0 : Option (Grid 12) := box27686_24_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1420_run0_eq : (box27686_24_gram1418_right.bind (run row27686Orientation.signs 32 0x98b69675867597839843857195418541762184a096b886a561a5817321738073a6539843635287a185715471537184a0327087a38493819352739143a07275a1a471a371537143717031)) = box27686_24_gram1420_run0 := by decide +kernel

private def box27686_24_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1420_run0.bind (run row27686Orientation.signs 5 0x98b69675867597839843))).map Grid.toRows)
private def box27686_24_gram1420_run32 : Option (Grid 12) := box27686_24_gram1420_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1420_run32_eq : (box27686_24_gram1420_run0.bind (run row27686Orientation.signs 5 0x98b69675867597839843)) = box27686_24_gram1420_run32 := by decide +kernel

private theorem box27686_24_gram1420_run : box27686_24_gram1418_right.bind (run row27686Orientation.signs 37 0x98b69675867597839843857195418541762184a096b886a561a5817321738073a6539843635287a185715471537184a0327087a38493819352739143a07275a1a471a371537143717031) = box27686_24_gram1420_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b69675867597839843857195418541762184a096b886a561a5817321738073a6539843635287a185715471537184a0327087a38493819352739143a07275a1a471a371537143717031 box27686_24_gram1420_run0_eq (box27686_24_gram1420_run32_eq)

def box27686_24_gram1420 : Tree 12 := .close 37 0x98b69675867597839843857195418541762184a096b886a561a5817321738073a6539843635287a185715471537184a0327087a38493819352739143a07275a1a471a371537143717031
private theorem box27686_24_gram1420_checked : box27686_24_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1418_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1420_run (by decide +kernel)

def box27686_24_gram1418 : Tree 12 := .split 22 0x637276536372b398984084a08073849340313270984043a787a38493a073807376536372a072a37143717031 1 7 (-43633568092963) box27686_24_gram1419 box27686_24_gram1420
private theorem box27686_24_gram1418_checked : box27686_24_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1417_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1418_run box27686_24_gram1418_left_eq box27686_24_gram1418_right_eq box27686_24_gram1419_checked box27686_24_gram1420_checked

private def box27686_24_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1417_right.bind (run row27686Orientation.signs 22 0x76536372765363727653b08364726372b39898408493403184a032704273a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram1421_run0 : Option (Grid 12) := box27686_24_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1421_run0_eq : (box27686_24_gram1417_right.bind (run row27686Orientation.signs 22 0x76536372765363727653b08364726372b39898408493403184a032704273a0738073a072a371537143717031)) = box27686_24_gram1421_run0 := by decide +kernel

private theorem box27686_24_gram1421_run : box27686_24_gram1417_right.bind (run row27686Orientation.signs 22 0x76536372765363727653b08364726372b39898408493403184a032704273a0738073a072a371537143717031) = box27686_24_gram1421_run0 :=
  box27686_24_gram1421_run0_eq

private def box27686_24_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1421_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1421_left : Option (Grid 12) := box27686_24_gram1421_leftRows.map Grid.ofRows
private theorem box27686_24_gram1421_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1421_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1421_left := by decide +kernel

private def box27686_24_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1421_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1421_right : Option (Grid 12) := box27686_24_gram1421_rightRows.map Grid.ofRows
private theorem box27686_24_gram1421_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1421_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1421_right := by decide +kernel

private def box27686_24_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1421_left.bind (run row27686Orientation.signs 32 0x21b66175b281762182a0b198b297b19761a591749783b183827381732173a6539843b792635287a1b78153719731873184a092a0b18063703270a940b740b398b098b1938193a983a2735273a0738073765398439143a072607287a175a1a4718471a3715371437132717031))).map Grid.toRows)
private def box27686_24_gram1422_run0 : Option (Grid 12) := box27686_24_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1422_run0_eq : (box27686_24_gram1421_left.bind (run row27686Orientation.signs 32 0x21b66175b281762182a0b198b297b19761a591749783b183827381732173a6539843b792635287a1b78153719731873184a092a0b18063703270a940b740b398b098b1938193a983a2735273a0738073765398439143a072607287a175a1a4718471a3715371437132717031)) = box27686_24_gram1422_run0 := by decide +kernel

private def box27686_24_gram1422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1422_run0.bind (run row27686Orientation.signs 22 0x21b66175b281762182a0b198b297b19761a591749783b183827381732173a6539843b792635287a1b7815371))).map Grid.toRows)
private def box27686_24_gram1422_run32 : Option (Grid 12) := box27686_24_gram1422_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1422_run32_eq : (box27686_24_gram1422_run0.bind (run row27686Orientation.signs 22 0x21b66175b281762182a0b198b297b19761a591749783b183827381732173a6539843b792635287a1b7815371)) = box27686_24_gram1422_run32 := by decide +kernel

private theorem box27686_24_gram1422_run : box27686_24_gram1421_left.bind (run row27686Orientation.signs 54 0x21b66175b281762182a0b198b297b19761a591749783b183827381732173a6539843b792635287a1b78153719731873184a092a0b18063703270a940b740b398b098b1938193a983a2735273a0738073765398439143a072607287a175a1a4718471a3715371437132717031) = box27686_24_gram1422_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x21b66175b281762182a0b198b297b19761a591749783b183827381732173a6539843b792635287a1b78153719731873184a092a0b18063703270a940b740b398b098b1938193a983a2735273a0738073765398439143a072607287a175a1a4718471a3715371437132717031 box27686_24_gram1422_run0_eq (box27686_24_gram1422_run32_eq)

def box27686_24_gram1422 : Tree 12 := .close 54 0x21b66175b281762182a0b198b297b19761a591749783b183827381732173a6539843b792635287a1b78153719731873184a092a0b18063703270a940b740b398b098b1938193a983a2735273a0738073765398439143a072607287a175a1a4718471a3715371437132717031
private theorem box27686_24_gram1422_checked : box27686_24_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1421_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1422_run (by decide +kernel)

private def box27686_24_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1421_right.bind (run row27686Orientation.signs 32 0x409898b696758675978387a1857195418541762184a096b861a58193817321738073a653984391439043635287a1547153719731403184a063703270864043a787a3849381935273a07380737653645391436372a072607275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram1423_run0 : Option (Grid 12) := box27686_24_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1423_run0_eq : (box27686_24_gram1421_right.bind (run row27686Orientation.signs 32 0x409898b696758675978387a1857195418541762184a096b861a58193817321738073a653984391439043635287a1547153719731403184a063703270864043a787a3849381935273a07380737653645391436372a072607275a1a4715471a3716371537143717031)) = box27686_24_gram1423_run0 := by decide +kernel

private def box27686_24_gram1423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1423_run0.bind (run row27686Orientation.signs 20 0x409898b696758675978387a1857195418541762184a096b861a58193817321738073a65398439143))).map Grid.toRows)
private def box27686_24_gram1423_run32 : Option (Grid 12) := box27686_24_gram1423_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1423_run32_eq : (box27686_24_gram1423_run0.bind (run row27686Orientation.signs 20 0x409898b696758675978387a1857195418541762184a096b861a58193817321738073a65398439143)) = box27686_24_gram1423_run32 := by decide +kernel

private theorem box27686_24_gram1423_run : box27686_24_gram1421_right.bind (run row27686Orientation.signs 52 0x409898b696758675978387a1857195418541762184a096b861a58193817321738073a653984391439043635287a1547153719731403184a063703270864043a787a3849381935273a07380737653645391436372a072607275a1a4715471a3716371537143717031) = box27686_24_gram1423_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409898b696758675978387a1857195418541762184a096b861a58193817321738073a653984391439043635287a1547153719731403184a063703270864043a787a3849381935273a07380737653645391436372a072607275a1a4715471a3716371537143717031 box27686_24_gram1423_run0_eq (box27686_24_gram1423_run32_eq)

def box27686_24_gram1423 : Tree 12 := .close 52 0x409898b696758675978387a1857195418541762184a096b861a58193817321738073a653984391439043635287a1547153719731403184a063703270864043a787a3849381935273a07380737653645391436372a072607275a1a4715471a3716371537143717031
private theorem box27686_24_gram1423_checked : box27686_24_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1421_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1423_run (by decide +kernel)

def box27686_24_gram1421 : Tree 12 := .split 22 0x76536372765363727653b08364726372b39898408493403184a032704273a0738073a072a371537143717031 1 7 (-43633568092963) box27686_24_gram1422 box27686_24_gram1423
private theorem box27686_24_gram1421_checked : box27686_24_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1417_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1421_run box27686_24_gram1421_left_eq box27686_24_gram1421_right_eq box27686_24_gram1422_checked box27686_24_gram1423_checked

def box27686_24_gram1417 : Tree 12 := .split 10 0x9840403184a043a7a073807387a175a1a471a371 3 7 (96102164705950) box27686_24_gram1418 box27686_24_gram1421
private theorem box27686_24_gram1417_checked : box27686_24_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1416_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1417_run box27686_24_gram1417_left_eq box27686_24_gram1417_right_eq box27686_24_gram1418_checked box27686_24_gram1421_checked

private def box27686_24_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1416_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram1424_run0 : Option (Grid 12) := box27686_24_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1424_run0_eq : (box27686_24_gram1416_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1424_run0 := by decide +kernel

private theorem box27686_24_gram1424_run : box27686_24_gram1416_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1424_run0 :=
  box27686_24_gram1424_run0_eq

private def box27686_24_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1424_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1424_left : Option (Grid 12) := box27686_24_gram1424_leftRows.map Grid.ofRows
private theorem box27686_24_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1424_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1424_left := by decide +kernel

private def box27686_24_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1424_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1424_right : Option (Grid 12) := box27686_24_gram1424_rightRows.map Grid.ofRows
private theorem box27686_24_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1424_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1424_right := by decide +kernel

private def box27686_24_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1424_left.bind (run row27686Orientation.signs 13 0x9840637284a0807376536372327043a787a3a073a37153717031))).map Grid.toRows)
private def box27686_24_gram1425_run0 : Option (Grid 12) := box27686_24_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1425_run0_eq : (box27686_24_gram1424_left.bind (run row27686Orientation.signs 13 0x9840637284a0807376536372327043a787a3a073a37153717031)) = box27686_24_gram1425_run0 := by decide +kernel

private theorem box27686_24_gram1425_run : box27686_24_gram1424_left.bind (run row27686Orientation.signs 13 0x9840637284a0807376536372327043a787a3a073a37153717031) = box27686_24_gram1425_run0 :=
  box27686_24_gram1425_run0_eq

private def box27686_24_gram1425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1425_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1425_left : Option (Grid 12) := box27686_24_gram1425_leftRows.map Grid.ofRows
private theorem box27686_24_gram1425_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1425_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1425_left := by decide +kernel

private def box27686_24_gram1425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1425_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1425_right : Option (Grid 12) := box27686_24_gram1425_rightRows.map Grid.ofRows
private theorem box27686_24_gram1425_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1425_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1425_right := by decide +kernel

private def box27686_24_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1425_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573984395718571954197318621762184a061a5827321738073a6539143635287a154715371403132a0327043a781935273a0739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1426_run0 : Option (Grid 12) := box27686_24_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1426_run0_eq : (box27686_24_gram1425_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573984395718571954197318621762184a061a5827321738073a6539143635287a154715371403132a0327043a781935273a0739143a07275a1a471a371537143717031)) = box27686_24_gram1426_run0 := by decide +kernel

private def box27686_24_gram1426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1426_run0.bind (run row27686Orientation.signs 6 0x98b696758675978385739843))).map Grid.toRows)
private def box27686_24_gram1426_run32 : Option (Grid 12) := box27686_24_gram1426_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1426_run32_eq : (box27686_24_gram1426_run0.bind (run row27686Orientation.signs 6 0x98b696758675978385739843)) = box27686_24_gram1426_run32 := by decide +kernel

private theorem box27686_24_gram1426_run : box27686_24_gram1425_left.bind (run row27686Orientation.signs 38 0x98b69675867597838573984395718571954197318621762184a061a5827321738073a6539143635287a154715371403132a0327043a781935273a0739143a07275a1a471a371537143717031) = box27686_24_gram1426_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b69675867597838573984395718571954197318621762184a061a5827321738073a6539143635287a154715371403132a0327043a781935273a0739143a07275a1a471a371537143717031 box27686_24_gram1426_run0_eq (box27686_24_gram1426_run32_eq)

def box27686_24_gram1426 : Tree 12 := .close 38 0x98b69675867597838573984395718571954197318621762184a061a5827321738073a6539143635287a154715371403132a0327043a781935273a0739143a07275a1a471a371537143717031
private theorem box27686_24_gram1426_checked : box27686_24_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1425_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1426_run (by decide +kernel)

private def box27686_24_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1425_right.bind (run row27686Orientation.signs 32 0x96b898b69675867598439541854197318621762184a082a021a761a597838573a27321738073a65398439143635254715371403184a0327043a732a787a384935273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1427_run0 : Option (Grid 12) := box27686_24_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1427_run0_eq : (box27686_24_gram1425_right.bind (run row27686Orientation.signs 32 0x96b898b69675867598439541854197318621762184a082a021a761a597838573a27321738073a65398439143635254715371403184a0327043a732a787a384935273a07375a1a471a371537143717031)) = box27686_24_gram1427_run0 := by decide +kernel

private def box27686_24_gram1427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1427_run0.bind (run row27686Orientation.signs 8 0x96b898b6967586759843954185419731))).map Grid.toRows)
private def box27686_24_gram1427_run32 : Option (Grid 12) := box27686_24_gram1427_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1427_run32_eq : (box27686_24_gram1427_run0.bind (run row27686Orientation.signs 8 0x96b898b6967586759843954185419731)) = box27686_24_gram1427_run32 := by decide +kernel

private theorem box27686_24_gram1427_run : box27686_24_gram1425_right.bind (run row27686Orientation.signs 40 0x96b898b69675867598439541854197318621762184a082a021a761a597838573a27321738073a65398439143635254715371403184a0327043a732a787a384935273a07375a1a471a371537143717031) = box27686_24_gram1427_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b898b69675867598439541854197318621762184a082a021a761a597838573a27321738073a65398439143635254715371403184a0327043a732a787a384935273a07375a1a471a371537143717031 box27686_24_gram1427_run0_eq (box27686_24_gram1427_run32_eq)

def box27686_24_gram1427 : Tree 12 := .close 40 0x96b898b69675867598439541854197318621762184a082a021a761a597838573a27321738073a65398439143635254715371403184a0327043a732a787a384935273a07375a1a471a371537143717031
private theorem box27686_24_gram1427_checked : box27686_24_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1425_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1427_run (by decide +kernel)

def box27686_24_gram1425 : Tree 12 := .split 13 0x9840637284a0807376536372327043a787a3a073a37153717031 1 7 (-43633568092963) box27686_24_gram1426 box27686_24_gram1427
private theorem box27686_24_gram1425_checked : box27686_24_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1424_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1425_run box27686_24_gram1425_left_eq box27686_24_gram1425_right_eq box27686_24_gram1426_checked box27686_24_gram1427_checked

private def box27686_24_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1424_right.bind (run row27686Orientation.signs 16 0x6372984076536372403184a0327043a732a7a073807376536372a37153717031))).map Grid.toRows)
private def box27686_24_gram1428_run0 : Option (Grid 12) := box27686_24_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1428_run0_eq : (box27686_24_gram1424_right.bind (run row27686Orientation.signs 16 0x6372984076536372403184a0327043a732a7a073807376536372a37153717031)) = box27686_24_gram1428_run0 := by decide +kernel

private theorem box27686_24_gram1428_run : box27686_24_gram1424_right.bind (run row27686Orientation.signs 16 0x6372984076536372403184a0327043a732a7a073807376536372a37153717031) = box27686_24_gram1428_run0 :=
  box27686_24_gram1428_run0_eq

private def box27686_24_gram1428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1428_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1428_left : Option (Grid 12) := box27686_24_gram1428_leftRows.map Grid.ofRows
private theorem box27686_24_gram1428_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1428_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1428_left := by decide +kernel

private def box27686_24_gram1428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1428_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1428_right : Option (Grid 12) := box27686_24_gram1428_rightRows.map Grid.ofRows
private theorem box27686_24_gram1428_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1428_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1428_right := by decide +kernel

private def box27686_24_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1428_left.bind (run row27686Orientation.signs 32 0x64a0a6806480a62086b960a996b89675867597838673857398436472763287a1957185719741954184a06370a9406075849381938073914390437692967287a1547197315031403192a042a03270a940974043a732a7a6758193a983a273a07391435043a072607275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram1429_run0 : Option (Grid 12) := box27686_24_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1429_run0_eq : (box27686_24_gram1428_left.bind (run row27686Orientation.signs 32 0x64a0a6806480a62086b960a996b89675867597838673857398436472763287a1957185719741954184a06370a9406075849381938073914390437692967287a1547197315031403192a042a03270a940974043a732a7a6758193a983a273a07391435043a072607275a1a471a3716371537143717031)) = box27686_24_gram1429_run0 := by decide +kernel

private def box27686_24_gram1429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1429_run0.bind (run row27686Orientation.signs 27 0x64a0a6806480a62086b960a996b89675867597838673857398436472763287a1957185719741954184a06370a9406075849381938073))).map Grid.toRows)
private def box27686_24_gram1429_run32 : Option (Grid 12) := box27686_24_gram1429_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1429_run32_eq : (box27686_24_gram1429_run0.bind (run row27686Orientation.signs 27 0x64a0a6806480a62086b960a996b89675867597838673857398436472763287a1957185719741954184a06370a9406075849381938073)) = box27686_24_gram1429_run32 := by decide +kernel

private theorem box27686_24_gram1429_run : box27686_24_gram1428_left.bind (run row27686Orientation.signs 59 0x64a0a6806480a62086b960a996b89675867597838673857398436472763287a1957185719741954184a06370a9406075849381938073914390437692967287a1547197315031403192a042a03270a940974043a732a7a6758193a983a273a07391435043a072607275a1a471a3716371537143717031) = box27686_24_gram1429_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x64a0a6806480a62086b960a996b89675867597838673857398436472763287a1957185719741954184a06370a9406075849381938073914390437692967287a1547197315031403192a042a03270a940974043a732a7a6758193a983a273a07391435043a072607275a1a471a3716371537143717031 box27686_24_gram1429_run0_eq (box27686_24_gram1429_run32_eq)

def box27686_24_gram1429 : Tree 12 := .close 59 0x64a0a6806480a62086b960a996b89675867597838673857398436472763287a1957185719741954184a06370a9406075849381938073914390437692967287a1547197315031403192a042a03270a940974043a732a7a6758193a983a273a07391435043a072607275a1a471a3716371537143717031
private theorem box27686_24_gram1429_checked : box27686_24_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1428_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1429_run (by decide +kernel)

private def box27686_24_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1428_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759843954197318621762184a082a061a58573a27321738073a6539143635254715371327032a787a35273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1430_run0 : Option (Grid 12) := box27686_24_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1430_run0_eq : (box27686_24_gram1428_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759843954197318621762184a082a061a58573a27321738073a6539143635254715371327032a787a35273a07375a1a471a371537143717031)) = box27686_24_gram1430_run0 := by decide +kernel

private def box27686_24_gram1430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1430_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_24_gram1430_run32 : Option (Grid 12) := box27686_24_gram1430_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1430_run32_eq : (box27686_24_gram1430_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_24_gram1430_run32 := by decide +kernel

private theorem box27686_24_gram1430_run : box27686_24_gram1428_right.bind (run row27686Orientation.signs 35 0x63b996b8b39898b69675867563759843954197318621762184a082a061a58573a27321738073a6539143635254715371327032a787a35273a07375a1a471a371537143717031) = box27686_24_gram1430_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b69675867563759843954197318621762184a082a061a58573a27321738073a6539143635254715371327032a787a35273a07375a1a471a371537143717031 box27686_24_gram1430_run0_eq (box27686_24_gram1430_run32_eq)

def box27686_24_gram1430 : Tree 12 := .close 35 0x63b996b8b39898b69675867563759843954197318621762184a082a061a58573a27321738073a6539143635254715371327032a787a35273a07375a1a471a371537143717031
private theorem box27686_24_gram1430_checked : box27686_24_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1428_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1430_run (by decide +kernel)

def box27686_24_gram1428 : Tree 12 := .split 16 0x6372984076536372403184a0327043a732a7a073807376536372a37153717031 1 7 (-43633568092963) box27686_24_gram1429 box27686_24_gram1430
private theorem box27686_24_gram1428_checked : box27686_24_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1424_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1428_run box27686_24_gram1428_left_eq box27686_24_gram1428_right_eq box27686_24_gram1429_checked box27686_24_gram1430_checked

def box27686_24_gram1424 : Tree 12 := .split 1 0x75a1 3 7 (96102164705950) box27686_24_gram1425 box27686_24_gram1428
private theorem box27686_24_gram1424_checked : box27686_24_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1416_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1424_run box27686_24_gram1424_left_eq box27686_24_gram1424_right_eq box27686_24_gram1425_checked box27686_24_gram1428_checked

def box27686_24_gram1416 : Tree 12 := .split 4 0x84a787a3a471a371 1 10 (106133392324145) box27686_24_gram1417 box27686_24_gram1424
theorem box27686_24_gram1416_checked : box27686_24_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1415_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1416_run box27686_24_gram1416_left_eq box27686_24_gram1416_right_eq box27686_24_gram1417_checked box27686_24_gram1424_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
