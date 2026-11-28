module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram507_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_31_gram508_run0 : Option (Grid 12) := box30328_31_gram508_run0Rows.map Grid.ofRows
private theorem box30328_31_gram508_run0_eq : (box30328_31_gram507_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_31_gram508_run0 := by decide +kernel

private theorem box30328_31_gram508_run : box30328_31_gram507_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_31_gram508_run0 :=
  box30328_31_gram508_run0_eq

private def box30328_31_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram508_run0 0 0 0 5 (153676122173985) false).map Grid.toRows)
private def box30328_31_gram508_left : Option (Grid 12) := box30328_31_gram508_leftRows.map Grid.ofRows
private theorem box30328_31_gram508_left_eq : splitChild? row30328Orientation.signs box30328_31_gram508_run0 0 0 0 5 (153676122173985) false = box30328_31_gram508_left := by decide +kernel

private def box30328_31_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram508_run0 0 0 0 5 (153676122173985) true).map Grid.toRows)
private def box30328_31_gram508_right : Option (Grid 12) := box30328_31_gram508_rightRows.map Grid.ofRows
private theorem box30328_31_gram508_right_eq : splitChild? row30328Orientation.signs box30328_31_gram508_run0 0 0 0 5 (153676122173985) true = box30328_31_gram508_right := by decide +kernel

private def box30328_31_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram508_left.bind (run row30328Orientation.signs 32 0x72b5a0b571a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_31_gram509_run0 : Option (Grid 12) := box30328_31_gram509_run0Rows.map Grid.ofRows
private theorem box30328_31_gram509_run0_eq : (box30328_31_gram508_left.bind (run row30328Orientation.signs 32 0x72b5a0b571a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_31_gram509_run0 := by decide +kernel

private def box30328_31_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram509_run0.bind (run row30328Orientation.signs 32 0x72b5a0b571a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051))).map Grid.toRows)
private def box30328_31_gram509_run32 : Option (Grid 12) := box30328_31_gram509_run32Rows.map Grid.ofRows
private theorem box30328_31_gram509_run32_eq : (box30328_31_gram509_run0.bind (run row30328Orientation.signs 32 0x72b5a0b571a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051)) = box30328_31_gram509_run32 := by decide +kernel

private def box30328_31_gram509_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram509_run32.bind (run row30328Orientation.signs 1 0x72b5))).map Grid.toRows)
private def box30328_31_gram509_run64 : Option (Grid 12) := box30328_31_gram509_run64Rows.map Grid.ofRows
private theorem box30328_31_gram509_run64_eq : (box30328_31_gram509_run32.bind (run row30328Orientation.signs 1 0x72b5)) = box30328_31_gram509_run64 := by decide +kernel

private theorem box30328_31_gram509_run : box30328_31_gram508_left.bind (run row30328Orientation.signs 65 0x72b5a0b571a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_31_gram509_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x72b5a0b571a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 box30328_31_gram509_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x72b5a0b571a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051 box30328_31_gram509_run32_eq (box30328_31_gram509_run64_eq))

private def box30328_31_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram509_run64 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram509_left : Option (Grid 12) := box30328_31_gram509_leftRows.map Grid.ofRows
private theorem box30328_31_gram509_left_eq : splitChild? row30328Orientation.signs box30328_31_gram509_run64 0 0 0 7 (108857933793623) false = box30328_31_gram509_left := by decide +kernel

private def box30328_31_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram509_run64 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram509_right : Option (Grid 12) := box30328_31_gram509_rightRows.map Grid.ofRows
private theorem box30328_31_gram509_right_eq : splitChild? row30328Orientation.signs box30328_31_gram509_run64 0 0 0 7 (108857933793623) true = box30328_31_gram509_right := by decide +kernel

private def box30328_31_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram509_left.bind (run row30328Orientation.signs 10 0x72a0a051a0b5a172b052b27171b072a071203120))).map Grid.toRows)
private def box30328_31_gram510_run0 : Option (Grid 12) := box30328_31_gram510_run0Rows.map Grid.ofRows
private theorem box30328_31_gram510_run0_eq : (box30328_31_gram509_left.bind (run row30328Orientation.signs 10 0x72a0a051a0b5a172b052b27171b072a071203120)) = box30328_31_gram510_run0 := by decide +kernel

private theorem box30328_31_gram510_run : box30328_31_gram509_left.bind (run row30328Orientation.signs 10 0x72a0a051a0b5a172b052b27171b072a071203120) = box30328_31_gram510_run0 :=
  box30328_31_gram510_run0_eq

private def box30328_31_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram510_run0 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram510_left : Option (Grid 12) := box30328_31_gram510_leftRows.map Grid.ofRows
private theorem box30328_31_gram510_left_eq : splitChild? row30328Orientation.signs box30328_31_gram510_run0 0 0 5 7 (-160472443225627) false = box30328_31_gram510_left := by decide +kernel

private def box30328_31_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram510_run0 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram510_right : Option (Grid 12) := box30328_31_gram510_rightRows.map Grid.ofRows
private theorem box30328_31_gram510_right_eq : splitChild? row30328Orientation.signs box30328_31_gram510_run0 0 0 5 7 (-160472443225627) true = box30328_31_gram510_right := by decide +kernel

private def box30328_31_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram510_left.bind (run row30328Orientation.signs 32 0x852082767685728586758073726380526532873063b882b6876586538052653263b882b68653825386a0823063b853b786738073a853875363a2a6726572a3726372607272a0b37053103210a8b7a2b58753b3a0b2a0317053b7a2b5a372317271b0b3a0b2a072a032a0a37072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram511_run0 : Option (Grid 12) := box30328_31_gram511_run0Rows.map Grid.ofRows
private theorem box30328_31_gram511_run0_eq : (box30328_31_gram510_left.bind (run row30328Orientation.signs 32 0x852082767685728586758073726380526532873063b882b6876586538052653263b882b68653825386a0823063b853b786738073a853875363a2a6726572a3726372607272a0b37053103210a8b7a2b58753b3a0b2a0317053b7a2b5a372317271b0b3a0b2a072a032a0a37072b5a0b571a5b0a5ba75)) = box30328_31_gram511_run0 := by decide +kernel

private def box30328_31_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram511_run0.bind (run row30328Orientation.signs 27 0x852082767685728586758073726380526532873063b882b6876586538052653263b882b68653825386a0823063b853b786738073a853))).map Grid.toRows)
private def box30328_31_gram511_run32 : Option (Grid 12) := box30328_31_gram511_run32Rows.map Grid.ofRows
private theorem box30328_31_gram511_run32_eq : (box30328_31_gram511_run0.bind (run row30328Orientation.signs 27 0x852082767685728586758073726380526532873063b882b6876586538052653263b882b68653825386a0823063b853b786738073a853)) = box30328_31_gram511_run32 := by decide +kernel

private theorem box30328_31_gram511_run : box30328_31_gram510_left.bind (run row30328Orientation.signs 59 0x852082767685728586758073726380526532873063b882b6876586538052653263b882b68653825386a0823063b853b786738073a853875363a2a6726572a3726372607272a0b37053103210a8b7a2b58753b3a0b2a0317053b7a2b5a372317271b0b3a0b2a072a032a0a37072b5a0b571a5b0a5ba75) = box30328_31_gram511_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x852082767685728586758073726380526532873063b882b6876586538052653263b882b68653825386a0823063b853b786738073a853875363a2a6726572a3726372607272a0b37053103210a8b7a2b58753b3a0b2a0317053b7a2b5a372317271b0b3a0b2a072a032a0a37072b5a0b571a5b0a5ba75 box30328_31_gram511_run0_eq (box30328_31_gram511_run32_eq)

def box30328_31_gram511 : Tree 12 := .close 59 0x852082767685728586758073726380526532873063b882b6876586538052653263b882b68653825386a0823063b853b786738073a853875363a2a6726572a3726372607272a0b37053103210a8b7a2b58753b3a0b2a0317053b7a2b5a372317271b0b3a0b2a072a032a0a37072b5a0b571a5b0a5ba75
private theorem box30328_31_gram511_checked : box30328_31_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram510_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram511_run (by decide +kernel)

private def box30328_31_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram510_right.bind (run row30328Orientation.signs 32 0x2076768572856075658370836073726376535382637287628052873276328532653263b882b686538253637265325310321063b88673827372a032a0b3706370317063b8a2b58675b27587656572a37231726072b3a072a032a0a370a0b7b3a7b0a7a2b572b571a5ba75b275a175))).map Grid.toRows)
private def box30328_31_gram512_run0 : Option (Grid 12) := box30328_31_gram512_run0Rows.map Grid.ofRows
private theorem box30328_31_gram512_run0_eq : (box30328_31_gram510_right.bind (run row30328Orientation.signs 32 0x2076768572856075658370836073726376535382637287628052873276328532653263b882b686538253637265325310321063b88673827372a032a0b3706370317063b8a2b58675b27587656572a37231726072b3a072a032a0a370a0b7b3a7b0a7a2b572b571a5ba75b275a175)) = box30328_31_gram512_run0 := by decide +kernel

private def box30328_31_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram512_run0.bind (run row30328Orientation.signs 23 0x2076768572856075658370836073726376535382637287628052873276328532653263b882b68653825363726532))).map Grid.toRows)
private def box30328_31_gram512_run32 : Option (Grid 12) := box30328_31_gram512_run32Rows.map Grid.ofRows
private theorem box30328_31_gram512_run32_eq : (box30328_31_gram512_run0.bind (run row30328Orientation.signs 23 0x2076768572856075658370836073726376535382637287628052873276328532653263b882b68653825363726532)) = box30328_31_gram512_run32 := by decide +kernel

private theorem box30328_31_gram512_run : box30328_31_gram510_right.bind (run row30328Orientation.signs 55 0x2076768572856075658370836073726376535382637287628052873276328532653263b882b686538253637265325310321063b88673827372a032a0b3706370317063b8a2b58675b27587656572a37231726072b3a072a032a0a370a0b7b3a7b0a7a2b572b571a5ba75b275a175) = box30328_31_gram512_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x2076768572856075658370836073726376535382637287628052873276328532653263b882b686538253637265325310321063b88673827372a032a0b3706370317063b8a2b58675b27587656572a37231726072b3a072a032a0a370a0b7b3a7b0a7a2b572b571a5ba75b275a175 box30328_31_gram512_run0_eq (box30328_31_gram512_run32_eq)

def box30328_31_gram512 : Tree 12 := .close 55 0x2076768572856075658370836073726376535382637287628052873276328532653263b882b686538253637265325310321063b88673827372a032a0b3706370317063b8a2b58675b27587656572a37231726072b3a072a032a0a370a0b7b3a7b0a7a2b572b571a5ba75b275a175
private theorem box30328_31_gram512_checked : box30328_31_gram512.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram510_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram512_run (by decide +kernel)

def box30328_31_gram510 : Tree 12 := .split 10 0x72a0a051a0b5a172b052b27171b072a071203120 5 7 (-160472443225627) box30328_31_gram511 box30328_31_gram512
private theorem box30328_31_gram510_checked : box30328_31_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram509_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram510_run box30328_31_gram510_left_eq box30328_31_gram510_right_eq box30328_31_gram511_checked box30328_31_gram512_checked

private def box30328_31_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram509_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0b0a5a051a1b0a37072303120))).map Grid.toRows)
private def box30328_31_gram513_run0 : Option (Grid 12) := box30328_31_gram513_run0Rows.map Grid.ofRows
private theorem box30328_31_gram513_run0_eq : (box30328_31_gram509_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0b0a5a051a1b0a37072303120)) = box30328_31_gram513_run0 := by decide +kernel

private def box30328_31_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram513_run0.bind (run row30328Orientation.signs 10 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5))).map Grid.toRows)
private def box30328_31_gram513_run32 : Option (Grid 12) := box30328_31_gram513_run32Rows.map Grid.ofRows
private theorem box30328_31_gram513_run32_eq : (box30328_31_gram513_run0.bind (run row30328Orientation.signs 10 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5)) = box30328_31_gram513_run32 := by decide +kernel

private theorem box30328_31_gram513_run : box30328_31_gram509_right.bind (run row30328Orientation.signs 42 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0b0a5a051a1b0a37072303120) = box30328_31_gram513_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0b0a5a051a1b0a37072303120 box30328_31_gram513_run0_eq (box30328_31_gram513_run32_eq)

private def box30328_31_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram513_run32 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram513_left : Option (Grid 12) := box30328_31_gram513_leftRows.map Grid.ofRows
private theorem box30328_31_gram513_left_eq : splitChild? row30328Orientation.signs box30328_31_gram513_run32 0 0 5 7 (-160472443225627) false = box30328_31_gram513_left := by decide +kernel

private def box30328_31_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram513_run32 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram513_right : Option (Grid 12) := box30328_31_gram513_rightRows.map Grid.ofRows
private theorem box30328_31_gram513_right_eq : splitChild? row30328Orientation.signs box30328_31_gram513_run32 0 0 5 7 (-160472443225627) true = box30328_31_gram513_right := by decide +kernel

private def box30328_31_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram513_left.bind (run row30328Orientation.signs 32 0x65206587876560738730652063b8807360738653805287b0652063b882b66073865382538052637063b882b686a0825082308073a8538753a67232a0a8b7a3b753b78753b37053b76052b3a06572a37272a032a0a2b5a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram514_run0 : Option (Grid 12) := box30328_31_gram514_run0Rows.map Grid.ofRows
private theorem box30328_31_gram514_run0_eq : (box30328_31_gram513_left.bind (run row30328Orientation.signs 32 0x65206587876560738730652063b8807360738653805287b0652063b882b66073865382538052637063b882b686a0825082308073a8538753a67232a0a8b7a3b753b78753b37053b76052b3a06572a37272a032a0a2b5a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5ba75)) = box30328_31_gram514_run0 := by decide +kernel

private def box30328_31_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram514_run0.bind (run row30328Orientation.signs 21 0x65206587876560738730652063b8807360738653805287b0652063b882b66073865382538052637063b8))).map Grid.toRows)
private def box30328_31_gram514_run32 : Option (Grid 12) := box30328_31_gram514_run32Rows.map Grid.ofRows
private theorem box30328_31_gram514_run32_eq : (box30328_31_gram514_run0.bind (run row30328Orientation.signs 21 0x65206587876560738730652063b8807360738653805287b0652063b882b66073865382538052637063b8)) = box30328_31_gram514_run32 := by decide +kernel

private theorem box30328_31_gram514_run : box30328_31_gram513_left.bind (run row30328Orientation.signs 53 0x65206587876560738730652063b8807360738653805287b0652063b882b66073865382538052637063b882b686a0825082308073a8538753a67232a0a8b7a3b753b78753b37053b76052b3a06572a37272a032a0a2b5a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5ba75) = box30328_31_gram514_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x65206587876560738730652063b8807360738653805287b0652063b882b66073865382538052637063b882b686a0825082308073a8538753a67232a0a8b7a3b753b78753b37053b76052b3a06572a37272a032a0a2b5a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5ba75 box30328_31_gram514_run0_eq (box30328_31_gram514_run32_eq)

def box30328_31_gram514 : Tree 12 := .close 53 0x65206587876560738730652063b8807360738653805287b0652063b882b66073865382538052637063b882b686a0825082308073a8538753a67232a0a8b7a3b753b78753b37053b76052b3a06572a37272a032a0a2b5a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5ba75
private theorem box30328_31_gram514_checked : box30328_31_gram514.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram513_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram514_run (by decide +kernel)

private def box30328_31_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram513_right.bind (run row30328Orientation.signs 32 0x652065878765607387326532873063b882b6865380526532b37063b882b68673807387536372b3a082305310321063b8a3b786a0b3a03170a3b7a8758073a8538753a6723172605271b0b3a032a05310a8b7a3b753b7875365723172b3a072a05310a3b753b7a2b5a0b5b1a571a5b0a53172b052a051a1b071b0b3a0b2a072a032a0a3b7b3a7a2b5a0b571a5b0a5ba75b052a051a1b0b3a0b2a0))).map Grid.toRows)
private def box30328_31_gram515_run0 : Option (Grid 12) := box30328_31_gram515_run0Rows.map Grid.ofRows
private theorem box30328_31_gram515_run0_eq : (box30328_31_gram513_right.bind (run row30328Orientation.signs 32 0x652065878765607387326532873063b882b6865380526532b37063b882b68673807387536372b3a082305310321063b8a3b786a0b3a03170a3b7a8758073a8538753a6723172605271b0b3a032a05310a8b7a3b753b7875365723172b3a072a05310a3b753b7a2b5a0b5b1a571a5b0a53172b052a051a1b071b0b3a0b2a072a032a0a3b7b3a7a2b5a0b571a5b0a5ba75b052a051a1b0b3a0b2a0)) = box30328_31_gram515_run0 := by decide +kernel

private def box30328_31_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram515_run0.bind (run row30328Orientation.signs 32 0x652065878765607387326532873063b882b6865380526532b37063b882b68673807387536372b3a082305310321063b8a3b786a0b3a03170a3b7a8758073a8538753a6723172605271b0b3a032a05310a8b7a3b753b787536572))).map Grid.toRows)
private def box30328_31_gram515_run32 : Option (Grid 12) := box30328_31_gram515_run32Rows.map Grid.ofRows
private theorem box30328_31_gram515_run32_eq : (box30328_31_gram515_run0.bind (run row30328Orientation.signs 32 0x652065878765607387326532873063b882b6865380526532b37063b882b68673807387536372b3a082305310321063b8a3b786a0b3a03170a3b7a8758073a8538753a6723172605271b0b3a032a05310a8b7a3b753b787536572)) = box30328_31_gram515_run32 := by decide +kernel

private def box30328_31_gram515_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram515_run32.bind (run row30328Orientation.signs 13 0x652065878765607387326532873063b882b6865380526532b370))).map Grid.toRows)
private def box30328_31_gram515_run64 : Option (Grid 12) := box30328_31_gram515_run64Rows.map Grid.ofRows
private theorem box30328_31_gram515_run64_eq : (box30328_31_gram515_run32.bind (run row30328Orientation.signs 13 0x652065878765607387326532873063b882b6865380526532b370)) = box30328_31_gram515_run64 := by decide +kernel

private theorem box30328_31_gram515_run : box30328_31_gram513_right.bind (run row30328Orientation.signs 77 0x652065878765607387326532873063b882b6865380526532b37063b882b68673807387536372b3a082305310321063b8a3b786a0b3a03170a3b7a8758073a8538753a6723172605271b0b3a032a05310a8b7a3b753b7875365723172b3a072a05310a3b753b7a2b5a0b5b1a571a5b0a53172b052a051a1b071b0b3a0b2a072a032a0a3b7b3a7a2b5a0b571a5b0a5ba75b052a051a1b0b3a0b2a0) = box30328_31_gram515_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x652065878765607387326532873063b882b6865380526532b37063b882b68673807387536372b3a082305310321063b8a3b786a0b3a03170a3b7a8758073a8538753a6723172605271b0b3a032a05310a8b7a3b753b7875365723172b3a072a05310a3b753b7a2b5a0b5b1a571a5b0a53172b052a051a1b071b0b3a0b2a072a032a0a3b7b3a7a2b5a0b571a5b0a5ba75b052a051a1b0b3a0b2a0 box30328_31_gram515_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x652065878765607387326532873063b882b6865380526532b37063b882b68673807387536372b3a082305310321063b8a3b786a0b3a03170a3b7a8758073a8538753a6723172605271b0b3a032a05310a8b7a3b753b787536572 box30328_31_gram515_run32_eq (box30328_31_gram515_run64_eq))

def box30328_31_gram515 : Tree 12 := .close 77 0x652065878765607387326532873063b882b6865380526532b37063b882b68673807387536372b3a082305310321063b8a3b786a0b3a03170a3b7a8758073a8538753a6723172605271b0b3a032a05310a8b7a3b753b7875365723172b3a072a05310a3b753b7a2b5a0b5b1a571a5b0a53172b052a051a1b071b0b3a0b2a072a032a0a3b7b3a7a2b5a0b571a5b0a5ba75b052a051a1b0b3a0b2a0
private theorem box30328_31_gram515_checked : box30328_31_gram515.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram513_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram515_run (by decide +kernel)

def box30328_31_gram513 : Tree 12 := .split 42 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0b0a5a051a1b0a37072303120 5 7 (-160472443225627) box30328_31_gram514 box30328_31_gram515
private theorem box30328_31_gram513_checked : box30328_31_gram513.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram509_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram513_run box30328_31_gram513_left_eq box30328_31_gram513_right_eq box30328_31_gram514_checked box30328_31_gram515_checked

def box30328_31_gram509 : Tree 12 := .split 65 0x72b5a0b571a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (108857933793623) box30328_31_gram510 box30328_31_gram513
private theorem box30328_31_gram509_checked : box30328_31_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram508_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram509_run box30328_31_gram509_left_eq box30328_31_gram509_right_eq box30328_31_gram510_checked box30328_31_gram513_checked

private def box30328_31_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram508_right.bind (run row30328Orientation.signs 22 0x6372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_31_gram516_run0 : Option (Grid 12) := box30328_31_gram516_run0Rows.map Grid.ofRows
private theorem box30328_31_gram516_run0_eq : (box30328_31_gram508_right.bind (run row30328Orientation.signs 22 0x6372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150)) = box30328_31_gram516_run0 := by decide +kernel

private theorem box30328_31_gram516_run : box30328_31_gram508_right.bind (run row30328Orientation.signs 22 0x6372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150) = box30328_31_gram516_run0 :=
  box30328_31_gram516_run0_eq

private def box30328_31_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram516_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram516_left : Option (Grid 12) := box30328_31_gram516_leftRows.map Grid.ofRows
private theorem box30328_31_gram516_left_eq : splitChild? row30328Orientation.signs box30328_31_gram516_run0 0 0 0 7 (108857933793623) false = box30328_31_gram516_left := by decide +kernel

private def box30328_31_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram516_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram516_right : Option (Grid 12) := box30328_31_gram516_rightRows.map Grid.ofRows
private theorem box30328_31_gram516_right_eq : splitChild? row30328Orientation.signs box30328_31_gram516_run0 0 0 0 7 (108857933793623) true = box30328_31_gram516_right := by decide +kernel

private def box30328_31_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram516_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_31_gram517_run0 : Option (Grid 12) := box30328_31_gram517_run0Rows.map Grid.ofRows
private theorem box30328_31_gram517_run0_eq : (box30328_31_gram516_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_31_gram517_run0 := by decide +kernel

private theorem box30328_31_gram517_run : box30328_31_gram516_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_31_gram517_run0 :=
  box30328_31_gram517_run0_eq

private def box30328_31_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram517_run0 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram517_left : Option (Grid 12) := box30328_31_gram517_leftRows.map Grid.ofRows
private theorem box30328_31_gram517_left_eq : splitChild? row30328Orientation.signs box30328_31_gram517_run0 0 0 5 7 (-160472443225627) false = box30328_31_gram517_left := by decide +kernel

private def box30328_31_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram517_run0 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram517_right : Option (Grid 12) := box30328_31_gram517_rightRows.map Grid.ofRows
private theorem box30328_31_gram517_right_eq : splitChild? row30328Orientation.signs box30328_31_gram517_run0 0 0 5 7 (-160472443225627) true = box30328_31_gram517_right := by decide +kernel

private def box30328_31_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram517_left.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5867382536572a3728052b3a0b2a072a032a0637063b882b6a2b5a0b5a372b0526052a051a1b086a065a0b3a0b2a072a032a0a370a2b5a0b5b1a5b0a5a8538253a6726572b0526052a051a8b0a1b0b2a082a072a032a0a370a2b5a0b5b1a5b0a5a8536572b052a051a1b0b2a08230a8b772b5a0b5b0a5ba758073875353707250))).map Grid.toRows)
private def box30328_31_gram518_run0 : Option (Grid 12) := box30328_31_gram518_run0Rows.map Grid.ofRows
private theorem box30328_31_gram518_run0_eq : (box30328_31_gram517_left.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5867382536572a3728052b3a0b2a072a032a0637063b882b6a2b5a0b5a372b0526052a051a1b086a065a0b3a0b2a072a032a0a370a2b5a0b5b1a5b0a5a8538253a6726572b0526052a051a8b0a1b0b2a082a072a032a0a370a2b5a0b5b1a5b0a5a8536572b052a051a1b0b2a08230a8b772b5a0b5b0a5ba758073875353707250)) = box30328_31_gram518_run0 := by decide +kernel

private def box30328_31_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram518_run0.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5867382536572a3728052b3a0b2a072a032a0637063b882b6a2b5a0b5a372b0526052a051a1b086a065a0b3a0b2a072a032a0a370a2b5a0b5b1a5b0a5a8538253))).map Grid.toRows)
private def box30328_31_gram518_run32 : Option (Grid 12) := box30328_31_gram518_run32Rows.map Grid.ofRows
private theorem box30328_31_gram518_run32_eq : (box30328_31_gram518_run0.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5867382536572a3728052b3a0b2a072a032a0637063b882b6a2b5a0b5a372b0526052a051a1b086a065a0b3a0b2a072a032a0a370a2b5a0b5b1a5b0a5a8538253)) = box30328_31_gram518_run32 := by decide +kernel

private def box30328_31_gram518_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram518_run32.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5))).map Grid.toRows)
private def box30328_31_gram518_run64 : Option (Grid 12) := box30328_31_gram518_run64Rows.map Grid.ofRows
private theorem box30328_31_gram518_run64_eq : (box30328_31_gram518_run32.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5)) = box30328_31_gram518_run64 := by decide +kernel

private def box30328_31_gram518_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram518_run64.bind (run row30328Orientation.signs 14 0x87608730763063b8b387807360738052605287b086b08250873063b8))).map Grid.toRows)
private def box30328_31_gram518_run96 : Option (Grid 12) := box30328_31_gram518_run96Rows.map Grid.ofRows
private theorem box30328_31_gram518_run96_eq : (box30328_31_gram518_run64.bind (run row30328Orientation.signs 14 0x87608730763063b8b387807360738052605287b086b08250873063b8)) = box30328_31_gram518_run96 := by decide +kernel

private theorem box30328_31_gram518_run : box30328_31_gram517_left.bind (run row30328Orientation.signs 110 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5867382536572a3728052b3a0b2a072a032a0637063b882b6a2b5a0b5a372b0526052a051a1b086a065a0b3a0b2a072a032a0a370a2b5a0b5b1a5b0a5a8538253a6726572b0526052a051a8b0a1b0b2a082a072a032a0a370a2b5a0b5b1a5b0a5a8536572b052a051a1b0b2a08230a8b772b5a0b5b0a5ba758073875353707250) = box30328_31_gram518_run96 :=
  run_from_eq row30328Orientation.signs 32 78 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5867382536572a3728052b3a0b2a072a032a0637063b882b6a2b5a0b5a372b0526052a051a1b086a065a0b3a0b2a072a032a0a370a2b5a0b5b1a5b0a5a8538253a6726572b0526052a051a8b0a1b0b2a082a072a032a0a370a2b5a0b5b1a5b0a5a8536572b052a051a1b0b2a08230a8b772b5a0b5b0a5ba758073875353707250 box30328_31_gram518_run0_eq (run_from_eq row30328Orientation.signs 32 46 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5867382536572a3728052b3a0b2a072a032a0637063b882b6a2b5a0b5a372b0526052a051a1b086a065a0b3a0b2a072a032a0a370a2b5a0b5b1a5b0a5a8538253 box30328_31_gram518_run32_eq (run_from_eq row30328Orientation.signs 32 14 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5 box30328_31_gram518_run64_eq (box30328_31_gram518_run96_eq)))

def box30328_31_gram518 : Tree 12 := .close 110 0x87608730763063b8b387807360738052605287b086b08250873063b8658782b68073b0528052605287b086b065a0b3a086708250873082b68073a372805287b08670873082b68673807382538052605287b032a063b882b6a2b5b0a5867382536572a3728052b3a0b2a072a032a0637063b882b6a2b5a0b5a372b0526052a051a1b086a065a0b3a0b2a072a032a0a370a2b5a0b5b1a5b0a5a8538253a6726572b0526052a051a8b0a1b0b2a082a072a032a0a370a2b5a0b5b1a5b0a5a8536572b052a051a1b0b2a08230a8b772b5a0b5b0a5ba758073875353707250
private theorem box30328_31_gram518_checked : box30328_31_gram518.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram517_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram518_run (by decide +kernel)

private def box30328_31_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram517_right.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b8658786758765805287326532b3a0873063b882b686738253a372b0528052a051a1b0b3a0b2a072a063b882b6a2b5a0b5b1a58673827380738753b3a263a26572a372b052b2a072a0637053103210a2b5317031726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram519_run0 : Option (Grid 12) := box30328_31_gram519_run0Rows.map Grid.ofRows
private theorem box30328_31_gram519_run0_eq : (box30328_31_gram517_right.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b8658786758765805287326532b3a0873063b882b686738253a372b0528052a051a1b0b3a0b2a072a063b882b6a2b5a0b5b1a58673827380738753b3a263a26572a372b052b2a072a0637053103210a2b5317031726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_31_gram519_run0 := by decide +kernel

private def box30328_31_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram519_run0.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b8658786758765805287326532b3a0873063b882b686738253a372b0528052a051a1b0b3a0b2a072a063b882b6a2b5a0b5b1a58673))).map Grid.toRows)
private def box30328_31_gram519_run32 : Option (Grid 12) := box30328_31_gram519_run32Rows.map Grid.ofRows
private theorem box30328_31_gram519_run32_eq : (box30328_31_gram519_run0.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b8658786758765805287326532b3a0873063b882b686738253a372b0528052a051a1b0b3a0b2a072a063b882b6a2b5a0b5b1a58673)) = box30328_31_gram519_run32 := by decide +kernel

private def box30328_31_gram519_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram519_run32.bind (run row30328Orientation.signs 2 0x65206587))).map Grid.toRows)
private def box30328_31_gram519_run64 : Option (Grid 12) := box30328_31_gram519_run64Rows.map Grid.ofRows
private theorem box30328_31_gram519_run64_eq : (box30328_31_gram519_run32.bind (run row30328Orientation.signs 2 0x65206587)) = box30328_31_gram519_run64 := by decide +kernel

private theorem box30328_31_gram519_run : box30328_31_gram517_right.bind (run row30328Orientation.signs 66 0x652065878765607360526532873063b8658786758765805287326532b3a0873063b882b686738253a372b0528052a051a1b0b3a0b2a072a063b882b6a2b5a0b5b1a58673827380738753b3a263a26572a372b052b2a072a0637053103210a2b5317031726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75) = box30328_31_gram519_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x652065878765607360526532873063b8658786758765805287326532b3a0873063b882b686738253a372b0528052a051a1b0b3a0b2a072a063b882b6a2b5a0b5b1a58673827380738753b3a263a26572a372b052b2a072a0637053103210a2b5317031726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75 box30328_31_gram519_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x652065878765607360526532873063b8658786758765805287326532b3a0873063b882b686738253a372b0528052a051a1b0b3a0b2a072a063b882b6a2b5a0b5b1a58673 box30328_31_gram519_run32_eq (box30328_31_gram519_run64_eq))

def box30328_31_gram519 : Tree 12 := .close 66 0x652065878765607360526532873063b8658786758765805287326532b3a0873063b882b686738253a372b0528052a051a1b0b3a0b2a072a063b882b6a2b5a0b5b1a58673827380738753b3a263a26572a372b052b2a072a0637053103210a2b5317031726072b052a051a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_31_gram519_checked : box30328_31_gram519.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram517_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram519_run (by decide +kernel)

def box30328_31_gram517 : Tree 12 := .split 1 0x72a0 5 7 (-160472443225627) box30328_31_gram518 box30328_31_gram519
private theorem box30328_31_gram517_checked : box30328_31_gram517.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram516_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram517_run box30328_31_gram517_left_eq box30328_31_gram517_right_eq box30328_31_gram518_checked box30328_31_gram519_checked

private def box30328_31_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram516_right.bind (run row30328Orientation.signs 11 0x60528230a8b7a07380738753a6726572537072507230))).map Grid.toRows)
private def box30328_31_gram520_run0 : Option (Grid 12) := box30328_31_gram520_run0Rows.map Grid.ofRows
private theorem box30328_31_gram520_run0_eq : (box30328_31_gram516_right.bind (run row30328Orientation.signs 11 0x60528230a8b7a07380738753a6726572537072507230)) = box30328_31_gram520_run0 := by decide +kernel

private theorem box30328_31_gram520_run : box30328_31_gram516_right.bind (run row30328Orientation.signs 11 0x60528230a8b7a07380738753a6726572537072507230) = box30328_31_gram520_run0 :=
  box30328_31_gram520_run0_eq

private def box30328_31_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram520_run0 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram520_left : Option (Grid 12) := box30328_31_gram520_leftRows.map Grid.ofRows
private theorem box30328_31_gram520_left_eq : splitChild? row30328Orientation.signs box30328_31_gram520_run0 0 0 5 7 (-160472443225627) false = box30328_31_gram520_left := by decide +kernel

private def box30328_31_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram520_run0 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram520_right : Option (Grid 12) := box30328_31_gram520_rightRows.map Grid.ofRows
private theorem box30328_31_gram520_right_eq : splitChild? row30328Orientation.signs box30328_31_gram520_run0 0 0 5 7 (-160472443225627) true = box30328_31_gram520_right := by decide +kernel

private def box30328_31_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram520_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram521_run0 : Option (Grid 12) := box30328_31_gram521_run0Rows.map Grid.ofRows
private theorem box30328_31_gram521_run0_eq : (box30328_31_gram520_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram521_run0 := by decide +kernel

private theorem box30328_31_gram521_run : box30328_31_gram520_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram521_run0 :=
  box30328_31_gram521_run0_eq

def box30328_31_gram521 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram521_checked : box30328_31_gram521.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram520_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram521_run (by decide +kernel)

private def box30328_31_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram520_right.bind (run row30328Orientation.signs 32 0x763063b860b8b38780b68073605287b086b08670873065878073b0528052605287b0b2a0873082b6805286a082b68253a8b086a082a032a0a37065a7b3a7a2b5a0b5b0a5ba75a8758073a85387535370))).map Grid.toRows)
private def box30328_31_gram522_run0 : Option (Grid 12) := box30328_31_gram522_run0Rows.map Grid.ofRows
private theorem box30328_31_gram522_run0_eq : (box30328_31_gram520_right.bind (run row30328Orientation.signs 32 0x763063b860b8b38780b68073605287b086b08670873065878073b0528052605287b0b2a0873082b6805286a082b68253a8b086a082a032a0a37065a7b3a7a2b5a0b5b0a5ba75a8758073a85387535370)) = box30328_31_gram522_run0 := by decide +kernel

private def box30328_31_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram522_run0.bind (run row30328Orientation.signs 8 0x763063b860b8b38780b68073605287b0))).map Grid.toRows)
private def box30328_31_gram522_run32 : Option (Grid 12) := box30328_31_gram522_run32Rows.map Grid.ofRows
private theorem box30328_31_gram522_run32_eq : (box30328_31_gram522_run0.bind (run row30328Orientation.signs 8 0x763063b860b8b38780b68073605287b0)) = box30328_31_gram522_run32 := by decide +kernel

private theorem box30328_31_gram522_run : box30328_31_gram520_right.bind (run row30328Orientation.signs 40 0x763063b860b8b38780b68073605287b086b08670873065878073b0528052605287b0b2a0873082b6805286a082b68253a8b086a082a032a0a37065a7b3a7a2b5a0b5b0a5ba75a8758073a85387535370) = box30328_31_gram522_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x763063b860b8b38780b68073605287b086b08670873065878073b0528052605287b0b2a0873082b6805286a082b68253a8b086a082a032a0a37065a7b3a7a2b5a0b5b0a5ba75a8758073a85387535370 box30328_31_gram522_run0_eq (box30328_31_gram522_run32_eq)

def box30328_31_gram522 : Tree 12 := .close 40 0x763063b860b8b38780b68073605287b086b08670873065878073b0528052605287b0b2a0873082b6805286a082b68253a8b086a082a032a0a37065a7b3a7a2b5a0b5b0a5ba75a8758073a85387535370
private theorem box30328_31_gram522_checked : box30328_31_gram522.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram520_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram522_run (by decide +kernel)

def box30328_31_gram520 : Tree 12 := .split 11 0x60528230a8b7a07380738753a6726572537072507230 5 7 (-160472443225627) box30328_31_gram521 box30328_31_gram522
private theorem box30328_31_gram520_checked : box30328_31_gram520.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram516_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram520_run box30328_31_gram520_left_eq box30328_31_gram520_right_eq box30328_31_gram521_checked box30328_31_gram522_checked

def box30328_31_gram516 : Tree 12 := .split 22 0x6372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150 0 7 (108857933793623) box30328_31_gram517 box30328_31_gram520
private theorem box30328_31_gram516_checked : box30328_31_gram516.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram508_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram516_run box30328_31_gram516_left_eq box30328_31_gram516_right_eq box30328_31_gram517_checked box30328_31_gram520_checked

def box30328_31_gram508 : Tree 12 := .split 2 0xb2a5ba75 0 5 (153676122173985) box30328_31_gram509 box30328_31_gram516
theorem box30328_31_gram508_checked : box30328_31_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram507_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram508_run box30328_31_gram508_left_eq box30328_31_gram508_right_eq box30328_31_gram509_checked box30328_31_gram516_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
