module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram286_right.bind (run row19941Orientation.signs 5 0xa2b5a5b4b251b051b731))).map Grid.toRows)
private def box19941_26_gram300_run0 : Option (Grid 12) := box19941_26_gram300_run0Rows.map Grid.ofRows
private theorem box19941_26_gram300_run0_eq : (box19941_26_gram286_right.bind (run row19941Orientation.signs 5 0xa2b5a5b4b251b051b731)) = box19941_26_gram300_run0 := by decide +kernel

private theorem box19941_26_gram300_run : box19941_26_gram286_right.bind (run row19941Orientation.signs 5 0xa2b5a5b4b251b051b731) = box19941_26_gram300_run0 :=
  box19941_26_gram300_run0_eq

private def box19941_26_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram300_run0 0 0 3 11 (-106910469005981) false).map Grid.toRows)
private def box19941_26_gram300_left : Option (Grid 12) := box19941_26_gram300_leftRows.map Grid.ofRows
private theorem box19941_26_gram300_left_eq : splitChild? row19941Orientation.signs box19941_26_gram300_run0 0 0 3 11 (-106910469005981) false = box19941_26_gram300_left := by decide +kernel

private def box19941_26_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram300_run0 0 0 3 11 (-106910469005981) true).map Grid.toRows)
private def box19941_26_gram300_right : Option (Grid 12) := box19941_26_gram300_rightRows.map Grid.ofRows
private theorem box19941_26_gram300_right_eq : splitChild? row19941Orientation.signs box19941_26_gram300_run0 0 0 3 11 (-106910469005981) true = box19941_26_gram300_right := by decide +kernel

private def box19941_26_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram300_left.bind (run row19941Orientation.signs 13 0x60526532652063208073605250b170b3b073708187b381b3b731))).map Grid.toRows)
private def box19941_26_gram301_run0 : Option (Grid 12) := box19941_26_gram301_run0Rows.map Grid.ofRows
private theorem box19941_26_gram301_run0_eq : (box19941_26_gram300_left.bind (run row19941Orientation.signs 13 0x60526532652063208073605250b170b3b073708187b381b3b731)) = box19941_26_gram301_run0 := by decide +kernel

private theorem box19941_26_gram301_run : box19941_26_gram300_left.bind (run row19941Orientation.signs 13 0x60526532652063208073605250b170b3b073708187b381b3b731) = box19941_26_gram301_run0 :=
  box19941_26_gram301_run0_eq

private def box19941_26_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram301_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram301_left : Option (Grid 12) := box19941_26_gram301_leftRows.map Grid.ofRows
private theorem box19941_26_gram301_left_eq : splitChild? row19941Orientation.signs box19941_26_gram301_run0 0 0 4 11 (61637225061036) false = box19941_26_gram301_left := by decide +kernel

private def box19941_26_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram301_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram301_right : Option (Grid 12) := box19941_26_gram301_rightRows.map Grid.ofRows
private theorem box19941_26_gram301_right_eq : splitChild? row19941Orientation.signs box19941_26_gram301_run0 0 0 4 11 (61637225061036) true = box19941_26_gram301_right := by decide +kernel

private def box19941_26_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram301_left.bind (run row19941Orientation.signs 29 0xb6a7a0b460b4b67184b0a6306120b6a760b4b671a341403164b0a63063206120b6a7a6532153b6714351a051a341534143baa5b4a1b454b143b1))).map Grid.toRows)
private def box19941_26_gram302_run0 : Option (Grid 12) := box19941_26_gram302_run0Rows.map Grid.ofRows
private theorem box19941_26_gram302_run0_eq : (box19941_26_gram301_left.bind (run row19941Orientation.signs 29 0xb6a7a0b460b4b67184b0a6306120b6a760b4b671a341403164b0a63063206120b6a7a6532153b6714351a051a341534143baa5b4a1b454b143b1)) = box19941_26_gram302_run0 := by decide +kernel

private theorem box19941_26_gram302_run : box19941_26_gram301_left.bind (run row19941Orientation.signs 29 0xb6a7a0b460b4b67184b0a6306120b6a760b4b671a341403164b0a63063206120b6a7a6532153b6714351a051a341534143baa5b4a1b454b143b1) = box19941_26_gram302_run0 :=
  box19941_26_gram302_run0_eq

private def box19941_26_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram302_run0 0 0 1 11 (89933002526626) false).map Grid.toRows)
private def box19941_26_gram302_left : Option (Grid 12) := box19941_26_gram302_leftRows.map Grid.ofRows
private theorem box19941_26_gram302_left_eq : splitChild? row19941Orientation.signs box19941_26_gram302_run0 0 0 1 11 (89933002526626) false = box19941_26_gram302_left := by decide +kernel

private def box19941_26_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram302_run0 0 0 1 11 (89933002526626) true).map Grid.toRows)
private def box19941_26_gram302_right : Option (Grid 12) := box19941_26_gram302_rightRows.map Grid.ofRows
private theorem box19941_26_gram302_right_eq : splitChild? row19941Orientation.signs box19941_26_gram302_run0 0 0 1 11 (89933002526626) true = box19941_26_gram302_right := by decide +kernel

private def box19941_26_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram302_left.bind (run row19941Orientation.signs 21 0xb6a7a630632060b4a3415341403184b0b6714351a05171baa5b4a1b4605254b150b1b051b73161203210))).map Grid.toRows)
private def box19941_26_gram303_run0 : Option (Grid 12) := box19941_26_gram303_run0Rows.map Grid.ofRows
private theorem box19941_26_gram303_run0_eq : (box19941_26_gram302_left.bind (run row19941Orientation.signs 21 0xb6a7a630632060b4a3415341403184b0b6714351a05171baa5b4a1b4605254b150b1b051b73161203210)) = box19941_26_gram303_run0 := by decide +kernel

private theorem box19941_26_gram303_run : box19941_26_gram302_left.bind (run row19941Orientation.signs 21 0xb6a7a630632060b4a3415341403184b0b6714351a05171baa5b4a1b4605254b150b1b051b73161203210) = box19941_26_gram303_run0 :=
  box19941_26_gram303_run0_eq

private def box19941_26_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram303_run0 0 0 3 11 (-112569624499099) false).map Grid.toRows)
private def box19941_26_gram303_left : Option (Grid 12) := box19941_26_gram303_leftRows.map Grid.ofRows
private theorem box19941_26_gram303_left_eq : splitChild? row19941Orientation.signs box19941_26_gram303_run0 0 0 3 11 (-112569624499099) false = box19941_26_gram303_left := by decide +kernel

private def box19941_26_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram303_run0 0 0 3 11 (-112569624499099) true).map Grid.toRows)
private def box19941_26_gram303_right : Option (Grid 12) := box19941_26_gram303_rightRows.map Grid.ofRows
private theorem box19941_26_gram303_right_eq : splitChild? row19941Orientation.signs box19941_26_gram303_run0 0 0 3 11 (-112569624499099) true = box19941_26_gram303_right := by decide +kernel

private def box19941_26_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram303_left.bind (run row19941Orientation.signs 32 0x8094906292b184b0b9809076b26560b4b974917480736052653250b197819041403164b074ba43ba71ba918487b381b370b3b073a3b163b143b1b671b251b731b0316120))).map Grid.toRows)
private def box19941_26_gram304_run0 : Option (Grid 12) := box19941_26_gram304_run0Rows.map Grid.ofRows
private theorem box19941_26_gram304_run0_eq : (box19941_26_gram303_left.bind (run row19941Orientation.signs 32 0x8094906292b184b0b9809076b26560b4b974917480736052653250b197819041403164b074ba43ba71ba918487b381b370b3b073a3b163b143b1b671b251b731b0316120)) = box19941_26_gram304_run0 := by decide +kernel

private def box19941_26_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram304_run0.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_26_gram304_run32 : Option (Grid 12) := box19941_26_gram304_run32Rows.map Grid.ofRows
private theorem box19941_26_gram304_run32_eq : (box19941_26_gram304_run0.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_26_gram304_run32 := by decide +kernel

private theorem box19941_26_gram304_run : box19941_26_gram303_left.bind (run row19941Orientation.signs 34 0x8094906292b184b0b9809076b26560b4b974917480736052653250b197819041403164b074ba43ba71ba918487b381b370b3b073a3b163b143b1b671b251b731b0316120) = box19941_26_gram304_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x8094906292b184b0b9809076b26560b4b974917480736052653250b197819041403164b074ba43ba71ba918487b381b370b3b073a3b163b143b1b671b251b731b0316120 box19941_26_gram304_run0_eq (box19941_26_gram304_run32_eq)

def box19941_26_gram304 : Tree 12 := .close 34 0x8094906292b184b0b9809076b26560b4b974917480736052653250b197819041403164b074ba43ba71ba918487b381b370b3b073a3b163b143b1b671b251b731b0316120
private theorem box19941_26_gram304_checked : box19941_26_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram303_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram304_run (by decide +kernel)

private def box19941_26_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram303_right.bind (run row19941Orientation.signs 32 0xb84184908130809490849062605292b1b980b940b26560b49184b6549062653292b1b251904184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b0732153))).map Grid.toRows)
private def box19941_26_gram305_run0 : Option (Grid 12) := box19941_26_gram305_run0Rows.map Grid.ofRows
private theorem box19941_26_gram305_run0_eq : (box19941_26_gram303_right.bind (run row19941Orientation.signs 32 0xb84184908130809490849062605292b1b980b940b26560b49184b6549062653292b1b251904184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b0732153)) = box19941_26_gram305_run0 := by decide +kernel

private def box19941_26_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram305_run0.bind (run row19941Orientation.signs 22 0xb84184908130809490849062605292b1b980b940b26560b49184b6549062653292b1b251904184b064b0b980))).map Grid.toRows)
private def box19941_26_gram305_run32 : Option (Grid 12) := box19941_26_gram305_run32Rows.map Grid.ofRows
private theorem box19941_26_gram305_run32_eq : (box19941_26_gram305_run0.bind (run row19941Orientation.signs 22 0xb84184908130809490849062605292b1b980b940b26560b49184b6549062653292b1b251904184b064b0b980)) = box19941_26_gram305_run32 := by decide +kernel

private theorem box19941_26_gram305_run : box19941_26_gram303_right.bind (run row19941Orientation.signs 54 0xb84184908130809490849062605292b1b980b940b26560b49184b6549062653292b1b251904184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b0732153) = box19941_26_gram305_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0xb84184908130809490849062605292b1b980b940b26560b49184b6549062653292b1b251904184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b0732153 box19941_26_gram305_run0_eq (box19941_26_gram305_run32_eq)

def box19941_26_gram305 : Tree 12 := .close 54 0xb84184908130809490849062605292b1b980b940b26560b49184b6549062653292b1b251904184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b0732153
private theorem box19941_26_gram305_checked : box19941_26_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram303_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram305_run (by decide +kernel)

def box19941_26_gram303 : Tree 12 := .split 21 0xb6a7a630632060b4a3415341403184b0b6714351a05171baa5b4a1b4605254b150b1b051b73161203210 3 11 (-112569624499099) box19941_26_gram304 box19941_26_gram305
private theorem box19941_26_gram303_checked : box19941_26_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram302_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram303_run box19941_26_gram303_left_eq box19941_26_gram303_right_eq box19941_26_gram304_checked box19941_26_gram305_checked

private def box19941_26_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram302_right.bind (run row19941Orientation.signs 32 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a25390625062653292b1403184b064b063b0b980b940b6302130321043bab6a79076b26560b49174b654a8b3b073807321536052653263b19781b341a341534190415041403164b0a630612074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b251b051b341b73164b0a630632061203210))).map Grid.toRows)
private def box19941_26_gram306_run0 : Option (Grid 12) := box19941_26_gram306_run0Rows.map Grid.ofRows
private theorem box19941_26_gram306_run0_eq : (box19941_26_gram302_right.bind (run row19941Orientation.signs 32 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a25390625062653292b1403184b064b063b0b980b940b6302130321043bab6a79076b26560b49174b654a8b3b073807321536052653263b19781b341a341534190415041403164b0a630612074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b251b051b341b73164b0a630632061203210)) = box19941_26_gram306_run0 := by decide +kernel

private def box19941_26_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram306_run0.bind (run row19941Orientation.signs 32 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a25390625062653292b1403184b064b063b0b980b940b6302130321043bab6a79076b26560b49174b654a8b3b073807321536052653263b19781b341a341534190415041))).map Grid.toRows)
private def box19941_26_gram306_run32 : Option (Grid 12) := box19941_26_gram306_run32Rows.map Grid.ofRows
private theorem box19941_26_gram306_run32_eq : (box19941_26_gram306_run0.bind (run row19941Orientation.signs 32 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a25390625062653292b1403184b064b063b0b980b940b6302130321043bab6a79076b26560b49174b654a8b3b073807321536052653263b19781b341a341534190415041)) = box19941_26_gram306_run32 := by decide +kernel

private def box19941_26_gram306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram306_run32.bind (run row19941Orientation.signs 21 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a2539062))).map Grid.toRows)
private def box19941_26_gram306_run64 : Option (Grid 12) := box19941_26_gram306_run64Rows.map Grid.ofRows
private theorem box19941_26_gram306_run64_eq : (box19941_26_gram306_run32.bind (run row19941Orientation.signs 21 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a2539062)) = box19941_26_gram306_run64 := by decide +kernel

private theorem box19941_26_gram306_run : box19941_26_gram302_right.bind (run row19941Orientation.signs 85 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a25390625062653292b1403184b064b063b0b980b940b6302130321043bab6a79076b26560b49174b654a8b3b073807321536052653263b19781b341a341534190415041403164b0a630612074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b251b051b341b73164b0a630632061203210) = box19941_26_gram306_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a25390625062653292b1403184b064b063b0b980b940b6302130321043bab6a79076b26560b49174b654a8b3b073807321536052653263b19781b341a341534190415041403164b0a630612074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b251b051b341b73164b0a630632061203210 box19941_26_gram306_run0_eq (run_from_eq row19941Orientation.signs 32 21 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a25390625062653292b1403184b064b063b0b980b940b6302130321043bab6a79076b26560b49174b654a8b3b073807321536052653263b19781b341a341534190415041 box19941_26_gram306_run32_eq (box19941_26_gram306_run64_eq))

def box19941_26_gram306 : Tree 12 := .close 85 0x908480a3a0639062605250b140b1b05184b092a08490a980a940a0b460b49084b063a063a653a25390625062653292b1403184b064b063b0b980b940b6302130321043bab6a79076b26560b49174b654a8b3b073807321536052653263b19781b341a341534190415041403164b0a630612074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b251b051b341b73164b0a630632061203210
private theorem box19941_26_gram306_checked : box19941_26_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram302_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram306_run (by decide +kernel)

def box19941_26_gram302 : Tree 12 := .split 29 0xb6a7a0b460b4b67184b0a6306120b6a760b4b671a341403164b0a63063206120b6a7a6532153b6714351a051a341534143baa5b4a1b454b143b1 1 11 (89933002526626) box19941_26_gram303 box19941_26_gram306
private theorem box19941_26_gram302_checked : box19941_26_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram301_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram302_run box19941_26_gram302_left_eq box19941_26_gram302_right_eq box19941_26_gram303_checked box19941_26_gram306_checked

private def box19941_26_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram301_right.bind (run row19941Orientation.signs 22 0x61b460b464b1b671612061b460b464b1b6716120b6a7a653a34184b0435175ba43ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_26_gram307_run0 : Option (Grid 12) := box19941_26_gram307_run0Rows.map Grid.ofRows
private theorem box19941_26_gram307_run0_eq : (box19941_26_gram301_right.bind (run row19941Orientation.signs 22 0x61b460b464b1b671612061b460b464b1b6716120b6a7a653a34184b0435175ba43ba71baa5b4a1b454b140b1)) = box19941_26_gram307_run0 := by decide +kernel

private theorem box19941_26_gram307_run : box19941_26_gram301_right.bind (run row19941Orientation.signs 22 0x61b460b464b1b671612061b460b464b1b6716120b6a7a653a34184b0435175ba43ba71baa5b4a1b454b140b1) = box19941_26_gram307_run0 :=
  box19941_26_gram307_run0_eq

private def box19941_26_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram307_run0 0 0 1 11 (89933002526626) false).map Grid.toRows)
private def box19941_26_gram307_left : Option (Grid 12) := box19941_26_gram307_leftRows.map Grid.ofRows
private theorem box19941_26_gram307_left_eq : splitChild? row19941Orientation.signs box19941_26_gram307_run0 0 0 1 11 (89933002526626) false = box19941_26_gram307_left := by decide +kernel

private def box19941_26_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram307_run0 0 0 1 11 (89933002526626) true).map Grid.toRows)
private def box19941_26_gram307_right : Option (Grid 12) := box19941_26_gram307_rightRows.map Grid.ofRows
private theorem box19941_26_gram307_right_eq : splitChild? row19941Orientation.signs box19941_26_gram307_run0 0 0 1 11 (89933002526626) true = box19941_26_gram307_right := by decide +kernel

private def box19941_26_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram307_left.bind (run row19941Orientation.signs 32 0x21b5b26561b460b4b654b054b0635362506264b1b6a161302130321021b5b26561b460b4b654653264b163b0612060b4b654653264b1b671637561b46152653264b1b67163756152653263756532637561b465326375653263756532b6a7637565326370a63060b475b164b1b671a05170316320612071baa1b461b460b4605254b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_26_gram308_run0 : Option (Grid 12) := box19941_26_gram308_run0Rows.map Grid.ofRows
private theorem box19941_26_gram308_run0_eq : (box19941_26_gram307_left.bind (run row19941Orientation.signs 32 0x21b5b26561b460b4b654b054b0635362506264b1b6a161302130321021b5b26561b460b4b654653264b163b0612060b4b654653264b1b671637561b46152653264b1b67163756152653263756532637561b465326375653263756532b6a7637565326370a63060b475b164b1b671a05170316320612071baa1b461b460b4605254b150b140b1b671b051b731)) = box19941_26_gram308_run0 := by decide +kernel

private def box19941_26_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram308_run0.bind (run row19941Orientation.signs 32 0x21b5b26561b460b4b654b054b0635362506264b1b6a161302130321021b5b26561b460b4b654653264b163b0612060b4b654653264b1b671637561b46152653264b1b6716375615265326375))).map Grid.toRows)
private def box19941_26_gram308_run32 : Option (Grid 12) := box19941_26_gram308_run32Rows.map Grid.ofRows
private theorem box19941_26_gram308_run32_eq : (box19941_26_gram308_run0.bind (run row19941Orientation.signs 32 0x21b5b26561b460b4b654b054b0635362506264b1b6a161302130321021b5b26561b460b4b654653264b163b0612060b4b654653264b1b671637561b46152653264b1b6716375615265326375)) = box19941_26_gram308_run32 := by decide +kernel

private def box19941_26_gram308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram308_run32.bind (run row19941Orientation.signs 6 0x21b5b26561b460b4b654b054))).map Grid.toRows)
private def box19941_26_gram308_run64 : Option (Grid 12) := box19941_26_gram308_run64Rows.map Grid.ofRows
private theorem box19941_26_gram308_run64_eq : (box19941_26_gram308_run32.bind (run row19941Orientation.signs 6 0x21b5b26561b460b4b654b054)) = box19941_26_gram308_run64 := by decide +kernel

private theorem box19941_26_gram308_run : box19941_26_gram307_left.bind (run row19941Orientation.signs 70 0x21b5b26561b460b4b654b054b0635362506264b1b6a161302130321021b5b26561b460b4b654653264b163b0612060b4b654653264b1b671637561b46152653264b1b67163756152653263756532637561b465326375653263756532b6a7637565326370a63060b475b164b1b671a05170316320612071baa1b461b460b4605254b150b140b1b671b051b731) = box19941_26_gram308_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x21b5b26561b460b4b654b054b0635362506264b1b6a161302130321021b5b26561b460b4b654653264b163b0612060b4b654653264b1b671637561b46152653264b1b67163756152653263756532637561b465326375653263756532b6a7637565326370a63060b475b164b1b671a05170316320612071baa1b461b460b4605254b150b140b1b671b051b731 box19941_26_gram308_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x21b5b26561b460b4b654b054b0635362506264b1b6a161302130321021b5b26561b460b4b654653264b163b0612060b4b654653264b1b671637561b46152653264b1b6716375615265326375 box19941_26_gram308_run32_eq (box19941_26_gram308_run64_eq))

private def box19941_26_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram308_run64 0 0 3 11 (-112569624499099) false).map Grid.toRows)
private def box19941_26_gram308_left : Option (Grid 12) := box19941_26_gram308_leftRows.map Grid.ofRows
private theorem box19941_26_gram308_left_eq : splitChild? row19941Orientation.signs box19941_26_gram308_run64 0 0 3 11 (-112569624499099) false = box19941_26_gram308_left := by decide +kernel

private def box19941_26_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram308_run64 0 0 3 11 (-112569624499099) true).map Grid.toRows)
private def box19941_26_gram308_right : Option (Grid 12) := box19941_26_gram308_rightRows.map Grid.ofRows
private theorem box19941_26_gram308_right_eq : splitChild? row19941Orientation.signs box19941_26_gram308_run64 0 0 3 11 (-112569624499099) true = box19941_26_gram308_right := by decide +kernel

private def box19941_26_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram308_left.bind (run row19941Orientation.signs 9 0x6052653265b150b1b6a163b061b0b6303210))).map Grid.toRows)
private def box19941_26_gram309_run0 : Option (Grid 12) := box19941_26_gram309_run0Rows.map Grid.ofRows
private theorem box19941_26_gram309_run0_eq : (box19941_26_gram308_left.bind (run row19941Orientation.signs 9 0x6052653265b150b1b6a163b061b0b6303210)) = box19941_26_gram309_run0 := by decide +kernel

private theorem box19941_26_gram309_run : box19941_26_gram308_left.bind (run row19941Orientation.signs 9 0x6052653265b150b1b6a163b061b0b6303210) = box19941_26_gram309_run0 :=
  box19941_26_gram309_run0_eq

def box19941_26_gram309 : Tree 12 := .close 9 0x6052653265b150b1b6a163b061b0b6303210
private theorem box19941_26_gram309_checked : box19941_26_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram308_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram309_run (by decide +kernel)

private def box19941_26_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram308_right.bind (run row19941Orientation.signs 6 0x605265b150b1b6a161b0b630))).map Grid.toRows)
private def box19941_26_gram310_run0 : Option (Grid 12) := box19941_26_gram310_run0Rows.map Grid.ofRows
private theorem box19941_26_gram310_run0_eq : (box19941_26_gram308_right.bind (run row19941Orientation.signs 6 0x605265b150b1b6a161b0b630)) = box19941_26_gram310_run0 := by decide +kernel

private theorem box19941_26_gram310_run : box19941_26_gram308_right.bind (run row19941Orientation.signs 6 0x605265b150b1b6a161b0b630) = box19941_26_gram310_run0 :=
  box19941_26_gram310_run0_eq

def box19941_26_gram310 : Tree 12 := .close 6 0x605265b150b1b6a161b0b630
private theorem box19941_26_gram310_checked : box19941_26_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram308_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram310_run (by decide +kernel)

def box19941_26_gram308 : Tree 12 := .split 70 0x21b5b26561b460b4b654b054b0635362506264b1b6a161302130321021b5b26561b460b4b654653264b163b0612060b4b654653264b1b671637561b46152653264b1b67163756152653263756532637561b465326375653263756532b6a7637565326370a63060b475b164b1b671a05170316320612071baa1b461b460b4605254b150b140b1b671b051b731 3 11 (-112569624499099) box19941_26_gram309 box19941_26_gram310
private theorem box19941_26_gram308_checked : box19941_26_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram307_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram308_run box19941_26_gram308_left_eq box19941_26_gram308_right_eq box19941_26_gram309_checked box19941_26_gram310_checked

private def box19941_26_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram307_right.bind (run row19941Orientation.signs 32 0xb08484b08490807390626052653292b150b16381b25190414031b98061802130321043ba9076b26561b460b4b974917487b38173b073807321536052653264b150b19781b671b3415341904170314031213063206120321074ba43ba71bab6a786a7a1b461b460b49184a8b387b381b3b07321536052a6b164b154b153b143b150b140b1b671b051b341b7316120))).map Grid.toRows)
private def box19941_26_gram311_run0 : Option (Grid 12) := box19941_26_gram311_run0Rows.map Grid.ofRows
private theorem box19941_26_gram311_run0_eq : (box19941_26_gram307_right.bind (run row19941Orientation.signs 32 0xb08484b08490807390626052653292b150b16381b25190414031b98061802130321043ba9076b26561b460b4b974917487b38173b073807321536052653264b150b19781b671b3415341904170314031213063206120321074ba43ba71bab6a786a7a1b461b460b49184a8b387b381b3b07321536052a6b164b154b153b143b150b140b1b671b051b341b7316120)) = box19941_26_gram311_run0 := by decide +kernel

private def box19941_26_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram311_run0.bind (run row19941Orientation.signs 32 0xb08484b08490807390626052653292b150b16381b25190414031b98061802130321043ba9076b26561b460b4b974917487b38173b073807321536052653264b150b19781b671b341534190417031))).map Grid.toRows)
private def box19941_26_gram311_run32 : Option (Grid 12) := box19941_26_gram311_run32Rows.map Grid.ofRows
private theorem box19941_26_gram311_run32_eq : (box19941_26_gram311_run0.bind (run row19941Orientation.signs 32 0xb08484b08490807390626052653292b150b16381b25190414031b98061802130321043ba9076b26561b460b4b974917487b38173b073807321536052653264b150b19781b671b341534190417031)) = box19941_26_gram311_run32 := by decide +kernel

private def box19941_26_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram311_run32.bind (run row19941Orientation.signs 7 0xb08484b084908073906260526532))).map Grid.toRows)
private def box19941_26_gram311_run64 : Option (Grid 12) := box19941_26_gram311_run64Rows.map Grid.ofRows
private theorem box19941_26_gram311_run64_eq : (box19941_26_gram311_run32.bind (run row19941Orientation.signs 7 0xb08484b084908073906260526532)) = box19941_26_gram311_run64 := by decide +kernel

private theorem box19941_26_gram311_run : box19941_26_gram307_right.bind (run row19941Orientation.signs 71 0xb08484b08490807390626052653292b150b16381b25190414031b98061802130321043ba9076b26561b460b4b974917487b38173b073807321536052653264b150b19781b671b3415341904170314031213063206120321074ba43ba71bab6a786a7a1b461b460b49184a8b387b381b3b07321536052a6b164b154b153b143b150b140b1b671b051b341b7316120) = box19941_26_gram311_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0xb08484b08490807390626052653292b150b16381b25190414031b98061802130321043ba9076b26561b460b4b974917487b38173b073807321536052653264b150b19781b671b3415341904170314031213063206120321074ba43ba71bab6a786a7a1b461b460b49184a8b387b381b3b07321536052a6b164b154b153b143b150b140b1b671b051b341b7316120 box19941_26_gram311_run0_eq (run_from_eq row19941Orientation.signs 32 7 0xb08484b08490807390626052653292b150b16381b25190414031b98061802130321043ba9076b26561b460b4b974917487b38173b073807321536052653264b150b19781b671b341534190417031 box19941_26_gram311_run32_eq (box19941_26_gram311_run64_eq))

def box19941_26_gram311 : Tree 12 := .close 71 0xb08484b08490807390626052653292b150b16381b25190414031b98061802130321043ba9076b26561b460b4b974917487b38173b073807321536052653264b150b19781b671b3415341904170314031213063206120321074ba43ba71bab6a786a7a1b461b460b49184a8b387b381b3b07321536052a6b164b154b153b143b150b140b1b671b051b341b7316120
private theorem box19941_26_gram311_checked : box19941_26_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram307_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram311_run (by decide +kernel)

def box19941_26_gram307 : Tree 12 := .split 22 0x61b460b464b1b671612061b460b464b1b6716120b6a7a653a34184b0435175ba43ba71baa5b4a1b454b140b1 1 11 (89933002526626) box19941_26_gram308 box19941_26_gram311
private theorem box19941_26_gram307_checked : box19941_26_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram301_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram307_run box19941_26_gram307_left_eq box19941_26_gram307_right_eq box19941_26_gram308_checked box19941_26_gram311_checked

def box19941_26_gram301 : Tree 12 := .split 13 0x60526532652063208073605250b170b3b073708187b381b3b731 4 11 (61637225061036) box19941_26_gram302 box19941_26_gram307
private theorem box19941_26_gram301_checked : box19941_26_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram300_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram301_run box19941_26_gram301_left_eq box19941_26_gram301_right_eq box19941_26_gram302_checked box19941_26_gram307_checked

private def box19941_26_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram300_right.bind (run row19941Orientation.signs 9 0x653265206320605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_26_gram312_run0 : Option (Grid 12) := box19941_26_gram312_run0Rows.map Grid.ofRows
private theorem box19941_26_gram312_run0_eq : (box19941_26_gram300_right.bind (run row19941Orientation.signs 9 0x653265206320605250b1b073708187b381b3)) = box19941_26_gram312_run0 := by decide +kernel

private theorem box19941_26_gram312_run : box19941_26_gram300_right.bind (run row19941Orientation.signs 9 0x653265206320605250b1b073708187b381b3) = box19941_26_gram312_run0 :=
  box19941_26_gram312_run0_eq

private def box19941_26_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram312_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram312_left : Option (Grid 12) := box19941_26_gram312_leftRows.map Grid.ofRows
private theorem box19941_26_gram312_left_eq : splitChild? row19941Orientation.signs box19941_26_gram312_run0 0 0 4 11 (61637225061036) false = box19941_26_gram312_left := by decide +kernel

private def box19941_26_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram312_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram312_right : Option (Grid 12) := box19941_26_gram312_rightRows.map Grid.ofRows
private theorem box19941_26_gram312_right_eq : splitChild? row19941Orientation.signs box19941_26_gram312_run0 0 0 4 11 (61637225061036) true = box19941_26_gram312_right := by decide +kernel

private def box19941_26_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram312_left.bind (run row19941Orientation.signs 32 0xa165a5b4a5b354b365a3a653a1536153536261526532a3516320321021b5a5b3b25353622130321021b5b2536052b251213032102153a34150414031321021534351534143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram313_run0 : Option (Grid 12) := box19941_26_gram313_run0Rows.map Grid.ofRows
private theorem box19941_26_gram313_run0_eq : (box19941_26_gram312_left.bind (run row19941Orientation.signs 32 0xa165a5b4a5b354b365a3a653a1536153536261526532a3516320321021b5a5b3b25353622130321021b5b2536052b251213032102153a34150414031321021534351534143baa5b4a1b454b1)) = box19941_26_gram313_run0 := by decide +kernel

private def box19941_26_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram313_run0.bind (run row19941Orientation.signs 6 0xa165a5b4a5b354b365a3a653))).map Grid.toRows)
private def box19941_26_gram313_run32 : Option (Grid 12) := box19941_26_gram313_run32Rows.map Grid.ofRows
private theorem box19941_26_gram313_run32_eq : (box19941_26_gram313_run0.bind (run row19941Orientation.signs 6 0xa165a5b4a5b354b365a3a653)) = box19941_26_gram313_run32 := by decide +kernel

private theorem box19941_26_gram313_run : box19941_26_gram312_left.bind (run row19941Orientation.signs 38 0xa165a5b4a5b354b365a3a653a1536153536261526532a3516320321021b5a5b3b25353622130321021b5b2536052b251213032102153a34150414031321021534351534143baa5b4a1b454b1) = box19941_26_gram313_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xa165a5b4a5b354b365a3a653a1536153536261526532a3516320321021b5a5b3b25353622130321021b5b2536052b251213032102153a34150414031321021534351534143baa5b4a1b454b1 box19941_26_gram313_run0_eq (box19941_26_gram313_run32_eq)

def box19941_26_gram313 : Tree 12 := .close 38 0xa165a5b4a5b354b365a3a653a1536153536261526532a3516320321021b5a5b3b25353622130321021b5b2536052b251213032102153a34150414031321021534351534143baa5b4a1b454b1
private theorem box19941_26_gram313_checked : box19941_26_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram312_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram313_run (by decide +kernel)

private def box19941_26_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram312_right.bind (run row19941Orientation.signs 21 0x61b464b1b6a7a65361526532b67163206120605250b1a341b730b0734351703143ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram314_run0 : Option (Grid 12) := box19941_26_gram314_run0Rows.map Grid.ofRows
private theorem box19941_26_gram314_run0_eq : (box19941_26_gram312_right.bind (run row19941Orientation.signs 21 0x61b464b1b6a7a65361526532b67163206120605250b1a341b730b0734351703143ba71baa5b4a1b454b1)) = box19941_26_gram314_run0 := by decide +kernel

private theorem box19941_26_gram314_run : box19941_26_gram312_right.bind (run row19941Orientation.signs 21 0x61b464b1b6a7a65361526532b67163206120605250b1a341b730b0734351703143ba71baa5b4a1b454b1) = box19941_26_gram314_run0 :=
  box19941_26_gram314_run0_eq

private def box19941_26_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram314_run0 0 0 1 11 (89933002526626) false).map Grid.toRows)
private def box19941_26_gram314_left : Option (Grid 12) := box19941_26_gram314_leftRows.map Grid.ofRows
private theorem box19941_26_gram314_left_eq : splitChild? row19941Orientation.signs box19941_26_gram314_run0 0 0 1 11 (89933002526626) false = box19941_26_gram314_left := by decide +kernel

private def box19941_26_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram314_run0 0 0 1 11 (89933002526626) true).map Grid.toRows)
private def box19941_26_gram314_right : Option (Grid 12) := box19941_26_gram314_rightRows.map Grid.ofRows
private theorem box19941_26_gram314_right_eq : splitChild? row19941Orientation.signs box19941_26_gram314_run0 0 0 1 11 (89933002526626) true = box19941_26_gram314_right := by decide +kernel

private def box19941_26_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram314_left.bind (run row19941Orientation.signs 12 0x6540653065206320531060b4605264b154b150b140b1b031))).map Grid.toRows)
private def box19941_26_gram315_run0 : Option (Grid 12) := box19941_26_gram315_run0Rows.map Grid.ofRows
private theorem box19941_26_gram315_run0_eq : (box19941_26_gram314_left.bind (run row19941Orientation.signs 12 0x6540653065206320531060b4605264b154b150b140b1b031)) = box19941_26_gram315_run0 := by decide +kernel

private theorem box19941_26_gram315_run : box19941_26_gram314_left.bind (run row19941Orientation.signs 12 0x6540653065206320531060b4605264b154b150b140b1b031) = box19941_26_gram315_run0 :=
  box19941_26_gram315_run0_eq

def box19941_26_gram315 : Tree 12 := .close 12 0x6540653065206320531060b4605264b154b150b140b1b031
private theorem box19941_26_gram315_checked : box19941_26_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram314_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram315_run (by decide +kernel)

private def box19941_26_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram314_right.bind (run row19941Orientation.signs 32 0xa073a043a3624351403163b03210b6a7a276a3b521b5a2b372b360b3a653b253a25372535362b6326532b6715341b730213063206120321021b5b2536052a5b154b150b1b251b051))).map Grid.toRows)
private def box19941_26_gram316_run0 : Option (Grid 12) := box19941_26_gram316_run0Rows.map Grid.ofRows
private theorem box19941_26_gram316_run0_eq : (box19941_26_gram314_right.bind (run row19941Orientation.signs 32 0xa073a043a3624351403163b03210b6a7a276a3b521b5a2b372b360b3a653b253a25372535362b6326532b6715341b730213063206120321021b5b2536052a5b154b150b1b251b051)) = box19941_26_gram316_run0 := by decide +kernel

private def box19941_26_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram316_run0.bind (run row19941Orientation.signs 4 0xa073a043a3624351))).map Grid.toRows)
private def box19941_26_gram316_run32 : Option (Grid 12) := box19941_26_gram316_run32Rows.map Grid.ofRows
private theorem box19941_26_gram316_run32_eq : (box19941_26_gram316_run0.bind (run row19941Orientation.signs 4 0xa073a043a3624351)) = box19941_26_gram316_run32 := by decide +kernel

private theorem box19941_26_gram316_run : box19941_26_gram314_right.bind (run row19941Orientation.signs 36 0xa073a043a3624351403163b03210b6a7a276a3b521b5a2b372b360b3a653b253a25372535362b6326532b6715341b730213063206120321021b5b2536052a5b154b150b1b251b051) = box19941_26_gram316_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xa073a043a3624351403163b03210b6a7a276a3b521b5a2b372b360b3a653b253a25372535362b6326532b6715341b730213063206120321021b5b2536052a5b154b150b1b251b051 box19941_26_gram316_run0_eq (box19941_26_gram316_run32_eq)

def box19941_26_gram316 : Tree 12 := .close 36 0xa073a043a3624351403163b03210b6a7a276a3b521b5a2b372b360b3a653b253a25372535362b6326532b6715341b730213063206120321021b5b2536052a5b154b150b1b251b051
private theorem box19941_26_gram316_checked : box19941_26_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram314_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram316_run (by decide +kernel)

def box19941_26_gram314 : Tree 12 := .split 21 0x61b464b1b6a7a65361526532b67163206120605250b1a341b730b0734351703143ba71baa5b4a1b454b1 1 11 (89933002526626) box19941_26_gram315 box19941_26_gram316
private theorem box19941_26_gram314_checked : box19941_26_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram312_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram314_run box19941_26_gram314_left_eq box19941_26_gram314_right_eq box19941_26_gram315_checked box19941_26_gram316_checked

def box19941_26_gram312 : Tree 12 := .split 9 0x653265206320605250b1b073708187b381b3 4 11 (61637225061036) box19941_26_gram313 box19941_26_gram314
private theorem box19941_26_gram312_checked : box19941_26_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram300_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram312_run box19941_26_gram312_left_eq box19941_26_gram312_right_eq box19941_26_gram313_checked box19941_26_gram314_checked

def box19941_26_gram300 : Tree 12 := .split 5 0xa2b5a5b4b251b051b731 3 11 (-106910469005981) box19941_26_gram301 box19941_26_gram312
theorem box19941_26_gram300_checked : box19941_26_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram286_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram300_run box19941_26_gram300_left_eq box19941_26_gram300_right_eq box19941_26_gram301_checked box19941_26_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
