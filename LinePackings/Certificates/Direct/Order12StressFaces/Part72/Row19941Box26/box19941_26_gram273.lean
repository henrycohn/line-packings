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
private def box19941_26_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram272_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1))).map Grid.toRows)
private def box19941_26_gram273_run0 : Option (Grid 12) := box19941_26_gram273_run0Rows.map Grid.ofRows
private theorem box19941_26_gram273_run0_eq : (box19941_26_gram272_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1)) = box19941_26_gram273_run0 := by decide +kernel

private theorem box19941_26_gram273_run : box19941_26_gram272_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1) = box19941_26_gram273_run0 :=
  box19941_26_gram273_run0_eq

private def box19941_26_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram273_run0 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram273_left : Option (Grid 12) := box19941_26_gram273_leftRows.map Grid.ofRows
private theorem box19941_26_gram273_left_eq : splitChild? row19941Orientation.signs box19941_26_gram273_run0 0 0 1 11 (84273847033508) false = box19941_26_gram273_left := by decide +kernel

private def box19941_26_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram273_run0 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram273_right : Option (Grid 12) := box19941_26_gram273_rightRows.map Grid.ofRows
private theorem box19941_26_gram273_right_eq : splitChild? row19941Orientation.signs box19941_26_gram273_run0 0 0 1 11 (84273847033508) true = box19941_26_gram273_right := by decide +kernel

private def box19941_26_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram273_left.bind (run row19941Orientation.signs 6 0xa341a2b5a5b4a1b4b251b051))).map Grid.toRows)
private def box19941_26_gram274_run0 : Option (Grid 12) := box19941_26_gram274_run0Rows.map Grid.ofRows
private theorem box19941_26_gram274_run0_eq : (box19941_26_gram273_left.bind (run row19941Orientation.signs 6 0xa341a2b5a5b4a1b4b251b051)) = box19941_26_gram274_run0 := by decide +kernel

private theorem box19941_26_gram274_run : box19941_26_gram273_left.bind (run row19941Orientation.signs 6 0xa341a2b5a5b4a1b4b251b051) = box19941_26_gram274_run0 :=
  box19941_26_gram274_run0_eq

private def box19941_26_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram274_run0 0 0 3 11 (-106910469005981) false).map Grid.toRows)
private def box19941_26_gram274_left : Option (Grid 12) := box19941_26_gram274_leftRows.map Grid.ofRows
private theorem box19941_26_gram274_left_eq : splitChild? row19941Orientation.signs box19941_26_gram274_run0 0 0 3 11 (-106910469005981) false = box19941_26_gram274_left := by decide +kernel

private def box19941_26_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram274_run0 0 0 3 11 (-106910469005981) true).map Grid.toRows)
private def box19941_26_gram274_right : Option (Grid 12) := box19941_26_gram274_rightRows.map Grid.ofRows
private theorem box19941_26_gram274_right_eq : splitChild? row19941Orientation.signs box19941_26_gram274_run0 0 0 3 11 (-106910469005981) true = box19941_26_gram274_right := by decide +kernel

private def box19941_26_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram274_left.bind (run row19941Orientation.signs 15 0x6152653263206052653265206320605250b1b0737081a8b387b381b3b731))).map Grid.toRows)
private def box19941_26_gram275_run0 : Option (Grid 12) := box19941_26_gram275_run0Rows.map Grid.ofRows
private theorem box19941_26_gram275_run0_eq : (box19941_26_gram274_left.bind (run row19941Orientation.signs 15 0x6152653263206052653265206320605250b1b0737081a8b387b381b3b731)) = box19941_26_gram275_run0 := by decide +kernel

private theorem box19941_26_gram275_run : box19941_26_gram274_left.bind (run row19941Orientation.signs 15 0x6152653263206052653265206320605250b1b0737081a8b387b381b3b731) = box19941_26_gram275_run0 :=
  box19941_26_gram275_run0_eq

private def box19941_26_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram275_run0 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram275_left : Option (Grid 12) := box19941_26_gram275_leftRows.map Grid.ofRows
private theorem box19941_26_gram275_left_eq : splitChild? row19941Orientation.signs box19941_26_gram275_run0 0 0 4 11 (39000603088564) false = box19941_26_gram275_left := by decide +kernel

private def box19941_26_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram275_run0 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram275_right : Option (Grid 12) := box19941_26_gram275_rightRows.map Grid.ofRows
private theorem box19941_26_gram275_right_eq : splitChild? row19941Orientation.signs box19941_26_gram275_run0 0 0 4 11 (39000603088564) true = box19941_26_gram275_right := by decide +kernel

private def box19941_26_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram275_left.bind (run row19941Orientation.signs 32 0x906490626052653264b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a34190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram276_run0 : Option (Grid 12) := box19941_26_gram276_run0Rows.map Grid.ofRows
private theorem box19941_26_gram276_run0_eq : (box19941_26_gram275_left.bind (run row19941Orientation.signs 32 0x906490626052653264b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a34190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b1)) = box19941_26_gram276_run0 := by decide +kernel

private def box19941_26_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram276_run0.bind (run row19941Orientation.signs 32 0x906490626052653264b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a34190415031403184b064b0a630a130))).map Grid.toRows)
private def box19941_26_gram276_run32 : Option (Grid 12) := box19941_26_gram276_run32Rows.map Grid.ofRows
private theorem box19941_26_gram276_run32_eq : (box19941_26_gram276_run0.bind (run row19941Orientation.signs 32 0x906490626052653264b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a34190415031403184b064b0a630a130)) = box19941_26_gram276_run32 := by decide +kernel

private def box19941_26_gram276_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram276_run32.bind (run row19941Orientation.signs 5 0x906490626052653264b0))).map Grid.toRows)
private def box19941_26_gram276_run64 : Option (Grid 12) := box19941_26_gram276_run64Rows.map Grid.ofRows
private theorem box19941_26_gram276_run64_eq : (box19941_26_gram276_run32.bind (run row19941Orientation.signs 5 0x906490626052653264b0)) = box19941_26_gram276_run64 := by decide +kernel

private theorem box19941_26_gram276_run : box19941_26_gram275_left.bind (run row19941Orientation.signs 69 0x906490626052653264b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a34190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b1) = box19941_26_gram276_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x906490626052653264b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a34190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b1 box19941_26_gram276_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x906490626052653264b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a34190415031403184b064b0a630a130 box19941_26_gram276_run32_eq (box19941_26_gram276_run64_eq))

def box19941_26_gram276 : Tree 12 := .close 69 0x906490626052653264b063a092a0a940b640b63063203210b6a79076a9b4a0b460b49084b7a3b0a380a39753a2532153954360526532a5b1b671a34190415031403184b064b0a630a13021306320321043bab6a7a5b4a3b4a0b493849184a8b384b3a0b3b7a380a32153b043a0436052a67143519541a341534150415431a031403143baa3b4a1b454b1
private theorem box19941_26_gram276_checked : box19941_26_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram275_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram276_run (by decide +kernel)

private def box19941_26_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram275_right.bind (run row19941Orientation.signs 20 0x50b1b0a3a25321536052a05150b14031a8b3a5b3b0a3a3415341a0b34351a05143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram277_run0 : Option (Grid 12) := box19941_26_gram277_run0Rows.map Grid.ofRows
private theorem box19941_26_gram277_run0_eq : (box19941_26_gram275_right.bind (run row19941Orientation.signs 20 0x50b1b0a3a25321536052a05150b14031a8b3a5b3b0a3a3415341a0b34351a05143baa5b4a1b454b1)) = box19941_26_gram277_run0 := by decide +kernel

private theorem box19941_26_gram277_run : box19941_26_gram275_right.bind (run row19941Orientation.signs 20 0x50b1b0a3a25321536052a05150b14031a8b3a5b3b0a3a3415341a0b34351a05143baa5b4a1b454b1) = box19941_26_gram277_run0 :=
  box19941_26_gram277_run0_eq

private def box19941_26_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram277_run0 0 0 1 11 (78614691540390) false).map Grid.toRows)
private def box19941_26_gram277_left : Option (Grid 12) := box19941_26_gram277_leftRows.map Grid.ofRows
private theorem box19941_26_gram277_left_eq : splitChild? row19941Orientation.signs box19941_26_gram277_run0 0 0 1 11 (78614691540390) false = box19941_26_gram277_left := by decide +kernel

private def box19941_26_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram277_run0 0 0 1 11 (78614691540390) true).map Grid.toRows)
private def box19941_26_gram277_right : Option (Grid 12) := box19941_26_gram277_rightRows.map Grid.ofRows
private theorem box19941_26_gram277_right_eq : splitChild? row19941Orientation.signs box19941_26_gram277_run0 0 0 1 11 (78614691540390) true = box19941_26_gram277_right := by decide +kernel

private def box19941_26_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram277_left.bind (run row19941Orientation.signs 23 0xb064b65460526532b671635164b061b0b6a0b730a6306320b6a7a0b46052a632653250b140b1b051b03163203210))).map Grid.toRows)
private def box19941_26_gram278_run0 : Option (Grid 12) := box19941_26_gram278_run0Rows.map Grid.ofRows
private theorem box19941_26_gram278_run0_eq : (box19941_26_gram277_left.bind (run row19941Orientation.signs 23 0xb064b65460526532b671635164b061b0b6a0b730a6306320b6a7a0b46052a632653250b140b1b051b03163203210)) = box19941_26_gram278_run0 := by decide +kernel

private theorem box19941_26_gram278_run : box19941_26_gram277_left.bind (run row19941Orientation.signs 23 0xb064b65460526532b671635164b061b0b6a0b730a6306320b6a7a0b46052a632653250b140b1b051b03163203210) = box19941_26_gram278_run0 :=
  box19941_26_gram278_run0_eq

def box19941_26_gram278 : Tree 12 := .close 23 0xb064b65460526532b671635164b061b0b6a0b730a6306320b6a7a0b46052a632653250b140b1b051b03163203210
private theorem box19941_26_gram278_checked : box19941_26_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram277_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram278_run (by decide +kernel)

private def box19941_26_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram277_right.bind (run row19941Orientation.signs 32 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654b7a382a3b0a380a3a25321536052653250b19781a34153419041403184b064b0b680a63021306320321043bab6a760b486949184a8b3b0a380a321536052653250b14351a051a341534184b064b0a630213063203210b6a7a5b4a1b487b381b3a0b3b0a380a321536052a632603254b150b1b671b051a051b731213063203210))).map Grid.toRows)
private def box19941_26_gram279_run0 : Option (Grid 12) := box19941_26_gram279_run0Rows.map Grid.ofRows
private theorem box19941_26_gram279_run0_eq : (box19941_26_gram277_right.bind (run row19941Orientation.signs 32 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654b7a382a3b0a380a3a25321536052653250b19781a34153419041403184b064b0b680a63021306320321043bab6a760b486949184a8b3b0a380a321536052653250b14351a051a341534184b064b0a630213063203210b6a7a5b4a1b487b381b3a0b3b0a380a321536052a632603254b150b1b671b051a051b731213063203210)) = box19941_26_gram279_run0 := by decide +kernel

private def box19941_26_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram279_run0.bind (run row19941Orientation.signs 32 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654b7a382a3b0a380a3a25321536052653250b19781a34153419041403184b064b0b680a63021306320321043bab6a760b486949184a8b3b0a380a3215360526532))).map Grid.toRows)
private def box19941_26_gram279_run32 : Option (Grid 12) := box19941_26_gram279_run32Rows.map Grid.ofRows
private theorem box19941_26_gram279_run32_eq : (box19941_26_gram279_run0.bind (run row19941Orientation.signs 32 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654b7a382a3b0a380a3a25321536052653250b19781a34153419041403184b064b0b680a63021306320321043bab6a760b486949184a8b3b0a380a3215360526532)) = box19941_26_gram279_run32 := by decide +kernel

private def box19941_26_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram279_run32.bind (run row19941Orientation.signs 20 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654))).map Grid.toRows)
private def box19941_26_gram279_run64 : Option (Grid 12) := box19941_26_gram279_run64Rows.map Grid.ofRows
private theorem box19941_26_gram279_run64_eq : (box19941_26_gram279_run32.bind (run row19941Orientation.signs 20 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654)) = box19941_26_gram279_run64 := by decide +kernel

private theorem box19941_26_gram279_run : box19941_26_gram277_right.bind (run row19941Orientation.signs 84 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654b7a382a3b0a380a3a25321536052653250b19781a34153419041403184b064b0b680a63021306320321043bab6a760b486949184a8b3b0a380a321536052653250b14351a051a341534184b064b0a630213063203210b6a7a5b4a1b487b381b3a0b3b0a380a321536052a632603254b150b1b671b051a051b731213063203210) = box19941_26_gram279_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654b7a382a3b0a380a3a25321536052653250b19781a34153419041403184b064b0b680a63021306320321043bab6a760b486949184a8b3b0a380a321536052653250b14351a051a341534184b064b0a630213063203210b6a7a5b4a1b487b381b3a0b3b0a380a321536052a632603254b150b1b671b051a051b731213063203210 box19941_26_gram279_run0_eq (run_from_eq row19941Orientation.signs 32 20 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654b7a382a3b0a380a3a25321536052653250b19781a34153419041403184b064b0b680a63021306320321043bab6a760b486949184a8b3b0a380a3215360526532 box19941_26_gram279_run32_eq (box19941_26_gram279_run64_eq))

def box19941_26_gram279 : Tree 12 := .close 84 0x8094906292a09286907660b486949084a964a26384b064b063b0b68063203210b6a760b48694b654b7a382a3b0a380a3a25321536052653250b19781a34153419041403184b064b0b680a63021306320321043bab6a760b486949184a8b3b0a380a321536052653250b14351a051a341534184b064b0a630213063203210b6a7a5b4a1b487b381b3a0b3b0a380a321536052a632603254b150b1b671b051a051b731213063203210
private theorem box19941_26_gram279_checked : box19941_26_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram277_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram279_run (by decide +kernel)

def box19941_26_gram277 : Tree 12 := .split 20 0x50b1b0a3a25321536052a05150b14031a8b3a5b3b0a3a3415341a0b34351a05143baa5b4a1b454b1 1 11 (78614691540390) box19941_26_gram278 box19941_26_gram279
private theorem box19941_26_gram277_checked : box19941_26_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram275_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram277_run box19941_26_gram277_left_eq box19941_26_gram277_right_eq box19941_26_gram278_checked box19941_26_gram279_checked

def box19941_26_gram275 : Tree 12 := .split 15 0x6152653263206052653265206320605250b1b0737081a8b387b381b3b731 4 11 (39000603088564) box19941_26_gram276 box19941_26_gram277
private theorem box19941_26_gram275_checked : box19941_26_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram275_run box19941_26_gram275_left_eq box19941_26_gram275_right_eq box19941_26_gram276_checked box19941_26_gram277_checked

private def box19941_26_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram274_right.bind (run row19941Orientation.signs 3 0xb45353b143b1))).map Grid.toRows)
private def box19941_26_gram280_run0 : Option (Grid 12) := box19941_26_gram280_run0Rows.map Grid.ofRows
private theorem box19941_26_gram280_run0_eq : (box19941_26_gram274_right.bind (run row19941Orientation.signs 3 0xb45353b143b1)) = box19941_26_gram280_run0 := by decide +kernel

private theorem box19941_26_gram280_run : box19941_26_gram274_right.bind (run row19941Orientation.signs 3 0xb45353b143b1) = box19941_26_gram280_run0 :=
  box19941_26_gram280_run0_eq

def box19941_26_gram280 : Tree 12 := .close 3 0xb45353b143b1
private theorem box19941_26_gram280_checked : box19941_26_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram274_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram280_run (by decide +kernel)

def box19941_26_gram274 : Tree 12 := .split 6 0xa341a2b5a5b4a1b4b251b051 3 11 (-106910469005981) box19941_26_gram275 box19941_26_gram280
private theorem box19941_26_gram274_checked : box19941_26_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram273_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram274_run box19941_26_gram274_left_eq box19941_26_gram274_right_eq box19941_26_gram275_checked box19941_26_gram280_checked

private def box19941_26_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram273_right.bind (run row19941Orientation.signs 22 0x2153a04360526532a3415041403165714351a051534163206120a2b5a5b4a1b4605254b150b1b251b051b041))).map Grid.toRows)
private def box19941_26_gram281_run0 : Option (Grid 12) := box19941_26_gram281_run0Rows.map Grid.ofRows
private theorem box19941_26_gram281_run0_eq : (box19941_26_gram273_right.bind (run row19941Orientation.signs 22 0x2153a04360526532a3415041403165714351a051534163206120a2b5a5b4a1b4605254b150b1b251b051b041)) = box19941_26_gram281_run0 := by decide +kernel

private theorem box19941_26_gram281_run : box19941_26_gram273_right.bind (run row19941Orientation.signs 22 0x2153a04360526532a3415041403165714351a051534163206120a2b5a5b4a1b4605254b150b1b251b051b041) = box19941_26_gram281_run0 :=
  box19941_26_gram281_run0_eq

private def box19941_26_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram281_run0 0 0 3 11 (-106910469005981) false).map Grid.toRows)
private def box19941_26_gram281_left : Option (Grid 12) := box19941_26_gram281_leftRows.map Grid.ofRows
private theorem box19941_26_gram281_left_eq : splitChild? row19941Orientation.signs box19941_26_gram281_run0 0 0 3 11 (-106910469005981) false = box19941_26_gram281_left := by decide +kernel

private def box19941_26_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram281_run0 0 0 3 11 (-106910469005981) true).map Grid.toRows)
private def box19941_26_gram281_right : Option (Grid 12) := box19941_26_gram281_rightRows.map Grid.ofRows
private theorem box19941_26_gram281_right_eq : splitChild? row19941Orientation.signs box19941_26_gram281_run0 0 0 3 11 (-106910469005981) true = box19941_26_gram281_right := by decide +kernel

private def box19941_26_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram281_left.bind (run row19941Orientation.signs 32 0x215364b021303210b6a72153a63021306320321060b42153b67164b021306120321060b4b6a7a5b3b0a380a3817321536052a5b17081b671a051534150414031a6306320612043baa8b387b3a1b381b3a0b3b731))).map Grid.toRows)
private def box19941_26_gram282_run0 : Option (Grid 12) := box19941_26_gram282_run0Rows.map Grid.ofRows
private theorem box19941_26_gram282_run0_eq : (box19941_26_gram281_left.bind (run row19941Orientation.signs 32 0x215364b021303210b6a72153a63021306320321060b42153b67164b021306120321060b4b6a7a5b3b0a380a3817321536052a5b17081b671a051534150414031a6306320612043baa8b387b3a1b381b3a0b3b731)) = box19941_26_gram282_run0 := by decide +kernel

private def box19941_26_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram282_run0.bind (run row19941Orientation.signs 10 0x215364b021303210b6a72153a630213063203210))).map Grid.toRows)
private def box19941_26_gram282_run32 : Option (Grid 12) := box19941_26_gram282_run32Rows.map Grid.ofRows
private theorem box19941_26_gram282_run32_eq : (box19941_26_gram282_run0.bind (run row19941Orientation.signs 10 0x215364b021303210b6a72153a630213063203210)) = box19941_26_gram282_run32 := by decide +kernel

private theorem box19941_26_gram282_run : box19941_26_gram281_left.bind (run row19941Orientation.signs 42 0x215364b021303210b6a72153a63021306320321060b42153b67164b021306120321060b4b6a7a5b3b0a380a3817321536052a5b17081b671a051534150414031a6306320612043baa8b387b3a1b381b3a0b3b731) = box19941_26_gram282_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x215364b021303210b6a72153a63021306320321060b42153b67164b021306120321060b4b6a7a5b3b0a380a3817321536052a5b17081b671a051534150414031a6306320612043baa8b387b3a1b381b3a0b3b731 box19941_26_gram282_run0_eq (box19941_26_gram282_run32_eq)

private def box19941_26_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram282_run32 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram282_left : Option (Grid 12) := box19941_26_gram282_leftRows.map Grid.ofRows
private theorem box19941_26_gram282_left_eq : splitChild? row19941Orientation.signs box19941_26_gram282_run32 0 0 4 11 (39000603088564) false = box19941_26_gram282_left := by decide +kernel

private def box19941_26_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram282_run32 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram282_right : Option (Grid 12) := box19941_26_gram282_rightRows.map Grid.ofRows
private theorem box19941_26_gram282_right_eq : splitChild? row19941Orientation.signs box19941_26_gram282_run32 0 0 4 11 (39000603088564) true = box19941_26_gram282_right := by decide +kernel

private def box19941_26_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram282_left.bind (run row19941Orientation.signs 28 0x10b5b1a550b4b054a5b3b0a3a1535062b341a3415341a5315431a031403143baa3b4a1b460b4b654653254b143b140b1b04164b063203210))).map Grid.toRows)
private def box19941_26_gram283_run0 : Option (Grid 12) := box19941_26_gram283_run0Rows.map Grid.ofRows
private theorem box19941_26_gram283_run0_eq : (box19941_26_gram282_left.bind (run row19941Orientation.signs 28 0x10b5b1a550b4b054a5b3b0a3a1535062b341a3415341a5315431a031403143baa3b4a1b460b4b654653254b143b140b1b04164b063203210)) = box19941_26_gram283_run0 := by decide +kernel

private theorem box19941_26_gram283_run : box19941_26_gram282_left.bind (run row19941Orientation.signs 28 0x10b5b1a550b4b054a5b3b0a3a1535062b341a3415341a5315431a031403143baa3b4a1b460b4b654653254b143b140b1b04164b063203210) = box19941_26_gram283_run0 :=
  box19941_26_gram283_run0_eq

def box19941_26_gram283 : Tree 12 := .close 28 0x10b5b1a550b4b054a5b3b0a3a1535062b341a3415341a5315431a031403143baa3b4a1b460b4b654653254b143b140b1b04164b063203210
private theorem box19941_26_gram283_checked : box19941_26_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram282_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram283_run (by decide +kernel)

private def box19941_26_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram282_right.bind (run row19941Orientation.signs 32 0x8094906292a0a9409286869482a3a25390626052653292b16351b251a34153415041403184b064b0b980b6806180b9402130321043bab6a7907660b486949084a8b3b7a3b0a380a321536052653297814351a051a341534190415041403164b0b68043baa5b4a1b48694918454b184b0))).map Grid.toRows)
private def box19941_26_gram284_run0 : Option (Grid 12) := box19941_26_gram284_run0Rows.map Grid.ofRows
private theorem box19941_26_gram284_run0_eq : (box19941_26_gram282_right.bind (run row19941Orientation.signs 32 0x8094906292a0a9409286869482a3a25390626052653292b16351b251a34153415041403184b064b0b980b6806180b9402130321043bab6a7907660b486949084a8b3b7a3b0a380a321536052653297814351a051a341534190415041403164b0b68043baa5b4a1b48694918454b184b0)) = box19941_26_gram284_run0 := by decide +kernel

private def box19941_26_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram284_run0.bind (run row19941Orientation.signs 24 0x8094906292a0a9409286869482a3a25390626052653292b16351b251a34153415041403184b064b0b980b6806180b940))).map Grid.toRows)
private def box19941_26_gram284_run32 : Option (Grid 12) := box19941_26_gram284_run32Rows.map Grid.ofRows
private theorem box19941_26_gram284_run32_eq : (box19941_26_gram284_run0.bind (run row19941Orientation.signs 24 0x8094906292a0a9409286869482a3a25390626052653292b16351b251a34153415041403184b064b0b980b6806180b940)) = box19941_26_gram284_run32 := by decide +kernel

private theorem box19941_26_gram284_run : box19941_26_gram282_right.bind (run row19941Orientation.signs 56 0x8094906292a0a9409286869482a3a25390626052653292b16351b251a34153415041403184b064b0b980b6806180b9402130321043bab6a7907660b486949084a8b3b7a3b0a380a321536052653297814351a051a341534190415041403164b0b68043baa5b4a1b48694918454b184b0) = box19941_26_gram284_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x8094906292a0a9409286869482a3a25390626052653292b16351b251a34153415041403184b064b0b980b6806180b9402130321043bab6a7907660b486949084a8b3b7a3b0a380a321536052653297814351a051a341534190415041403164b0b68043baa5b4a1b48694918454b184b0 box19941_26_gram284_run0_eq (box19941_26_gram284_run32_eq)

def box19941_26_gram284 : Tree 12 := .close 56 0x8094906292a0a9409286869482a3a25390626052653292b16351b251a34153415041403184b064b0b980b6806180b9402130321043bab6a7907660b486949084a8b3b7a3b0a380a321536052653297814351a051a341534190415041403164b0b68043baa5b4a1b48694918454b184b0
private theorem box19941_26_gram284_checked : box19941_26_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram282_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram284_run (by decide +kernel)

def box19941_26_gram282 : Tree 12 := .split 42 0x215364b021303210b6a72153a63021306320321060b42153b67164b021306120321060b4b6a7a5b3b0a380a3817321536052a5b17081b671a051534150414031a6306320612043baa8b387b3a1b381b3a0b3b731 4 11 (39000603088564) box19941_26_gram283 box19941_26_gram284
private theorem box19941_26_gram282_checked : box19941_26_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram281_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram282_run box19941_26_gram282_left_eq box19941_26_gram282_right_eq box19941_26_gram283_checked box19941_26_gram284_checked

private def box19941_26_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram281_right.bind (run row19941Orientation.signs 17 0x53625341321054ba21b5a5b3b2535362321021b5b253b251534143ba215321303210))).map Grid.toRows)
private def box19941_26_gram285_run0 : Option (Grid 12) := box19941_26_gram285_run0Rows.map Grid.ofRows
private theorem box19941_26_gram285_run0_eq : (box19941_26_gram281_right.bind (run row19941Orientation.signs 17 0x53625341321054ba21b5a5b3b2535362321021b5b253b251534143ba215321303210)) = box19941_26_gram285_run0 := by decide +kernel

private theorem box19941_26_gram285_run : box19941_26_gram281_right.bind (run row19941Orientation.signs 17 0x53625341321054ba21b5a5b3b2535362321021b5b253b251534143ba215321303210) = box19941_26_gram285_run0 :=
  box19941_26_gram285_run0_eq

def box19941_26_gram285 : Tree 12 := .close 17 0x53625341321054ba21b5a5b3b2535362321021b5b253b251534143ba215321303210
private theorem box19941_26_gram285_checked : box19941_26_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram285_run (by decide +kernel)

def box19941_26_gram281 : Tree 12 := .split 22 0x2153a04360526532a3415041403165714351a051534163206120a2b5a5b4a1b4605254b150b1b251b051b041 3 11 (-106910469005981) box19941_26_gram282 box19941_26_gram285
private theorem box19941_26_gram281_checked : box19941_26_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram273_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram281_run box19941_26_gram281_left_eq box19941_26_gram281_right_eq box19941_26_gram282_checked box19941_26_gram285_checked

def box19941_26_gram273 : Tree 12 := .split 4 0x4031435143ba54b1 1 11 (84273847033508) box19941_26_gram274 box19941_26_gram281
theorem box19941_26_gram273_checked : box19941_26_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram272_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram273_run box19941_26_gram273_left_eq box19941_26_gram273_right_eq box19941_26_gram274_checked box19941_26_gram281_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
