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
private def box19941_26_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram335_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_26_gram336_run0 : Option (Grid 12) := box19941_26_gram336_run0Rows.map Grid.ofRows
private theorem box19941_26_gram336_run0_eq : (box19941_26_gram335_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram336_run0 := by decide +kernel

private theorem box19941_26_gram336_run : box19941_26_gram335_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram336_run0 :=
  box19941_26_gram336_run0_eq

private def box19941_26_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram336_run0 0 0 4 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram336_left : Option (Grid 12) := box19941_26_gram336_leftRows.map Grid.ofRows
private theorem box19941_26_gram336_left_eq : splitChild? row19941Orientation.signs box19941_26_gram336_run0 0 0 4 11 (95592158019744) false = box19941_26_gram336_left := by decide +kernel

private def box19941_26_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram336_run0 0 0 4 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram336_right : Option (Grid 12) := box19941_26_gram336_rightRows.map Grid.ofRows
private theorem box19941_26_gram336_right_eq : splitChild? row19941Orientation.signs box19941_26_gram336_run0 0 0 4 11 (95592158019744) true = box19941_26_gram336_right := by decide +kernel

private def box19941_26_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram336_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram337_run0 : Option (Grid 12) := box19941_26_gram337_run0Rows.map Grid.ofRows
private theorem box19941_26_gram337_run0_eq : (box19941_26_gram336_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram337_run0 := by decide +kernel

private theorem box19941_26_gram337_run : box19941_26_gram336_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram337_run0 :=
  box19941_26_gram337_run0_eq

private def box19941_26_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram337_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram337_left : Option (Grid 12) := box19941_26_gram337_leftRows.map Grid.ofRows
private theorem box19941_26_gram337_left_eq : splitChild? row19941Orientation.signs box19941_26_gram337_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram337_left := by decide +kernel

private def box19941_26_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram337_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram337_right : Option (Grid 12) := box19941_26_gram337_rightRows.map Grid.ofRows
private theorem box19941_26_gram337_right_eq : splitChild? row19941Orientation.signs box19941_26_gram337_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram337_right := by decide +kernel

private theorem box19941_26_gram338_run : box19941_26_gram337_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram337_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram337_left

private def box19941_26_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram337_left 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram338_left : Option (Grid 12) := box19941_26_gram338_leftRows.map Grid.ofRows
private theorem box19941_26_gram338_left_eq : splitChild? row19941Orientation.signs box19941_26_gram337_left 0 0 1 11 (84273847033508) false = box19941_26_gram338_left := by decide +kernel

private def box19941_26_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram337_left 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram338_right : Option (Grid 12) := box19941_26_gram338_rightRows.map Grid.ofRows
private theorem box19941_26_gram338_right_eq : splitChild? row19941Orientation.signs box19941_26_gram337_left 0 0 1 11 (84273847033508) true = box19941_26_gram338_right := by decide +kernel

private def box19941_26_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram338_left.bind (run row19941Orientation.signs 32 0x74bab7a1b74174bab74174bab74174ba71bab74174bab74174bab730b073703171ba70b4b75440b174bab754b07375ba74ba70b4b75475ba74baa5b14351a1b4b65254b1b051b731))).map Grid.toRows)
private def box19941_26_gram339_run0 : Option (Grid 12) := box19941_26_gram339_run0Rows.map Grid.ofRows
private theorem box19941_26_gram339_run0_eq : (box19941_26_gram338_left.bind (run row19941Orientation.signs 32 0x74bab7a1b74174bab74174bab74174ba71bab74174bab74174bab730b073703171ba70b4b75440b174bab754b07375ba74ba70b4b75475ba74baa5b14351a1b4b65254b1b051b731)) = box19941_26_gram339_run0 := by decide +kernel

private def box19941_26_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram339_run0.bind (run row19941Orientation.signs 4 0x74bab7a1b74174ba))).map Grid.toRows)
private def box19941_26_gram339_run32 : Option (Grid 12) := box19941_26_gram339_run32Rows.map Grid.ofRows
private theorem box19941_26_gram339_run32_eq : (box19941_26_gram339_run0.bind (run row19941Orientation.signs 4 0x74bab7a1b74174ba)) = box19941_26_gram339_run32 := by decide +kernel

private theorem box19941_26_gram339_run : box19941_26_gram338_left.bind (run row19941Orientation.signs 36 0x74bab7a1b74174bab74174bab74174ba71bab74174bab74174bab730b073703171ba70b4b75440b174bab754b07375ba74ba70b4b75475ba74baa5b14351a1b4b65254b1b051b731) = box19941_26_gram339_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x74bab7a1b74174bab74174bab74174ba71bab74174bab74174bab730b073703171ba70b4b75440b174bab754b07375ba74ba70b4b75475ba74baa5b14351a1b4b65254b1b051b731 box19941_26_gram339_run0_eq (box19941_26_gram339_run32_eq)

private def box19941_26_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram339_run32 0 0 3 11 (-106910469005981) false).map Grid.toRows)
private def box19941_26_gram339_left : Option (Grid 12) := box19941_26_gram339_leftRows.map Grid.ofRows
private theorem box19941_26_gram339_left_eq : splitChild? row19941Orientation.signs box19941_26_gram339_run32 0 0 3 11 (-106910469005981) false = box19941_26_gram339_left := by decide +kernel

private def box19941_26_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram339_run32 0 0 3 11 (-106910469005981) true).map Grid.toRows)
private def box19941_26_gram339_right : Option (Grid 12) := box19941_26_gram339_rightRows.map Grid.ofRows
private theorem box19941_26_gram339_right_eq : splitChild? row19941Orientation.signs box19941_26_gram339_run32 0 0 3 11 (-106910469005981) true = box19941_26_gram339_right := by decide +kernel

private def box19941_26_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram339_left.bind (run row19941Orientation.signs 32 0xa096a076a094a6749074a964906264b160b140b1a971b67192719761904161b0b6a7a07661b4a974a67491746052653264b150b1b6717251b741754161b074ba63b8b6a797b491a4a974a674b07374b164b1b671b741))).map Grid.toRows)
private def box19941_26_gram340_run0 : Option (Grid 12) := box19941_26_gram340_run0Rows.map Grid.ofRows
private theorem box19941_26_gram340_run0_eq : (box19941_26_gram339_left.bind (run row19941Orientation.signs 32 0xa096a076a094a6749074a964906264b160b140b1a971b67192719761904161b0b6a7a07661b4a974a67491746052653264b150b1b6717251b741754161b074ba63b8b6a797b491a4a974a674b07374b164b1b671b741)) = box19941_26_gram340_run0 := by decide +kernel

private def box19941_26_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram340_run0.bind (run row19941Orientation.signs 11 0xa096a076a094a6749074a964906264b160b140b1a971))).map Grid.toRows)
private def box19941_26_gram340_run32 : Option (Grid 12) := box19941_26_gram340_run32Rows.map Grid.ofRows
private theorem box19941_26_gram340_run32_eq : (box19941_26_gram340_run0.bind (run row19941Orientation.signs 11 0xa096a076a094a6749074a964906264b160b140b1a971)) = box19941_26_gram340_run32 := by decide +kernel

private theorem box19941_26_gram340_run : box19941_26_gram339_left.bind (run row19941Orientation.signs 43 0xa096a076a094a6749074a964906264b160b140b1a971b67192719761904161b0b6a7a07661b4a974a67491746052653264b150b1b6717251b741754161b074ba63b8b6a797b491a4a974a674b07374b164b1b671b741) = box19941_26_gram340_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xa096a076a094a6749074a964906264b160b140b1a971b67192719761904161b0b6a7a07661b4a974a67491746052653264b150b1b6717251b741754161b074ba63b8b6a797b491a4a974a674b07374b164b1b671b741 box19941_26_gram340_run0_eq (box19941_26_gram340_run32_eq)

def box19941_26_gram340 : Tree 12 := .close 43 0xa096a076a094a6749074a964906264b160b140b1a971b67192719761904161b0b6a7a07661b4a974a67491746052653264b150b1b6717251b741754161b074ba63b8b6a797b491a4a974a674b07374b164b1b671b741
private theorem box19941_26_gram340_checked : box19941_26_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram339_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram340_run (by decide +kernel)

private def box19941_26_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram339_right.bind (run row19941Orientation.signs 6 0x504343b150b140b14371b031))).map Grid.toRows)
private def box19941_26_gram341_run0 : Option (Grid 12) := box19941_26_gram341_run0Rows.map Grid.ofRows
private theorem box19941_26_gram341_run0_eq : (box19941_26_gram339_right.bind (run row19941Orientation.signs 6 0x504343b150b140b14371b031)) = box19941_26_gram341_run0 := by decide +kernel

private theorem box19941_26_gram341_run : box19941_26_gram339_right.bind (run row19941Orientation.signs 6 0x504343b150b140b14371b031) = box19941_26_gram341_run0 :=
  box19941_26_gram341_run0_eq

def box19941_26_gram341 : Tree 12 := .close 6 0x504343b150b140b14371b031
private theorem box19941_26_gram341_checked : box19941_26_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram339_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram341_run (by decide +kernel)

def box19941_26_gram339 : Tree 12 := .split 36 0x74bab7a1b74174bab74174bab74174ba71bab74174bab74174bab730b073703171ba70b4b75440b174bab754b07375ba74ba70b4b75475ba74baa5b14351a1b4b65254b1b051b731 3 11 (-106910469005981) box19941_26_gram340 box19941_26_gram341
private theorem box19941_26_gram339_checked : box19941_26_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram338_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram339_run box19941_26_gram339_left_eq box19941_26_gram339_right_eq box19941_26_gram340_checked box19941_26_gram341_checked

private def box19941_26_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram338_right.bind (run row19941Orientation.signs 32 0x74bab6a7a674b74174bab74174bab74174bab74174ba617575b4b74174bab74174bab74174ba64b1b7416320612074ba6175605250b140b1b6716571a051b74174ba71bab754b073703174ba71ba75b470b4b75475ba74baa5b4a1b4b652a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_26_gram342_run0 : Option (Grid 12) := box19941_26_gram342_run0Rows.map Grid.ofRows
private theorem box19941_26_gram342_run0_eq : (box19941_26_gram338_right.bind (run row19941Orientation.signs 32 0x74bab6a7a674b74174bab74174bab74174bab74174ba617575b4b74174bab74174bab74174ba64b1b7416320612074ba6175605250b140b1b6716571a051b74174ba71bab754b073703174ba71ba75b470b4b75475ba74baa5b4a1b4b652a5b154b1b251b051b731)) = box19941_26_gram342_run0 := by decide +kernel

private def box19941_26_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram342_run0.bind (run row19941Orientation.signs 20 0x74bab6a7a674b74174bab74174bab74174bab74174ba617575b4b74174bab74174bab74174ba64b1))).map Grid.toRows)
private def box19941_26_gram342_run32 : Option (Grid 12) := box19941_26_gram342_run32Rows.map Grid.ofRows
private theorem box19941_26_gram342_run32_eq : (box19941_26_gram342_run0.bind (run row19941Orientation.signs 20 0x74bab6a7a674b74174bab74174bab74174bab74174ba617575b4b74174bab74174bab74174ba64b1)) = box19941_26_gram342_run32 := by decide +kernel

private theorem box19941_26_gram342_run : box19941_26_gram338_right.bind (run row19941Orientation.signs 52 0x74bab6a7a674b74174bab74174bab74174bab74174ba617575b4b74174bab74174bab74174ba64b1b7416320612074ba6175605250b140b1b6716571a051b74174ba71bab754b073703174ba71ba75b470b4b75475ba74baa5b4a1b4b652a5b154b1b251b051b731) = box19941_26_gram342_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x74bab6a7a674b74174bab74174bab74174bab74174ba617575b4b74174bab74174bab74174ba64b1b7416320612074ba6175605250b140b1b6716571a051b74174ba71bab754b073703174ba71ba75b470b4b75475ba74baa5b4a1b4b652a5b154b1b251b051b731 box19941_26_gram342_run0_eq (box19941_26_gram342_run32_eq)

private def box19941_26_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram342_run32 0 0 3 11 (-106910469005981) false).map Grid.toRows)
private def box19941_26_gram342_left : Option (Grid 12) := box19941_26_gram342_leftRows.map Grid.ofRows
private theorem box19941_26_gram342_left_eq : splitChild? row19941Orientation.signs box19941_26_gram342_run32 0 0 3 11 (-106910469005981) false = box19941_26_gram342_left := by decide +kernel

private def box19941_26_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram342_run32 0 0 3 11 (-106910469005981) true).map Grid.toRows)
private def box19941_26_gram342_right : Option (Grid 12) := box19941_26_gram342_rightRows.map Grid.ofRows
private theorem box19941_26_gram342_right_eq : splitChild? row19941Orientation.signs box19941_26_gram342_run32 0 0 3 11 (-106910469005981) true = box19941_26_gram342_right := by decide +kernel

private def box19941_26_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram342_left.bind (run row19941Orientation.signs 32 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a674917490748073906292b1b691b74164908190b9806180974074bab6a7b2656094a6749174907487b38073906292b186919081b6719761b7419041618074ba86a7b26561b460b4b9749174a8b387b3817380736052653264b150b140b19781b671b741612074ba63b8a3b7b6a761b460b491a4a974a67487b381b3b07364b1b671b741))).map Grid.toRows)
private def box19941_26_gram343_run0 : Option (Grid 12) := box19941_26_gram343_run0Rows.map Grid.ofRows
private theorem box19941_26_gram343_run0_eq : (box19941_26_gram342_left.bind (run row19941Orientation.signs 32 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a674917490748073906292b1b691b74164908190b9806180974074bab6a7b2656094a6749174907487b38073906292b186919081b6719761b7419041618074ba86a7b26561b460b4b9749174a8b387b3817380736052653264b150b140b19781b671b741612074ba63b8a3b7b6a761b460b491a4a974a67487b381b3b07364b1b671b741)) = box19941_26_gram343_run0 := by decide +kernel

private def box19941_26_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram343_run0.bind (run row19941Orientation.signs 32 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a674917490748073906292b1b691b74164908190b9806180974074bab6a7b2656094a6749174907487b38073906292b186919081b6719761b7419041618074ba86a7b265))).map Grid.toRows)
private def box19941_26_gram343_run32 : Option (Grid 12) := box19941_26_gram343_run32Rows.map Grid.ofRows
private theorem box19941_26_gram343_run32_eq : (box19941_26_gram343_run0.bind (run row19941Orientation.signs 32 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a674917490748073906292b1b691b74164908190b9806180974074bab6a7b2656094a6749174907487b38073906292b186919081b6719761b7419041618074ba86a7b265)) = box19941_26_gram343_run32 := by decide +kernel

private def box19941_26_gram343_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram343_run32.bind (run row19941Orientation.signs 19 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a6749174))).map Grid.toRows)
private def box19941_26_gram343_run64 : Option (Grid 12) := box19941_26_gram343_run64Rows.map Grid.ofRows
private theorem box19941_26_gram343_run64_eq : (box19941_26_gram343_run32.bind (run row19941Orientation.signs 19 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a6749174)) = box19941_26_gram343_run64 := by decide +kernel

private theorem box19941_26_gram343_run : box19941_26_gram342_left.bind (run row19941Orientation.signs 83 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a674917490748073906292b1b691b74164908190b9806180974074bab6a7b2656094a6749174907487b38073906292b186919081b6719761b7419041618074ba86a7b26561b460b4b9749174a8b387b3817380736052653264b150b140b19781b671b741612074ba63b8a3b7b6a761b460b491a4a974a67487b381b3b07364b1b671b741) = box19941_26_gram343_run64 :=
  run_from_eq row19941Orientation.signs 32 51 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a674917490748073906292b1b691b74164908190b9806180974074bab6a7b2656094a6749174907487b38073906292b186919081b6719761b7419041618074ba86a7b26561b460b4b9749174a8b387b3817380736052653264b150b140b19781b671b741612074ba63b8a3b7b6a761b460b491a4a974a67487b381b3b07364b1b671b741 box19941_26_gram343_run0_eq (run_from_eq row19941Orientation.signs 32 19 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a674917490748073906292b1b691b74164908190b9806180974074bab6a7b2656094a6749174907487b38073906292b186919081b6719761b7419041618074ba86a7b265 box19941_26_gram343_run32_eq (box19941_26_gram343_run64_eq))

def box19941_26_gram343 : Tree 12 := .close 83 0x97a1a971a961a190719061909180a9409740713074baa096a07661b470946094a974a674917490748073906292b1b691b74164908190b9806180974074bab6a7b2656094a6749174907487b38073906292b186919081b6719761b7419041618074ba86a7b26561b460b4b9749174a8b387b3817380736052653264b150b140b19781b671b741612074ba63b8a3b7b6a761b460b491a4a974a67487b381b3b07364b1b671b741
private theorem box19941_26_gram343_checked : box19941_26_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram342_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram343_run (by decide +kernel)

private def box19941_26_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram342_right.bind (run row19941Orientation.signs 32 0xa2b3a263a653b2535362653263b063203210b6a721b5a674a5b3a2b360b3b2535362b63264b021306320321074baa3b7b6a721b5b253605250b140b1b265b0736532b671b741))).map Grid.toRows)
private def box19941_26_gram344_run0 : Option (Grid 12) := box19941_26_gram344_run0Rows.map Grid.ofRows
private theorem box19941_26_gram344_run0_eq : (box19941_26_gram342_right.bind (run row19941Orientation.signs 32 0xa2b3a263a653b2535362653263b063203210b6a721b5a674a5b3a2b360b3b2535362b63264b021306320321074baa3b7b6a721b5b253605250b140b1b265b0736532b671b741)) = box19941_26_gram344_run0 := by decide +kernel

private def box19941_26_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram344_run0.bind (run row19941Orientation.signs 3 0xa2b3a263a653))).map Grid.toRows)
private def box19941_26_gram344_run32 : Option (Grid 12) := box19941_26_gram344_run32Rows.map Grid.ofRows
private theorem box19941_26_gram344_run32_eq : (box19941_26_gram344_run0.bind (run row19941Orientation.signs 3 0xa2b3a263a653)) = box19941_26_gram344_run32 := by decide +kernel

private theorem box19941_26_gram344_run : box19941_26_gram342_right.bind (run row19941Orientation.signs 35 0xa2b3a263a653b2535362653263b063203210b6a721b5a674a5b3a2b360b3b2535362b63264b021306320321074baa3b7b6a721b5b253605250b140b1b265b0736532b671b741) = box19941_26_gram344_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa2b3a263a653b2535362653263b063203210b6a721b5a674a5b3a2b360b3b2535362b63264b021306320321074baa3b7b6a721b5b253605250b140b1b265b0736532b671b741 box19941_26_gram344_run0_eq (box19941_26_gram344_run32_eq)

def box19941_26_gram344 : Tree 12 := .close 35 0xa2b3a263a653b2535362653263b063203210b6a721b5a674a5b3a2b360b3b2535362b63264b021306320321074baa3b7b6a721b5b253605250b140b1b265b0736532b671b741
private theorem box19941_26_gram344_checked : box19941_26_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram342_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram344_run (by decide +kernel)

def box19941_26_gram342 : Tree 12 := .split 52 0x74bab6a7a674b74174bab74174bab74174bab74174ba617575b4b74174bab74174bab74174ba64b1b7416320612074ba6175605250b140b1b6716571a051b74174ba71bab754b073703174ba71ba75b470b4b75475ba74baa5b4a1b4b652a5b154b1b251b051b731 3 11 (-106910469005981) box19941_26_gram343 box19941_26_gram344
private theorem box19941_26_gram342_checked : box19941_26_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram338_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram342_run box19941_26_gram342_left_eq box19941_26_gram342_right_eq box19941_26_gram343_checked box19941_26_gram344_checked

def box19941_26_gram338 : Tree 12 := .split 0 0x0 1 11 (84273847033508) box19941_26_gram339 box19941_26_gram342
private theorem box19941_26_gram338_checked : box19941_26_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram337_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram338_run box19941_26_gram338_left_eq box19941_26_gram338_right_eq box19941_26_gram339_checked box19941_26_gram342_checked

private def box19941_26_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram337_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_26_gram345_run0 : Option (Grid 12) := box19941_26_gram345_run0Rows.map Grid.ofRows
private theorem box19941_26_gram345_run0_eq : (box19941_26_gram337_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_26_gram345_run0 := by decide +kernel

private theorem box19941_26_gram345_run : box19941_26_gram337_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_26_gram345_run0 :=
  box19941_26_gram345_run0_eq

private def box19941_26_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram345_run0 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram345_left : Option (Grid 12) := box19941_26_gram345_leftRows.map Grid.ofRows
private theorem box19941_26_gram345_left_eq : splitChild? row19941Orientation.signs box19941_26_gram345_run0 0 0 1 11 (84273847033508) false = box19941_26_gram345_left := by decide +kernel

private def box19941_26_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram345_run0 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram345_right : Option (Grid 12) := box19941_26_gram345_rightRows.map Grid.ofRows
private theorem box19941_26_gram345_right_eq : splitChild? row19941Orientation.signs box19941_26_gram345_run0 0 0 1 11 (84273847033508) true = box19941_26_gram345_right := by decide +kernel

private def box19941_26_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram345_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_26_gram346_run0 : Option (Grid 12) := box19941_26_gram346_run0Rows.map Grid.ofRows
private theorem box19941_26_gram346_run0_eq : (box19941_26_gram345_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_26_gram346_run0 := by decide +kernel

private theorem box19941_26_gram346_run : box19941_26_gram345_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_26_gram346_run0 :=
  box19941_26_gram346_run0_eq

def box19941_26_gram346 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_26_gram346_checked : box19941_26_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram345_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram346_run (by decide +kernel)

private def box19941_26_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram345_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251))).map Grid.toRows)
private def box19941_26_gram347_run0 : Option (Grid 12) := box19941_26_gram347_run0Rows.map Grid.ofRows
private theorem box19941_26_gram347_run0_eq : (box19941_26_gram345_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251)) = box19941_26_gram347_run0 := by decide +kernel

private theorem box19941_26_gram347_run : box19941_26_gram345_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251) = box19941_26_gram347_run0 :=
  box19941_26_gram347_run0_eq

def box19941_26_gram347 : Tree 12 := .close 7 0xb23121303210b253215353b1b251
private theorem box19941_26_gram347_checked : box19941_26_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram345_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram347_run (by decide +kernel)

def box19941_26_gram345 : Tree 12 := .split 1 0xb083 1 11 (84273847033508) box19941_26_gram346 box19941_26_gram347
private theorem box19941_26_gram345_checked : box19941_26_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram337_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram345_run box19941_26_gram345_left_eq box19941_26_gram345_right_eq box19941_26_gram346_checked box19941_26_gram347_checked

def box19941_26_gram337 : Tree 12 := .split 1 0xa1b4 3 11 (-95592158019745) box19941_26_gram338 box19941_26_gram345
private theorem box19941_26_gram337_checked : box19941_26_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram336_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram337_run box19941_26_gram337_left_eq box19941_26_gram337_right_eq box19941_26_gram338_checked box19941_26_gram345_checked

private def box19941_26_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram336_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram348_run0 : Option (Grid 12) := box19941_26_gram348_run0Rows.map Grid.ofRows
private theorem box19941_26_gram348_run0_eq : (box19941_26_gram336_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram348_run0 := by decide +kernel

private theorem box19941_26_gram348_run : box19941_26_gram336_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram348_run0 :=
  box19941_26_gram348_run0_eq

private def box19941_26_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram348_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram348_left : Option (Grid 12) := box19941_26_gram348_leftRows.map Grid.ofRows
private theorem box19941_26_gram348_left_eq : splitChild? row19941Orientation.signs box19941_26_gram348_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram348_left := by decide +kernel

private def box19941_26_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram348_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram348_right : Option (Grid 12) := box19941_26_gram348_rightRows.map Grid.ofRows
private theorem box19941_26_gram348_right_eq : splitChild? row19941Orientation.signs box19941_26_gram348_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram348_right := by decide +kernel

private def box19941_26_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram348_left.bind (run row19941Orientation.signs 10 0xba71b74174ba71bab7a1b74174bab74174bab731))).map Grid.toRows)
private def box19941_26_gram349_run0 : Option (Grid 12) := box19941_26_gram349_run0Rows.map Grid.ofRows
private theorem box19941_26_gram349_run0_eq : (box19941_26_gram348_left.bind (run row19941Orientation.signs 10 0xba71b74174ba71bab7a1b74174bab74174bab731)) = box19941_26_gram349_run0 := by decide +kernel

private theorem box19941_26_gram349_run : box19941_26_gram348_left.bind (run row19941Orientation.signs 10 0xba71b74174ba71bab7a1b74174bab74174bab731) = box19941_26_gram349_run0 :=
  box19941_26_gram349_run0_eq

def box19941_26_gram349 : Tree 12 := .close 10 0xba71b74174ba71bab7a1b74174bab74174bab731
private theorem box19941_26_gram349_checked : box19941_26_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram348_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram349_run (by decide +kernel)

private def box19941_26_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram348_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_26_gram350_run0 : Option (Grid 12) := box19941_26_gram350_run0Rows.map Grid.ofRows
private theorem box19941_26_gram350_run0_eq : (box19941_26_gram348_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_26_gram350_run0 := by decide +kernel

private theorem box19941_26_gram350_run : box19941_26_gram348_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_26_gram350_run0 :=
  box19941_26_gram350_run0_eq

private def box19941_26_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram350_run0 0 0 4 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram350_left : Option (Grid 12) := box19941_26_gram350_leftRows.map Grid.ofRows
private theorem box19941_26_gram350_left_eq : splitChild? row19941Orientation.signs box19941_26_gram350_run0 0 0 4 11 (106910469005980) false = box19941_26_gram350_left := by decide +kernel

private def box19941_26_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram350_run0 0 0 4 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram350_right : Option (Grid 12) := box19941_26_gram350_rightRows.map Grid.ofRows
private theorem box19941_26_gram350_right_eq : splitChild? row19941Orientation.signs box19941_26_gram350_run0 0 0 4 11 (106910469005980) true = box19941_26_gram350_right := by decide +kernel

private theorem box19941_26_gram351_run : box19941_26_gram350_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram350_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram350_left

private def box19941_26_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram350_left 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram351_left : Option (Grid 12) := box19941_26_gram351_leftRows.map Grid.ofRows
private theorem box19941_26_gram351_left_eq : splitChild? row19941Orientation.signs box19941_26_gram350_left 0 0 1 11 (84273847033508) false = box19941_26_gram351_left := by decide +kernel

private def box19941_26_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram350_left 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram351_right : Option (Grid 12) := box19941_26_gram351_rightRows.map Grid.ofRows
private theorem box19941_26_gram351_right_eq : splitChild? row19941Orientation.signs box19941_26_gram350_left 0 0 1 11 (84273847033508) true = box19941_26_gram351_right := by decide +kernel

private def box19941_26_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram351_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_26_gram352_run0 : Option (Grid 12) := box19941_26_gram352_run0Rows.map Grid.ofRows
private theorem box19941_26_gram352_run0_eq : (box19941_26_gram351_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_26_gram352_run0 := by decide +kernel

private theorem box19941_26_gram352_run : box19941_26_gram351_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_26_gram352_run0 :=
  box19941_26_gram352_run0_eq

def box19941_26_gram352 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_26_gram352_checked : box19941_26_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram351_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram352_run (by decide +kernel)

private def box19941_26_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram351_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251))).map Grid.toRows)
private def box19941_26_gram353_run0 : Option (Grid 12) := box19941_26_gram353_run0Rows.map Grid.ofRows
private theorem box19941_26_gram353_run0_eq : (box19941_26_gram351_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251)) = box19941_26_gram353_run0 := by decide +kernel

private theorem box19941_26_gram353_run : box19941_26_gram351_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251) = box19941_26_gram353_run0 :=
  box19941_26_gram353_run0_eq

def box19941_26_gram353 : Tree 12 := .close 7 0xb23121303210b253215353b1b251
private theorem box19941_26_gram353_checked : box19941_26_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram351_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram353_run (by decide +kernel)

def box19941_26_gram351 : Tree 12 := .split 0 0x0 1 11 (84273847033508) box19941_26_gram352 box19941_26_gram353
private theorem box19941_26_gram351_checked : box19941_26_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram350_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram351_run box19941_26_gram351_left_eq box19941_26_gram351_right_eq box19941_26_gram352_checked box19941_26_gram353_checked

private theorem box19941_26_gram354_run : box19941_26_gram350_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram350_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram350_right

private def box19941_26_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram350_right 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram354_left : Option (Grid 12) := box19941_26_gram354_leftRows.map Grid.ofRows
private theorem box19941_26_gram354_left_eq : splitChild? row19941Orientation.signs box19941_26_gram350_right 0 0 1 11 (84273847033508) false = box19941_26_gram354_left := by decide +kernel

private def box19941_26_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram350_right 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram354_right : Option (Grid 12) := box19941_26_gram354_rightRows.map Grid.ofRows
private theorem box19941_26_gram354_right_eq : splitChild? row19941Orientation.signs box19941_26_gram350_right 0 0 1 11 (84273847033508) true = box19941_26_gram354_right := by decide +kernel

private def box19941_26_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram354_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_26_gram355_run0 : Option (Grid 12) := box19941_26_gram355_run0Rows.map Grid.ofRows
private theorem box19941_26_gram355_run0_eq : (box19941_26_gram354_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_26_gram355_run0 := by decide +kernel

private theorem box19941_26_gram355_run : box19941_26_gram354_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_26_gram355_run0 :=
  box19941_26_gram355_run0_eq

def box19941_26_gram355 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_26_gram355_checked : box19941_26_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram354_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram355_run (by decide +kernel)

private def box19941_26_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram354_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251))).map Grid.toRows)
private def box19941_26_gram356_run0 : Option (Grid 12) := box19941_26_gram356_run0Rows.map Grid.ofRows
private theorem box19941_26_gram356_run0_eq : (box19941_26_gram354_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251)) = box19941_26_gram356_run0 := by decide +kernel

private theorem box19941_26_gram356_run : box19941_26_gram354_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251) = box19941_26_gram356_run0 :=
  box19941_26_gram356_run0_eq

def box19941_26_gram356 : Tree 12 := .close 7 0xb23121303210b253215353b1b251
private theorem box19941_26_gram356_checked : box19941_26_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram354_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram356_run (by decide +kernel)

def box19941_26_gram354 : Tree 12 := .split 0 0x0 1 11 (84273847033508) box19941_26_gram355 box19941_26_gram356
private theorem box19941_26_gram354_checked : box19941_26_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram350_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram354_run box19941_26_gram354_left_eq box19941_26_gram354_right_eq box19941_26_gram355_checked box19941_26_gram356_checked

def box19941_26_gram350 : Tree 12 := .split 1 0xb083 4 11 (106910469005980) box19941_26_gram351 box19941_26_gram354
private theorem box19941_26_gram350_checked : box19941_26_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram348_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram350_run box19941_26_gram350_left_eq box19941_26_gram350_right_eq box19941_26_gram351_checked box19941_26_gram354_checked

def box19941_26_gram348 : Tree 12 := .split 1 0xa1b4 3 11 (-95592158019745) box19941_26_gram349 box19941_26_gram350
private theorem box19941_26_gram348_checked : box19941_26_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram336_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram348_run box19941_26_gram348_left_eq box19941_26_gram348_right_eq box19941_26_gram349_checked box19941_26_gram350_checked

def box19941_26_gram336 : Tree 12 := .split 1 0xb051 4 11 (95592158019744) box19941_26_gram337 box19941_26_gram348
theorem box19941_26_gram336_checked : box19941_26_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram335_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram336_run box19941_26_gram336_left_eq box19941_26_gram336_right_eq box19941_26_gram337_checked box19941_26_gram348_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
