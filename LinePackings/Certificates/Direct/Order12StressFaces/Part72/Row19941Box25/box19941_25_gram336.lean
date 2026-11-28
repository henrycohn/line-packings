module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram336_run : box19941_25_gram335_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram335_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram335_left

private def box19941_25_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram335_left 0 0 4 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram336_left : Option (Grid 12) := box19941_25_gram336_leftRows.map Grid.ofRows
private theorem box19941_25_gram336_left_eq : splitChild? row19941Orientation.signs box19941_25_gram335_left 0 0 4 11 (95180821442663) false = box19941_25_gram336_left := by decide +kernel

private def box19941_25_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram335_left 0 0 4 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram336_right : Option (Grid 12) := box19941_25_gram336_rightRows.map Grid.ofRows
private theorem box19941_25_gram336_right_eq : splitChild? row19941Orientation.signs box19941_25_gram335_left 0 0 4 11 (95180821442663) true = box19941_25_gram336_right := by decide +kernel

private theorem box19941_25_gram337_run : box19941_25_gram336_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram336_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram336_left

private def box19941_25_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram336_left 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram337_left : Option (Grid 12) := box19941_25_gram337_leftRows.map Grid.ofRows
private theorem box19941_25_gram337_left_eq : splitChild? row19941Orientation.signs box19941_25_gram336_left 0 0 3 11 (-95180821442664) false = box19941_25_gram337_left := by decide +kernel

private def box19941_25_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram336_left 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram337_right : Option (Grid 12) := box19941_25_gram337_rightRows.map Grid.ofRows
private theorem box19941_25_gram337_right_eq : splitChild? row19941Orientation.signs box19941_25_gram336_left 0 0 3 11 (-95180821442664) true = box19941_25_gram337_right := by decide +kernel

private theorem box19941_25_gram338_run : box19941_25_gram337_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram337_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram337_left

private def box19941_25_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram337_left 0 0 1 11 (83839848594065) false).map Grid.toRows)
private def box19941_25_gram338_left : Option (Grid 12) := box19941_25_gram338_leftRows.map Grid.ofRows
private theorem box19941_25_gram338_left_eq : splitChild? row19941Orientation.signs box19941_25_gram337_left 0 0 1 11 (83839848594065) false = box19941_25_gram338_left := by decide +kernel

private def box19941_25_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram337_left 0 0 1 11 (83839848594065) true).map Grid.toRows)
private def box19941_25_gram338_right : Option (Grid 12) := box19941_25_gram338_rightRows.map Grid.ofRows
private theorem box19941_25_gram338_right_eq : splitChild? row19941Orientation.signs box19941_25_gram337_left 0 0 1 11 (83839848594065) true = box19941_25_gram338_right := by decide +kernel

private def box19941_25_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram338_left.bind (run row19941Orientation.signs 32 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152653264b1b671b471b74161b0637074bab6a797b461b460b491a4a974a67464b1b671b74174bab6a761b4a67474b164b1b7a1b671b74174ba6175b741703175ba74ba71bab741612074ba605250b140b16571b730b073703171ba70b4b75475ba74bab75475ba74bab754a5b175ba74baa5b4a1b4b65274b154b1b251b051b731))).map Grid.toRows)
private def box19941_25_gram339_run0 : Option (Grid 12) := box19941_25_gram339_run0Rows.map Grid.ofRows
private theorem box19941_25_gram339_run0_eq : (box19941_25_gram338_left.bind (run row19941Orientation.signs 32 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152653264b1b671b471b74161b0637074bab6a797b461b460b491a4a974a67464b1b671b74174bab6a761b4a67474b164b1b7a1b671b74174ba6175b741703175ba74ba71bab741612074ba605250b140b16571b730b073703171ba70b4b75475ba74bab75475ba74bab754a5b175ba74baa5b4a1b4b65274b154b1b251b051b731)) = box19941_25_gram339_run0 := by decide +kernel

private def box19941_25_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram339_run0.bind (run row19941Orientation.signs 32 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152653264b1b671b471b74161b0637074bab6a797b461b460b491a4a974a67464b1b671b74174bab6a761b4a67474b164b1b7a1b671b74174ba6175b741703175ba))).map Grid.toRows)
private def box19941_25_gram339_run32 : Option (Grid 12) := box19941_25_gram339_run32Rows.map Grid.ofRows
private theorem box19941_25_gram339_run32_eq : (box19941_25_gram339_run0.bind (run row19941Orientation.signs 32 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152653264b1b671b471b74161b0637074bab6a797b461b460b491a4a974a67464b1b671b74174bab6a761b4a67474b164b1b7a1b671b74174ba6175b741703175ba)) = box19941_25_gram339_run32 := by decide +kernel

private def box19941_25_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram339_run32.bind (run row19941Orientation.signs 12 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152))).map Grid.toRows)
private def box19941_25_gram339_run64 : Option (Grid 12) := box19941_25_gram339_run64Rows.map Grid.ofRows
private theorem box19941_25_gram339_run64_eq : (box19941_25_gram339_run32.bind (run row19941Orientation.signs 12 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152)) = box19941_25_gram339_run64 := by decide +kernel

private theorem box19941_25_gram339_run : box19941_25_gram338_left.bind (run row19941Orientation.signs 76 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152653264b1b671b471b74161b0637074bab6a797b461b460b491a4a974a67464b1b671b74174bab6a761b4a67474b164b1b7a1b671b74174ba6175b741703175ba74ba71bab741612074ba605250b140b16571b730b073703171ba70b4b75475ba74bab75475ba74bab754a5b175ba74baa5b4a1b4b65274b154b1b251b051b731) = box19941_25_gram339_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152653264b1b671b471b74161b0637074bab6a797b461b460b491a4a974a67464b1b671b74174bab6a761b4a67474b164b1b7a1b671b74174ba6175b741703175ba74ba71bab741612074ba605250b140b16571b730b073703171ba70b4b75475ba74bab75475ba74bab754a5b175ba74baa5b4a1b4b65274b154b1b251b051b731 box19941_25_gram339_run0_eq (run_from_eq row19941Orientation.signs 32 12 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152653264b1b671b471b74161b0637074bab6a797b461b460b491a4a974a67464b1b671b74174bab6a761b4a67474b164b1b7a1b671b74174ba6175b741703175ba box19941_25_gram339_run32_eq (box19941_25_gram339_run64_eq))

def box19941_25_gram339 : Tree 12 := .close 76 0xa691a971a671a961976161a7a9b4a1b461b4a67491746152653264b1b671b471b74161b0637074bab6a797b461b460b491a4a974a67464b1b671b74174bab6a761b4a67474b164b1b7a1b671b74174ba6175b741703175ba74ba71bab741612074ba605250b140b16571b730b073703171ba70b4b75475ba74bab75475ba74bab754a5b175ba74baa5b4a1b4b65274b154b1b251b051b731
private theorem box19941_25_gram339_checked : box19941_25_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram338_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram339_run (by decide +kernel)

private def box19941_25_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram338_right.bind (run row19941Orientation.signs 32 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b7419041612074bab26561b460b4b9749174b671b741612074bab6a797b460b491a4a974a6748073b671b74164b074bab6a7a67487b364b1b671b74174bab74174bab74174bab74174bab741612074ba6175605250b140b16571a051b74174ba71bab754b073703174ba75b470b4b75475ba74ba71baa5b4a1b481b3b65254b1b251b051b731))).map Grid.toRows)
private def box19941_25_gram340_run0 : Option (Grid 12) := box19941_25_gram340_run0Rows.map Grid.ofRows
private theorem box19941_25_gram340_run0_eq : (box19941_25_gram338_right.bind (run row19941Orientation.signs 32 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b7419041612074bab26561b460b4b9749174b671b741612074bab6a797b460b491a4a974a6748073b671b74164b074bab6a7a67487b364b1b671b74174bab74174bab74174bab74174bab741612074ba6175605250b140b16571a051b74174ba71bab754b073703174ba75b470b4b75475ba74ba71baa5b4a1b481b3b65254b1b251b051b731)) = box19941_25_gram340_run0 := by decide +kernel

private def box19941_25_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram340_run0.bind (run row19941Orientation.signs 32 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b7419041612074bab26561b460b4b9749174b671b741612074bab6a797b460b491a4a974a6748073b671b74164b074bab6a7a67487b364b1b671b74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_25_gram340_run32 : Option (Grid 12) := box19941_25_gram340_run32Rows.map Grid.ofRows
private theorem box19941_25_gram340_run32_eq : (box19941_25_gram340_run0.bind (run row19941Orientation.signs 32 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b7419041612074bab26561b460b4b9749174b671b741612074bab6a797b460b491a4a974a6748073b671b74164b074bab6a7a67487b364b1b671b74174bab74174bab74174ba)) = box19941_25_gram340_run32 := by decide +kernel

private def box19941_25_gram340_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram340_run32.bind (run row19941Orientation.signs 17 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b74190416120))).map Grid.toRows)
private def box19941_25_gram340_run64 : Option (Grid 12) := box19941_25_gram340_run64Rows.map Grid.ofRows
private theorem box19941_25_gram340_run64_eq : (box19941_25_gram340_run32.bind (run row19941Orientation.signs 17 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b74190416120)) = box19941_25_gram340_run64 := by decide +kernel

private theorem box19941_25_gram340_run : box19941_25_gram338_right.bind (run row19941Orientation.signs 81 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b7419041612074bab26561b460b4b9749174b671b741612074bab6a797b460b491a4a974a6748073b671b74164b074bab6a7a67487b364b1b671b74174bab74174bab74174bab74174bab741612074ba6175605250b140b16571a051b74174ba71bab754b073703174ba75b470b4b75475ba74ba71baa5b4a1b481b3b65254b1b251b051b731) = box19941_25_gram340_run64 :=
  run_from_eq row19941Orientation.signs 32 49 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b7419041612074bab26561b460b4b9749174b671b741612074bab6a797b460b491a4a974a6748073b671b74164b074bab6a7a67487b364b1b671b74174bab74174bab74174bab74174bab741612074ba6175605250b140b16571a051b74174ba71bab754b073703174ba75b470b4b75475ba74ba71baa5b4a1b481b3b65254b1b251b051b731 box19941_25_gram340_run0_eq (run_from_eq row19941Orientation.signs 32 17 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b7419041612074bab26561b460b4b9749174b671b741612074bab6a797b460b491a4a974a6748073b671b74164b074bab6a7a67487b364b1b671b74174bab74174bab74174ba box19941_25_gram340_run32_eq (box19941_25_gram340_run64_eq))

private def box19941_25_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram340_run64 0 0 3 11 (-106521794291262) false).map Grid.toRows)
private def box19941_25_gram340_left : Option (Grid 12) := box19941_25_gram340_leftRows.map Grid.ofRows
private theorem box19941_25_gram340_left_eq : splitChild? row19941Orientation.signs box19941_25_gram340_run64 0 0 3 11 (-106521794291262) false = box19941_25_gram340_left := by decide +kernel

private def box19941_25_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram340_run64 0 0 3 11 (-106521794291262) true).map Grid.toRows)
private def box19941_25_gram340_right : Option (Grid 12) := box19941_25_gram340_rightRows.map Grid.ofRows
private theorem box19941_25_gram340_right_eq : splitChild? row19941Orientation.signs box19941_25_gram340_run64 0 0 3 11 (-106521794291262) true = box19941_25_gram340_right := by decide +kernel

private def box19941_25_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram340_left.bind (run row19941Orientation.signs 32 0xa1404097a196a096a076a0b47094a974a67491749074906261526052653250b140b1b09163b0b6906490b9806370974074bab6a770946094a67491749074b0738073906292b19761b7416120))).map Grid.toRows)
private def box19941_25_gram341_run0 : Option (Grid 12) := box19941_25_gram341_run0Rows.map Grid.ofRows
private theorem box19941_25_gram341_run0_eq : (box19941_25_gram340_left.bind (run row19941Orientation.signs 32 0xa1404097a196a096a076a0b47094a974a67491749074906261526052653250b140b1b09163b0b6906490b9806370974074bab6a770946094a67491749074b0738073906292b19761b7416120)) = box19941_25_gram341_run0 := by decide +kernel

private def box19941_25_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram341_run0.bind (run row19941Orientation.signs 6 0xa1404097a196a096a076a0b4))).map Grid.toRows)
private def box19941_25_gram341_run32 : Option (Grid 12) := box19941_25_gram341_run32Rows.map Grid.ofRows
private theorem box19941_25_gram341_run32_eq : (box19941_25_gram341_run0.bind (run row19941Orientation.signs 6 0xa1404097a196a096a076a0b4)) = box19941_25_gram341_run32 := by decide +kernel

private theorem box19941_25_gram341_run : box19941_25_gram340_left.bind (run row19941Orientation.signs 38 0xa1404097a196a096a076a0b47094a974a67491749074906261526052653250b140b1b09163b0b6906490b9806370974074bab6a770946094a67491749074b0738073906292b19761b7416120) = box19941_25_gram341_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xa1404097a196a096a076a0b47094a974a67491749074906261526052653250b140b1b09163b0b6906490b9806370974074bab6a770946094a67491749074b0738073906292b19761b7416120 box19941_25_gram341_run0_eq (box19941_25_gram341_run32_eq)

def box19941_25_gram341 : Tree 12 := .close 38 0xa1404097a196a096a076a0b47094a974a67491749074906261526052653250b140b1b09163b0b6906490b9806370974074bab6a770946094a67491749074b0738073906292b19761b7416120
private theorem box19941_25_gram341_checked : box19941_25_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram340_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram341_run (by decide +kernel)

private def box19941_25_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram340_right.bind (run row19941Orientation.signs 32 0xb1a6a196a16561b4a5b3a563b653a65353626152653263b02130321063b8a3b7b6a7649721b56094a974a67491749074b073b2539062b6719761b74164906120))).map Grid.toRows)
private def box19941_25_gram342_run0 : Option (Grid 12) := box19941_25_gram342_run0Rows.map Grid.ofRows
private theorem box19941_25_gram342_run0_eq : (box19941_25_gram340_right.bind (run row19941Orientation.signs 32 0xb1a6a196a16561b4a5b3a563b653a65353626152653263b02130321063b8a3b7b6a7649721b56094a974a67491749074b073b2539062b6719761b74164906120)) = box19941_25_gram342_run0 := by decide +kernel

private theorem box19941_25_gram342_run : box19941_25_gram340_right.bind (run row19941Orientation.signs 32 0xb1a6a196a16561b4a5b3a563b653a65353626152653263b02130321063b8a3b7b6a7649721b56094a974a67491749074b073b2539062b6719761b74164906120) = box19941_25_gram342_run0 :=
  box19941_25_gram342_run0_eq

def box19941_25_gram342 : Tree 12 := .close 32 0xb1a6a196a16561b4a5b3a563b653a65353626152653263b02130321063b8a3b7b6a7649721b56094a974a67491749074b073b2539062b6719761b74164906120
private theorem box19941_25_gram342_checked : box19941_25_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram340_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram342_run (by decide +kernel)

def box19941_25_gram340 : Tree 12 := .split 81 0x74bab26561b46094b9749174907487b3906264b192b19081b6719761b7419041612074bab26561b460b4b9749174b671b741612074bab6a797b460b491a4a974a6748073b671b74164b074bab6a7a67487b364b1b671b74174bab74174bab74174bab74174bab741612074ba6175605250b140b16571a051b74174ba71bab754b073703174ba75b470b4b75475ba74ba71baa5b4a1b481b3b65254b1b251b051b731 3 11 (-106521794291262) box19941_25_gram341 box19941_25_gram342
private theorem box19941_25_gram340_checked : box19941_25_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram338_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram340_run box19941_25_gram340_left_eq box19941_25_gram340_right_eq box19941_25_gram341_checked box19941_25_gram342_checked

def box19941_25_gram338 : Tree 12 := .split 0 0x0 1 11 (83839848594065) box19941_25_gram339 box19941_25_gram340
private theorem box19941_25_gram338_checked : box19941_25_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram337_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram338_run box19941_25_gram338_left_eq box19941_25_gram338_right_eq box19941_25_gram339_checked box19941_25_gram340_checked

private def box19941_25_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram337_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1))).map Grid.toRows)
private def box19941_25_gram343_run0 : Option (Grid 12) := box19941_25_gram343_run0Rows.map Grid.ofRows
private theorem box19941_25_gram343_run0_eq : (box19941_25_gram337_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1)) = box19941_25_gram343_run0 := by decide +kernel

private theorem box19941_25_gram343_run : box19941_25_gram337_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1) = box19941_25_gram343_run0 :=
  box19941_25_gram343_run0_eq

def box19941_25_gram343 : Tree 12 := .close 8 0xb2312130321021b5b253b251215353b1
private theorem box19941_25_gram343_checked : box19941_25_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram337_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram343_run (by decide +kernel)

def box19941_25_gram337 : Tree 12 := .split 0 0x0 3 11 (-95180821442664) box19941_25_gram338 box19941_25_gram343
private theorem box19941_25_gram337_checked : box19941_25_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram336_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram337_run box19941_25_gram337_left_eq box19941_25_gram337_right_eq box19941_25_gram338_checked box19941_25_gram343_checked

private def box19941_25_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram336_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram344_run0 : Option (Grid 12) := box19941_25_gram344_run0Rows.map Grid.ofRows
private theorem box19941_25_gram344_run0_eq : (box19941_25_gram336_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram344_run0 := by decide +kernel

private theorem box19941_25_gram344_run : box19941_25_gram336_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram344_run0 :=
  box19941_25_gram344_run0_eq

private def box19941_25_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram344_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram344_left : Option (Grid 12) := box19941_25_gram344_leftRows.map Grid.ofRows
private theorem box19941_25_gram344_left_eq : splitChild? row19941Orientation.signs box19941_25_gram344_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram344_left := by decide +kernel

private def box19941_25_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram344_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram344_right : Option (Grid 12) := box19941_25_gram344_rightRows.map Grid.ofRows
private theorem box19941_25_gram344_right_eq : splitChild? row19941Orientation.signs box19941_25_gram344_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram344_right := by decide +kernel

private def box19941_25_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram344_left.bind (run row19941Orientation.signs 10 0xba71b74174ba71bab7a1b74174bab74174bab731))).map Grid.toRows)
private def box19941_25_gram345_run0 : Option (Grid 12) := box19941_25_gram345_run0Rows.map Grid.ofRows
private theorem box19941_25_gram345_run0_eq : (box19941_25_gram344_left.bind (run row19941Orientation.signs 10 0xba71b74174ba71bab7a1b74174bab74174bab731)) = box19941_25_gram345_run0 := by decide +kernel

private theorem box19941_25_gram345_run : box19941_25_gram344_left.bind (run row19941Orientation.signs 10 0xba71b74174ba71bab7a1b74174bab74174bab731) = box19941_25_gram345_run0 :=
  box19941_25_gram345_run0_eq

def box19941_25_gram345 : Tree 12 := .close 10 0xba71b74174ba71bab7a1b74174bab74174bab731
private theorem box19941_25_gram345_checked : box19941_25_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram344_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram345_run (by decide +kernel)

private def box19941_25_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram344_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1))).map Grid.toRows)
private def box19941_25_gram346_run0 : Option (Grid 12) := box19941_25_gram346_run0Rows.map Grid.ofRows
private theorem box19941_25_gram346_run0_eq : (box19941_25_gram344_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1)) = box19941_25_gram346_run0 := by decide +kernel

private theorem box19941_25_gram346_run : box19941_25_gram344_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1) = box19941_25_gram346_run0 :=
  box19941_25_gram346_run0_eq

def box19941_25_gram346 : Tree 12 := .close 8 0xb2312130321021b5b253b251215353b1
private theorem box19941_25_gram346_checked : box19941_25_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram344_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram346_run (by decide +kernel)

def box19941_25_gram344 : Tree 12 := .split 1 0xa1b4 3 11 (-95180821442664) box19941_25_gram345 box19941_25_gram346
private theorem box19941_25_gram344_checked : box19941_25_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram336_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram344_run box19941_25_gram344_left_eq box19941_25_gram344_right_eq box19941_25_gram345_checked box19941_25_gram346_checked

def box19941_25_gram336 : Tree 12 := .split 0 0x0 4 11 (95180821442663) box19941_25_gram337 box19941_25_gram344
theorem box19941_25_gram336_checked : box19941_25_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram335_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram336_run box19941_25_gram336_left_eq box19941_25_gram336_right_eq box19941_25_gram337_checked box19941_25_gram344_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
