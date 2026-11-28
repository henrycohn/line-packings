module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram437_left.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1))).map Grid.toRows)
private def box19941_30_gram438_run0 : Option (Grid 12) := box19941_30_gram438_run0Rows.map Grid.ofRows
private theorem box19941_30_gram438_run0_eq : (box19941_30_gram437_left.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1)) = box19941_30_gram438_run0 := by decide +kernel

private theorem box19941_30_gram438_run : box19941_30_gram437_left.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1) = box19941_30_gram438_run0 :=
  box19941_30_gram438_run0_eq

private def box19941_30_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram438_run0 0 0 3 11 (-95088274639824) false).map Grid.toRows)
private def box19941_30_gram438_left : Option (Grid 12) := box19941_30_gram438_leftRows.map Grid.ofRows
private theorem box19941_30_gram438_left_eq : splitChild? row19941Orientation.signs box19941_30_gram438_run0 0 0 3 11 (-95088274639824) false = box19941_30_gram438_left := by decide +kernel

private def box19941_30_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram438_run0 0 0 3 11 (-95088274639824) true).map Grid.toRows)
private def box19941_30_gram438_right : Option (Grid 12) := box19941_30_gram438_rightRows.map Grid.ofRows
private theorem box19941_30_gram438_right_eq : splitChild? row19941Orientation.signs box19941_30_gram438_run0 0 0 3 11 (-95088274639824) true = box19941_30_gram438_right := by decide +kernel

private def box19941_30_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram438_left.bind (run row19941Orientation.signs 8 0x70b4b0737081403174ba87b381b3b731))).map Grid.toRows)
private def box19941_30_gram439_run0 : Option (Grid 12) := box19941_30_gram439_run0Rows.map Grid.ofRows
private theorem box19941_30_gram439_run0_eq : (box19941_30_gram438_left.bind (run row19941Orientation.signs 8 0x70b4b0737081403174ba87b381b3b731)) = box19941_30_gram439_run0 := by decide +kernel

private theorem box19941_30_gram439_run : box19941_30_gram438_left.bind (run row19941Orientation.signs 8 0x70b4b0737081403174ba87b381b3b731) = box19941_30_gram439_run0 :=
  box19941_30_gram439_run0_eq

private def box19941_30_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram439_run0 0 0 1 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram439_left : Option (Grid 12) := box19941_30_gram439_leftRows.map Grid.ofRows
private theorem box19941_30_gram439_left_eq : splitChild? row19941Orientation.signs box19941_30_gram439_run0 0 0 1 11 (108467895340888) false = box19941_30_gram439_left := by decide +kernel

private def box19941_30_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram439_run0 0 0 1 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram439_right : Option (Grid 12) := box19941_30_gram439_rightRows.map Grid.ofRows
private theorem box19941_30_gram439_right_eq : splitChild? row19941Orientation.signs box19941_30_gram439_run0 0 0 1 11 (108467895340888) true = box19941_30_gram439_right := by decide +kernel

private def box19941_30_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram439_left.bind (run row19941Orientation.signs 13 0x63206120605250b1b073b341a9746571435154b1b251b051b731))).map Grid.toRows)
private def box19941_30_gram440_run0 : Option (Grid 12) := box19941_30_gram440_run0Rows.map Grid.ofRows
private theorem box19941_30_gram440_run0_eq : (box19941_30_gram439_left.bind (run row19941Orientation.signs 13 0x63206120605250b1b073b341a9746571435154b1b251b051b731)) = box19941_30_gram440_run0 := by decide +kernel

private theorem box19941_30_gram440_run : box19941_30_gram439_left.bind (run row19941Orientation.signs 13 0x63206120605250b1b073b341a9746571435154b1b251b051b731) = box19941_30_gram440_run0 :=
  box19941_30_gram440_run0_eq

private def box19941_30_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram440_run0 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram440_left : Option (Grid 12) := box19941_30_gram440_leftRows.map Grid.ofRows
private theorem box19941_30_gram440_left_eq : splitChild? row19941Orientation.signs box19941_30_gram440_run0 0 0 4 11 (86013174373092) false = box19941_30_gram440_left := by decide +kernel

private def box19941_30_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram440_run0 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram440_right : Option (Grid 12) := box19941_30_gram440_rightRows.map Grid.ofRows
private theorem box19941_30_gram440_right_eq : splitChild? row19941Orientation.signs box19941_30_gram440_run0 0 0 4 11 (86013174373092) true = box19941_30_gram440_right := by decide +kernel

private def box19941_30_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram440_left.bind (run row19941Orientation.signs 27 0xb6a7a6536532b341a341403164b063206120b6a791a4a6536052653250b1b67165714351a341403143ba71baa5b4a1b4b07354b1b341))).map Grid.toRows)
private def box19941_30_gram441_run0 : Option (Grid 12) := box19941_30_gram441_run0Rows.map Grid.ofRows
private theorem box19941_30_gram441_run0_eq : (box19941_30_gram440_left.bind (run row19941Orientation.signs 27 0xb6a7a6536532b341a341403164b063206120b6a791a4a6536052653250b1b67165714351a341403143ba71baa5b4a1b4b07354b1b341)) = box19941_30_gram441_run0 := by decide +kernel

private theorem box19941_30_gram441_run : box19941_30_gram440_left.bind (run row19941Orientation.signs 27 0xb6a7a6536532b341a341403164b063206120b6a791a4a6536052653250b1b67165714351a341403143ba71baa5b4a1b4b07354b1b341) = box19941_30_gram441_run0 :=
  box19941_30_gram441_run0_eq

private def box19941_30_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram441_run0 0 0 3 11 (-102133040644810) false).map Grid.toRows)
private def box19941_30_gram441_left : Option (Grid 12) := box19941_30_gram441_leftRows.map Grid.ofRows
private theorem box19941_30_gram441_left_eq : splitChild? row19941Orientation.signs box19941_30_gram441_run0 0 0 3 11 (-102133040644810) false = box19941_30_gram441_left := by decide +kernel

private def box19941_30_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram441_run0 0 0 3 11 (-102133040644810) true).map Grid.toRows)
private def box19941_30_gram441_right : Option (Grid 12) := box19941_30_gram441_rightRows.map Grid.ofRows
private theorem box19941_30_gram441_right_eq : splitChild? row19941Orientation.signs box19941_30_gram441_run0 0 0 3 11 (-102133040644810) true = box19941_30_gram441_right := by decide +kernel

private def box19941_30_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram441_left.bind (run row19941Orientation.signs 32 0xb65353626532b6a15341321043ba219663a561a5a36561b49174b6a3a563a6536152653253b192b1978164b063b0b630b6a760b4b9749174a653b25397816381b671b341a341403164b06120321074ba43bab6a7b26561b460b487b381b361b32153605253b143b150b1b671b731b031))).map Grid.toRows)
private def box19941_30_gram442_run0 : Option (Grid 12) := box19941_30_gram442_run0Rows.map Grid.ofRows
private theorem box19941_30_gram442_run0_eq : (box19941_30_gram441_left.bind (run row19941Orientation.signs 32 0xb65353626532b6a15341321043ba219663a561a5a36561b49174b6a3a563a6536152653253b192b1978164b063b0b630b6a760b4b9749174a653b25397816381b671b341a341403164b06120321074ba43bab6a7b26561b460b487b381b361b32153605253b143b150b1b671b731b031)) = box19941_30_gram442_run0 := by decide +kernel

private def box19941_30_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram442_run0.bind (run row19941Orientation.signs 24 0xb65353626532b6a15341321043ba219663a561a5a36561b49174b6a3a563a6536152653253b192b1978164b063b0b630))).map Grid.toRows)
private def box19941_30_gram442_run32 : Option (Grid 12) := box19941_30_gram442_run32Rows.map Grid.ofRows
private theorem box19941_30_gram442_run32_eq : (box19941_30_gram442_run0.bind (run row19941Orientation.signs 24 0xb65353626532b6a15341321043ba219663a561a5a36561b49174b6a3a563a6536152653253b192b1978164b063b0b630)) = box19941_30_gram442_run32 := by decide +kernel

private theorem box19941_30_gram442_run : box19941_30_gram441_left.bind (run row19941Orientation.signs 56 0xb65353626532b6a15341321043ba219663a561a5a36561b49174b6a3a563a6536152653253b192b1978164b063b0b630b6a760b4b9749174a653b25397816381b671b341a341403164b06120321074ba43bab6a7b26561b460b487b381b361b32153605253b143b150b1b671b731b031) = box19941_30_gram442_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0xb65353626532b6a15341321043ba219663a561a5a36561b49174b6a3a563a6536152653253b192b1978164b063b0b630b6a760b4b9749174a653b25397816381b671b341a341403164b06120321074ba43bab6a7b26561b460b487b381b361b32153605253b143b150b1b671b731b031 box19941_30_gram442_run0_eq (box19941_30_gram442_run32_eq)

def box19941_30_gram442 : Tree 12 := .close 56 0xb65353626532b6a15341321043ba219663a561a5a36561b49174b6a3a563a6536152653253b192b1978164b063b0b630b6a760b4b9749174a653b25397816381b671b341a341403164b06120321074ba43bab6a7b26561b460b487b381b361b32153605253b143b150b1b671b731b031
private theorem box19941_30_gram442_checked : box19941_30_gram442.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram441_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram442_run (by decide +kernel)

private def box19941_30_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram441_right.bind (run row19941Orientation.signs 32 0xa362a34163b0321063b8a2b360b3b25321535362b63221306320321021b5b2535362b671435121303210b6a721b5b25353626152321021b5b2535362a63221306320321021b5a653b253a2536052653250b1534121306320321043ba21b5b073b253))).map Grid.toRows)
private def box19941_30_gram443_run0 : Option (Grid 12) := box19941_30_gram443_run0Rows.map Grid.ofRows
private theorem box19941_30_gram443_run0_eq : (box19941_30_gram441_right.bind (run row19941Orientation.signs 32 0xa362a34163b0321063b8a2b360b3b25321535362b63221306320321021b5b2535362b671435121303210b6a721b5b25353626152321021b5b2535362a63221306320321021b5a653b253a2536052653250b1534121306320321043ba21b5b073b253)) = box19941_30_gram443_run0 := by decide +kernel

private def box19941_30_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram443_run0.bind (run row19941Orientation.signs 17 0xa362a34163b0321063b8a2b360b3b25321535362b63221306320321021b5b2535362))).map Grid.toRows)
private def box19941_30_gram443_run32 : Option (Grid 12) := box19941_30_gram443_run32Rows.map Grid.ofRows
private theorem box19941_30_gram443_run32_eq : (box19941_30_gram443_run0.bind (run row19941Orientation.signs 17 0xa362a34163b0321063b8a2b360b3b25321535362b63221306320321021b5b2535362)) = box19941_30_gram443_run32 := by decide +kernel

private theorem box19941_30_gram443_run : box19941_30_gram441_right.bind (run row19941Orientation.signs 49 0xa362a34163b0321063b8a2b360b3b25321535362b63221306320321021b5b2535362b671435121303210b6a721b5b25353626152321021b5b2535362a63221306320321021b5a653b253a2536052653250b1534121306320321043ba21b5b073b253) = box19941_30_gram443_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xa362a34163b0321063b8a2b360b3b25321535362b63221306320321021b5b2535362b671435121303210b6a721b5b25353626152321021b5b2535362a63221306320321021b5a653b253a2536052653250b1534121306320321043ba21b5b073b253 box19941_30_gram443_run0_eq (box19941_30_gram443_run32_eq)

def box19941_30_gram443 : Tree 12 := .close 49 0xa362a34163b0321063b8a2b360b3b25321535362b63221306320321021b5b2535362b671435121303210b6a721b5b25353626152321021b5b2535362a63221306320321021b5a653b253a2536052653250b1534121306320321043ba21b5b073b253
private theorem box19941_30_gram443_checked : box19941_30_gram443.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram441_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram443_run (by decide +kernel)

def box19941_30_gram441 : Tree 12 := .split 27 0xb6a7a6536532b341a341403164b063206120b6a791a4a6536052653250b1b67165714351a341403143ba71baa5b4a1b4b07354b1b341 3 11 (-102133040644810) box19941_30_gram442 box19941_30_gram443
private theorem box19941_30_gram441_checked : box19941_30_gram441.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram440_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram441_run box19941_30_gram441_left_eq box19941_30_gram441_right_eq box19941_30_gram442_checked box19941_30_gram443_checked

private def box19941_30_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram440_right.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba63b8b6a764a7b26561b460b4b97491746152653264b1b671b74174ba63b8b6a764a797b461b4a6746152653264b19081b671b741904174ba63b8b6a7a67491746152653264b1b671b741612074ba63b8b6a7617597b475b491a4a974605250b1b7a1b671a6716571a051b741403174ba43ba71baa9b4a5b4a1b4b07354b1b341))).map Grid.toRows)
private def box19941_30_gram444_run0 : Option (Grid 12) := box19941_30_gram444_run0Rows.map Grid.ofRows
private theorem box19941_30_gram444_run0_eq : (box19941_30_gram440_right.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba63b8b6a764a7b26561b460b4b97491746152653264b1b671b74174ba63b8b6a764a797b461b4a6746152653264b19081b671b741904174ba63b8b6a7a67491746152653264b1b671b741612074ba63b8b6a7617597b475b491a4a974605250b1b7a1b671a6716571a051b741403174ba43ba71baa9b4a5b4a1b4b07354b1b341)) = box19941_30_gram444_run0 := by decide +kernel

private def box19941_30_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram444_run0.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba63b8b6a764a7b26561b460b4b97491746152653264b1b671b74174ba63b8b6a764a797b461b4a6746152653264b19081b671b741904174ba63b8b6a7a6749174))).map Grid.toRows)
private def box19941_30_gram444_run32 : Option (Grid 12) := box19941_30_gram444_run32Rows.map Grid.ofRows
private theorem box19941_30_gram444_run32_eq : (box19941_30_gram444_run0.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba63b8b6a764a7b26561b460b4b97491746152653264b1b671b74174ba63b8b6a764a797b461b4a6746152653264b19081b671b741904174ba63b8b6a7a6749174)) = box19941_30_gram444_run32 := by decide +kernel

private def box19941_30_gram444_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram444_run32.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba))).map Grid.toRows)
private def box19941_30_gram444_run64 : Option (Grid 12) := box19941_30_gram444_run64Rows.map Grid.ofRows
private theorem box19941_30_gram444_run64_eq : (box19941_30_gram444_run32.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba)) = box19941_30_gram444_run64 := by decide +kernel

private def box19941_30_gram444_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram444_run64.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1))).map Grid.toRows)
private def box19941_30_gram444_run96 : Option (Grid 12) := box19941_30_gram444_run96Rows.map Grid.ofRows
private theorem box19941_30_gram444_run96_eq : (box19941_30_gram444_run64.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1)) = box19941_30_gram444_run96 := by decide +kernel

private def box19941_30_gram444_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram444_run96.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b9749174))).map Grid.toRows)
private def box19941_30_gram444_run128 : Option (Grid 12) := box19941_30_gram444_run128Rows.map Grid.ofRows
private theorem box19941_30_gram444_run128_eq : (box19941_30_gram444_run96.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b9749174)) = box19941_30_gram444_run128 := by decide +kernel

private def box19941_30_gram444_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram444_run128.bind (run row19941Orientation.signs 7 0x1053536265b1b6a1502163b02130))).map Grid.toRows)
private def box19941_30_gram444_run160 : Option (Grid 12) := box19941_30_gram444_run160Rows.map Grid.ofRows
private theorem box19941_30_gram444_run160_eq : (box19941_30_gram444_run128.bind (run row19941Orientation.signs 7 0x1053536265b1b6a1502163b02130)) = box19941_30_gram444_run160 := by decide +kernel

private theorem box19941_30_gram444_run : box19941_30_gram440_right.bind (run row19941Orientation.signs 167 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba63b8b6a764a7b26561b460b4b97491746152653264b1b671b74174ba63b8b6a764a797b461b4a6746152653264b19081b671b741904174ba63b8b6a7a67491746152653264b1b671b741612074ba63b8b6a7617597b475b491a4a974605250b1b7a1b671a6716571a051b741403174ba43ba71baa9b4a5b4a1b4b07354b1b341) = box19941_30_gram444_run160 :=
  run_from_eq row19941Orientation.signs 32 135 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba63b8b6a764a7b26561b460b4b97491746152653264b1b671b74174ba63b8b6a764a797b461b4a6746152653264b19081b671b741904174ba63b8b6a7a67491746152653264b1b671b741612074ba63b8b6a7617597b475b491a4a974605250b1b7a1b671a6716571a051b741403174ba43ba71baa9b4a5b4a1b4b07354b1b341 box19941_30_gram444_run0_eq (run_from_eq row19941Orientation.signs 32 103 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba63b8b6a764a7b26561b460b4b97491746152653264b1b671b74174ba63b8b6a764a797b461b4a6746152653264b19081b671b741904174ba63b8b6a7a6749174 box19941_30_gram444_run32_eq (run_from_eq row19941Orientation.signs 32 71 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba box19941_30_gram444_run64_eq (run_from_eq row19941Orientation.signs 32 39 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1 box19941_30_gram444_run96_eq (run_from_eq row19941Orientation.signs 32 7 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b9749174 box19941_30_gram444_run128_eq (box19941_30_gram444_run160_eq)))))

def box19941_30_gram444 : Tree 12 := .close 167 0x1053536265b1b6a1502163b021306120321060a7219661b470946094a6749174906261526532b6916391927164909740724021309310321074bab6a7649772964296219661b470946094b97491749074725390626152653264b192b142b1b2a1b691b741974074ba63b8b6a76497a296a67575b461b46094b974a974b67491749074b25390626152653264b192b1b2a1b6719761b741754174ba63b8b6a764a7a2964296a675b26575b461b46094b974a974b674a6749174907490626152653264b192b1b6719761b741754174ba63b8b6a764a7b26561b460b4b97491746152653264b1b671b74174ba63b8b6a764a797b461b4a6746152653264b19081b671b741904174ba63b8b6a7a67491746152653264b1b671b741612074ba63b8b6a7617597b475b491a4a974605250b1b7a1b671a6716571a051b741403174ba43ba71baa9b4a5b4a1b4b07354b1b341
private theorem box19941_30_gram444_checked : box19941_30_gram444.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram440_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram444_run (by decide +kernel)

def box19941_30_gram440 : Tree 12 := .split 13 0x63206120605250b1b073b341a9746571435154b1b251b051b731 4 11 (86013174373092) box19941_30_gram441 box19941_30_gram444
private theorem box19941_30_gram440_checked : box19941_30_gram440.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram439_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram440_run box19941_30_gram440_left_eq box19941_30_gram440_right_eq box19941_30_gram441_checked box19941_30_gram444_checked

private def box19941_30_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram439_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram445_run0 : Option (Grid 12) := box19941_30_gram445_run0Rows.map Grid.ofRows
private theorem box19941_30_gram445_run0_eq : (box19941_30_gram439_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram445_run0 := by decide +kernel

private theorem box19941_30_gram445_run : box19941_30_gram439_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram445_run0 :=
  box19941_30_gram445_run0_eq

def box19941_30_gram445 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram445_checked : box19941_30_gram445.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram439_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram445_run (by decide +kernel)

def box19941_30_gram439 : Tree 12 := .split 8 0x70b4b0737081403174ba87b381b3b731 1 11 (108467895340888) box19941_30_gram440 box19941_30_gram445
private theorem box19941_30_gram439_checked : box19941_30_gram439.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram438_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram439_run box19941_30_gram439_left_eq box19941_30_gram439_right_eq box19941_30_gram440_checked box19941_30_gram445_checked

private def box19941_30_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram438_right.bind (run row19941Orientation.signs 3 0x43ba21b5b253))).map Grid.toRows)
private def box19941_30_gram446_run0 : Option (Grid 12) := box19941_30_gram446_run0Rows.map Grid.ofRows
private theorem box19941_30_gram446_run0_eq : (box19941_30_gram438_right.bind (run row19941Orientation.signs 3 0x43ba21b5b253)) = box19941_30_gram446_run0 := by decide +kernel

private theorem box19941_30_gram446_run : box19941_30_gram438_right.bind (run row19941Orientation.signs 3 0x43ba21b5b253) = box19941_30_gram446_run0 :=
  box19941_30_gram446_run0_eq

private def box19941_30_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram446_run0 0 0 1 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram446_left : Option (Grid 12) := box19941_30_gram446_leftRows.map Grid.ofRows
private theorem box19941_30_gram446_left_eq : splitChild? row19941Orientation.signs box19941_30_gram446_run0 0 0 1 11 (108467895340888) false = box19941_30_gram446_left := by decide +kernel

private def box19941_30_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram446_run0 0 0 1 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram446_right : Option (Grid 12) := box19941_30_gram446_rightRows.map Grid.ofRows
private theorem box19941_30_gram446_right_eq : splitChild? row19941Orientation.signs box19941_30_gram446_run0 0 0 1 11 (108467895340888) true = box19941_30_gram446_right := by decide +kernel

private def box19941_30_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram446_left.bind (run row19941Orientation.signs 30 0xa36263203210a276a3b521b5a2b372b3a653b2537253536260526532502121306320321021b5a354b25353626532a5b1657121306320321021b5a1b4))).map Grid.toRows)
private def box19941_30_gram447_run0 : Option (Grid 12) := box19941_30_gram447_run0Rows.map Grid.ofRows
private theorem box19941_30_gram447_run0_eq : (box19941_30_gram446_left.bind (run row19941Orientation.signs 30 0xa36263203210a276a3b521b5a2b372b3a653b2537253536260526532502121306320321021b5a354b25353626532a5b1657121306320321021b5a1b4)) = box19941_30_gram447_run0 := by decide +kernel

private theorem box19941_30_gram447_run : box19941_30_gram446_left.bind (run row19941Orientation.signs 30 0xa36263203210a276a3b521b5a2b372b3a653b2537253536260526532502121306320321021b5a354b25353626532a5b1657121306320321021b5a1b4) = box19941_30_gram447_run0 :=
  box19941_30_gram447_run0_eq

def box19941_30_gram447 : Tree 12 := .close 30 0xa36263203210a276a3b521b5a2b372b3a653b2537253536260526532502121306320321021b5a354b25353626532a5b1657121306320321021b5a1b4
private theorem box19941_30_gram447_checked : box19941_30_gram447.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram446_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram447_run (by decide +kernel)

private def box19941_30_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram446_right.bind (run row19941Orientation.signs 20 0x6532632060526571612075b46153605265715041403174bab7544351754174ba81b354b1b051b731))).map Grid.toRows)
private def box19941_30_gram448_run0 : Option (Grid 12) := box19941_30_gram448_run0Rows.map Grid.ofRows
private theorem box19941_30_gram448_run0_eq : (box19941_30_gram446_right.bind (run row19941Orientation.signs 20 0x6532632060526571612075b46153605265715041403174bab7544351754174ba81b354b1b051b731)) = box19941_30_gram448_run0 := by decide +kernel

private theorem box19941_30_gram448_run : box19941_30_gram446_right.bind (run row19941Orientation.signs 20 0x6532632060526571612075b46153605265715041403174bab7544351754174ba81b354b1b051b731) = box19941_30_gram448_run0 :=
  box19941_30_gram448_run0_eq

private def box19941_30_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram448_run0 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram448_left : Option (Grid 12) := box19941_30_gram448_leftRows.map Grid.ofRows
private theorem box19941_30_gram448_left_eq : splitChild? row19941Orientation.signs box19941_30_gram448_run0 0 0 4 11 (86013174373092) false = box19941_30_gram448_left := by decide +kernel

private def box19941_30_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram448_run0 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram448_right : Option (Grid 12) := box19941_30_gram448_rightRows.map Grid.ofRows
private theorem box19941_30_gram448_right_eq : splitChild? row19941Orientation.signs box19941_30_gram448_run0 0 0 4 11 (86013174373092) true = box19941_30_gram448_right := by decide +kernel

private def box19941_30_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram448_left.bind (run row19941Orientation.signs 32 0xb2a5b26565a3b2a3a563a263b653653263b0b632b6a7a63060b3603263203210b6a721b5b754b253a63221306320321074ba21b5b754a653b253a2536052a341b041504140312130321074ba75b4b7544351a051534174ba43baa5b4a1b4b75454b1))).map Grid.toRows)
private def box19941_30_gram449_run0 : Option (Grid 12) := box19941_30_gram449_run0Rows.map Grid.ofRows
private theorem box19941_30_gram449_run0_eq : (box19941_30_gram448_left.bind (run row19941Orientation.signs 32 0xb2a5b26565a3b2a3a563a263b653653263b0b632b6a7a63060b3603263203210b6a721b5b754b253a63221306320321074ba21b5b754a653b253a2536052a341b041504140312130321074ba75b4b7544351a051534174ba43baa5b4a1b4b75454b1)) = box19941_30_gram449_run0 := by decide +kernel

private def box19941_30_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram449_run0.bind (run row19941Orientation.signs 17 0xb2a5b26565a3b2a3a563a263b653653263b0b632b6a7a63060b3603263203210b6a7))).map Grid.toRows)
private def box19941_30_gram449_run32 : Option (Grid 12) := box19941_30_gram449_run32Rows.map Grid.ofRows
private theorem box19941_30_gram449_run32_eq : (box19941_30_gram449_run0.bind (run row19941Orientation.signs 17 0xb2a5b26565a3b2a3a563a263b653653263b0b632b6a7a63060b3603263203210b6a7)) = box19941_30_gram449_run32 := by decide +kernel

private theorem box19941_30_gram449_run : box19941_30_gram448_left.bind (run row19941Orientation.signs 49 0xb2a5b26565a3b2a3a563a263b653653263b0b632b6a7a63060b3603263203210b6a721b5b754b253a63221306320321074ba21b5b754a653b253a2536052a341b041504140312130321074ba75b4b7544351a051534174ba43baa5b4a1b4b75454b1) = box19941_30_gram449_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb2a5b26565a3b2a3a563a263b653653263b0b632b6a7a63060b3603263203210b6a721b5b754b253a63221306320321074ba21b5b754a653b253a2536052a341b041504140312130321074ba75b4b7544351a051534174ba43baa5b4a1b4b75454b1 box19941_30_gram449_run0_eq (box19941_30_gram449_run32_eq)

def box19941_30_gram449 : Tree 12 := .close 49 0xb2a5b26565a3b2a3a563a263b653653263b0b632b6a7a63060b3603263203210b6a721b5b754b253a63221306320321074ba21b5b754a653b253a2536052a341b041504140312130321074ba75b4b7544351a051534174ba43baa5b4a1b4b75454b1
private theorem box19941_30_gram449_checked : box19941_30_gram449.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram448_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram449_run (by decide +kernel)

private def box19941_30_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram448_right.bind (run row19941Orientation.signs 32 0xb9749174a65365329781904121306320321074ba21b59174b754b253a25397812130321074ba93b891a4b974a974b75487b3b74174ba75b4b7546052a34153415041403174ba43ba71baa9b4a5b475b4a1b470b4b75454b1))).map Grid.toRows)
private def box19941_30_gram450_run0 : Option (Grid 12) := box19941_30_gram450_run0Rows.map Grid.ofRows
private theorem box19941_30_gram450_run0_eq : (box19941_30_gram448_right.bind (run row19941Orientation.signs 32 0xb9749174a65365329781904121306320321074ba21b59174b754b253a25397812130321074ba93b891a4b974a974b75487b3b74174ba75b4b7546052a34153415041403174ba43ba71baa9b4a5b475b4a1b470b4b75454b1)) = box19941_30_gram450_run0 := by decide +kernel

private def box19941_30_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram450_run0.bind (run row19941Orientation.signs 12 0xb9749174a65365329781904121306320321074ba21b59174))).map Grid.toRows)
private def box19941_30_gram450_run32 : Option (Grid 12) := box19941_30_gram450_run32Rows.map Grid.ofRows
private theorem box19941_30_gram450_run32_eq : (box19941_30_gram450_run0.bind (run row19941Orientation.signs 12 0xb9749174a65365329781904121306320321074ba21b59174)) = box19941_30_gram450_run32 := by decide +kernel

private theorem box19941_30_gram450_run : box19941_30_gram448_right.bind (run row19941Orientation.signs 44 0xb9749174a65365329781904121306320321074ba21b59174b754b253a25397812130321074ba93b891a4b974a974b75487b3b74174ba75b4b7546052a34153415041403174ba43ba71baa9b4a5b475b4a1b470b4b75454b1) = box19941_30_gram450_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb9749174a65365329781904121306320321074ba21b59174b754b253a25397812130321074ba93b891a4b974a974b75487b3b74174ba75b4b7546052a34153415041403174ba43ba71baa9b4a5b475b4a1b470b4b75454b1 box19941_30_gram450_run0_eq (box19941_30_gram450_run32_eq)

private def box19941_30_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram450_run32 0 0 3 11 (-84937044264510) false).map Grid.toRows)
private def box19941_30_gram450_left : Option (Grid 12) := box19941_30_gram450_leftRows.map Grid.ofRows
private theorem box19941_30_gram450_left_eq : splitChild? row19941Orientation.signs box19941_30_gram450_run32 0 0 3 11 (-84937044264510) false = box19941_30_gram450_left := by decide +kernel

private def box19941_30_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram450_run32 0 0 3 11 (-84937044264510) true).map Grid.toRows)
private def box19941_30_gram450_right : Option (Grid 12) := box19941_30_gram450_rightRows.map Grid.ofRows
private theorem box19941_30_gram450_right_eq : splitChild? row19941Orientation.signs box19941_30_gram450_run32 0 0 3 11 (-84937044264510) true = box19941_30_gram450_right := by decide +kernel

private def box19941_30_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram450_left.bind (run row19941Orientation.signs 32 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094906264b1b671213061203210609492747253906264b142b1b671213061203210429621b56094907492b3b2539062603264b197819081b67193716120321093b8b6a721b5b974917492b361838073b2536052a6326032978153415041403121306320321074ba43ba93b8a29621b5b974a97487b392b381b3b073b2539371b731))).map Grid.toRows)
private def box19941_30_gram451_run0 : Option (Grid 12) := box19941_30_gram451_run0Rows.map Grid.ofRows
private theorem box19941_30_gram451_run0_eq : (box19941_30_gram450_left.bind (run row19941Orientation.signs 32 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094906264b1b671213061203210609492747253906264b142b1b671213061203210429621b56094907492b3b2539062603264b197819081b67193716120321093b8b6a721b5b974917492b361838073b2536052a6326032978153415041403121306320321074ba43ba93b8a29621b5b974a97487b392b381b3b073b2539371b731)) = box19941_30_gram451_run0 := by decide +kernel

private def box19941_30_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram451_run0.bind (run row19941Orientation.signs 32 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094906264b1b671213061203210609492747253906264b142b1b671213061203210429621b56094907492b3b2539062603264b197819081b67193716120321093b8))).map Grid.toRows)
private def box19941_30_gram451_run32 : Option (Grid 12) := box19941_30_gram451_run32Rows.map Grid.ofRows
private theorem box19941_30_gram451_run32_eq : (box19941_30_gram451_run0.bind (run row19941Orientation.signs 32 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094906264b1b671213061203210609492747253906264b142b1b671213061203210429621b56094907492b3b2539062603264b197819081b67193716120321093b8)) = box19941_30_gram451_run32 := by decide +kernel

private def box19941_30_gram451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram451_run32.bind (run row19941Orientation.signs 14 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094))).map Grid.toRows)
private def box19941_30_gram451_run64 : Option (Grid 12) := box19941_30_gram451_run64Rows.map Grid.ofRows
private theorem box19941_30_gram451_run64_eq : (box19941_30_gram451_run32.bind (run row19941Orientation.signs 14 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094)) = box19941_30_gram451_run64 := by decide +kernel

private theorem box19941_30_gram451_run : box19941_30_gram450_left.bind (run row19941Orientation.signs 78 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094906264b1b671213061203210609492747253906264b142b1b671213061203210429621b56094907492b3b2539062603264b197819081b67193716120321093b8b6a721b5b974917492b361838073b2536052a6326032978153415041403121306320321074ba43ba93b8a29621b5b974a97487b392b381b3b073b2539371b731) = box19941_30_gram451_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094906264b1b671213061203210609492747253906264b142b1b671213061203210429621b56094907492b3b2539062603264b197819081b67193716120321093b8b6a721b5b974917492b361838073b2536052a6326032978153415041403121306320321074ba43ba93b8a29621b5b974a97487b392b381b3b073b2539371b731 box19941_30_gram451_run0_eq (run_from_eq row19941Orientation.signs 32 14 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094906264b1b671213061203210609492747253906264b142b1b671213061203210429621b56094907492b3b2539062603264b197819081b67193716120321093b8 box19941_30_gram451_run32_eq (box19941_30_gram451_run64_eq))

def box19941_30_gram451 : Tree 12 := .close 78 0xb3a7a365a6b3b653653263b0b630b6326381b6716120321061b46094906264b1b671213061203210609492747253906264b142b1b671213061203210429621b56094907492b3b2539062603264b197819081b67193716120321093b8b6a721b5b974917492b361838073b2536052a6326032978153415041403121306320321074ba43ba93b8a29621b5b974a97487b392b381b3b073b2539371b731
private theorem box19941_30_gram451_checked : box19941_30_gram451.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram450_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram451_run (by decide +kernel)

private def box19941_30_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram450_right.bind (run row19941Orientation.signs 13 0x5362321065a721b575b4a5b3b2535362a6326320321021b5b253))).map Grid.toRows)
private def box19941_30_gram452_run0 : Option (Grid 12) := box19941_30_gram452_run0Rows.map Grid.ofRows
private theorem box19941_30_gram452_run0_eq : (box19941_30_gram450_right.bind (run row19941Orientation.signs 13 0x5362321065a721b575b4a5b3b2535362a6326320321021b5b253)) = box19941_30_gram452_run0 := by decide +kernel

private theorem box19941_30_gram452_run : box19941_30_gram450_right.bind (run row19941Orientation.signs 13 0x5362321065a721b575b4a5b3b2535362a6326320321021b5b253) = box19941_30_gram452_run0 :=
  box19941_30_gram452_run0_eq

def box19941_30_gram452 : Tree 12 := .close 13 0x5362321065a721b575b4a5b3b2535362a6326320321021b5b253
private theorem box19941_30_gram452_checked : box19941_30_gram452.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram450_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram452_run (by decide +kernel)

def box19941_30_gram450 : Tree 12 := .split 44 0xb9749174a65365329781904121306320321074ba21b59174b754b253a25397812130321074ba93b891a4b974a974b75487b3b74174ba75b4b7546052a34153415041403174ba43ba71baa9b4a5b475b4a1b470b4b75454b1 3 11 (-84937044264510) box19941_30_gram451 box19941_30_gram452
private theorem box19941_30_gram450_checked : box19941_30_gram450.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram448_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram450_run box19941_30_gram450_left_eq box19941_30_gram450_right_eq box19941_30_gram451_checked box19941_30_gram452_checked

def box19941_30_gram448 : Tree 12 := .split 20 0x6532632060526571612075b46153605265715041403174bab7544351754174ba81b354b1b051b731 4 11 (86013174373092) box19941_30_gram449 box19941_30_gram450
private theorem box19941_30_gram448_checked : box19941_30_gram448.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram446_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram448_run box19941_30_gram448_left_eq box19941_30_gram448_right_eq box19941_30_gram449_checked box19941_30_gram450_checked

def box19941_30_gram446 : Tree 12 := .split 3 0x43ba21b5b253 1 11 (108467895340888) box19941_30_gram447 box19941_30_gram448
private theorem box19941_30_gram446_checked : box19941_30_gram446.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram438_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram446_run box19941_30_gram446_left_eq box19941_30_gram446_right_eq box19941_30_gram447_checked box19941_30_gram448_checked

def box19941_30_gram438 : Tree 12 := .split 4 0x4351a2b5a5b454b1 3 11 (-95088274639824) box19941_30_gram439 box19941_30_gram446
theorem box19941_30_gram438_checked : box19941_30_gram438.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram437_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram438_run box19941_30_gram438_left_eq box19941_30_gram438_right_eq box19941_30_gram439_checked box19941_30_gram446_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
