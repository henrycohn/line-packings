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
private def box19941_26_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram335_right.bind (run row19941Orientation.signs 3 0xb251b051b731))).map Grid.toRows)
private def box19941_26_gram357_run0 : Option (Grid 12) := box19941_26_gram357_run0Rows.map Grid.ofRows
private theorem box19941_26_gram357_run0_eq : (box19941_26_gram335_right.bind (run row19941Orientation.signs 3 0xb251b051b731)) = box19941_26_gram357_run0 := by decide +kernel

private theorem box19941_26_gram357_run : box19941_26_gram335_right.bind (run row19941Orientation.signs 3 0xb251b051b731) = box19941_26_gram357_run0 :=
  box19941_26_gram357_run0_eq

private def box19941_26_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram357_run0 0 0 4 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram357_left : Option (Grid 12) := box19941_26_gram357_leftRows.map Grid.ofRows
private theorem box19941_26_gram357_left_eq : splitChild? row19941Orientation.signs box19941_26_gram357_run0 0 0 4 11 (95592158019744) false = box19941_26_gram357_left := by decide +kernel

private def box19941_26_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram357_run0 0 0 4 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram357_right : Option (Grid 12) := box19941_26_gram357_rightRows.map Grid.ofRows
private theorem box19941_26_gram357_right_eq : splitChild? row19941Orientation.signs box19941_26_gram357_run0 0 0 4 11 (95592158019744) true = box19941_26_gram357_right := by decide +kernel

private def box19941_26_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram357_left.bind (run row19941Orientation.signs 6 0x4351a2517541a5b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram358_run0 : Option (Grid 12) := box19941_26_gram358_run0Rows.map Grid.ofRows
private theorem box19941_26_gram358_run0_eq : (box19941_26_gram357_left.bind (run row19941Orientation.signs 6 0x4351a2517541a5b4a1b454b1)) = box19941_26_gram358_run0 := by decide +kernel

private theorem box19941_26_gram358_run : box19941_26_gram357_left.bind (run row19941Orientation.signs 6 0x4351a2517541a5b4a1b454b1) = box19941_26_gram358_run0 :=
  box19941_26_gram358_run0_eq

private def box19941_26_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram358_run0 0 0 3 11 (-95387588646065) false).map Grid.toRows)
private def box19941_26_gram358_left : Option (Grid 12) := box19941_26_gram358_leftRows.map Grid.ofRows
private theorem box19941_26_gram358_left_eq : splitChild? row19941Orientation.signs box19941_26_gram358_run0 0 0 3 11 (-95387588646065) false = box19941_26_gram358_left := by decide +kernel

private def box19941_26_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram358_run0 0 0 3 11 (-95387588646065) true).map Grid.toRows)
private def box19941_26_gram358_right : Option (Grid 12) := box19941_26_gram358_rightRows.map Grid.ofRows
private theorem box19941_26_gram358_right_eq : splitChild? row19941Orientation.signs box19941_26_gram358_run0 0 0 3 11 (-95387588646065) true = box19941_26_gram358_right := by decide +kernel

private def box19941_26_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram358_left.bind (run row19941Orientation.signs 10 0x957175b470b495a4a974b073708174ba81b3b731))).map Grid.toRows)
private def box19941_26_gram359_run0 : Option (Grid 12) := box19941_26_gram359_run0Rows.map Grid.ofRows
private theorem box19941_26_gram359_run0_eq : (box19941_26_gram358_left.bind (run row19941Orientation.signs 10 0x957175b470b495a4a974b073708174ba81b3b731)) = box19941_26_gram359_run0 := by decide +kernel

private theorem box19941_26_gram359_run : box19941_26_gram358_left.bind (run row19941Orientation.signs 10 0x957175b470b495a4a974b073708174ba81b3b731) = box19941_26_gram359_run0 :=
  box19941_26_gram359_run0_eq

private def box19941_26_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram359_run0 0 0 1 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram359_left : Option (Grid 12) := box19941_26_gram359_leftRows.map Grid.ofRows
private theorem box19941_26_gram359_left_eq : splitChild? row19941Orientation.signs box19941_26_gram359_run0 0 0 1 11 (106910469005980) false = box19941_26_gram359_left := by decide +kernel

private def box19941_26_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram359_run0 0 0 1 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram359_right : Option (Grid 12) := box19941_26_gram359_rightRows.map Grid.ofRows
private theorem box19941_26_gram359_right_eq : splitChild? row19941Orientation.signs box19941_26_gram359_run0 0 0 1 11 (106910469005980) true = box19941_26_gram359_right := by decide +kernel

private def box19941_26_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram359_left.bind (run row19941Orientation.signs 11 0x65326320605250b1b0736571435171baa1b454b1b051))).map Grid.toRows)
private def box19941_26_gram360_run0 : Option (Grid 12) := box19941_26_gram360_run0Rows.map Grid.ofRows
private theorem box19941_26_gram360_run0_eq : (box19941_26_gram359_left.bind (run row19941Orientation.signs 11 0x65326320605250b1b0736571435171baa1b454b1b051)) = box19941_26_gram360_run0 := by decide +kernel

private theorem box19941_26_gram360_run : box19941_26_gram359_left.bind (run row19941Orientation.signs 11 0x65326320605250b1b0736571435171baa1b454b1b051) = box19941_26_gram360_run0 :=
  box19941_26_gram360_run0_eq

private def box19941_26_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram360_run0 0 0 4 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram360_left : Option (Grid 12) := box19941_26_gram360_leftRows.map Grid.ofRows
private theorem box19941_26_gram360_left_eq : splitChild? row19941Orientation.signs box19941_26_gram360_run0 0 0 4 11 (84273847033508) false = box19941_26_gram360_left := by decide +kernel

private def box19941_26_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram360_run0 0 0 4 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram360_right : Option (Grid 12) := box19941_26_gram360_rightRows.map Grid.ofRows
private theorem box19941_26_gram360_right_eq : splitChild? row19941Orientation.signs box19941_26_gram360_run0 0 0 4 11 (84273847033508) true = box19941_26_gram360_right := by decide +kernel

private def box19941_26_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram360_left.bind (run row19941Orientation.signs 23 0xb754403174ba43bab6a7b754a653b341a341612074bab754605250b14351a05171baa5b475b4a1b4b07354b1b341))).map Grid.toRows)
private def box19941_26_gram361_run0 : Option (Grid 12) := box19941_26_gram361_run0Rows.map Grid.ofRows
private theorem box19941_26_gram361_run0_eq : (box19941_26_gram360_left.bind (run row19941Orientation.signs 23 0xb754403174ba43bab6a7b754a653b341a341612074bab754605250b14351a05171baa5b475b4a1b4b07354b1b341)) = box19941_26_gram361_run0 := by decide +kernel

private theorem box19941_26_gram361_run : box19941_26_gram360_left.bind (run row19941Orientation.signs 23 0xb754403174ba43bab6a7b754a653b341a341612074bab754605250b14351a05171baa5b475b4a1b4b07354b1b341) = box19941_26_gram361_run0 :=
  box19941_26_gram361_run0_eq

private def box19941_26_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram361_run0 0 0 3 11 (-103523979092148) false).map Grid.toRows)
private def box19941_26_gram361_left : Option (Grid 12) := box19941_26_gram361_leftRows.map Grid.ofRows
private theorem box19941_26_gram361_left_eq : splitChild? row19941Orientation.signs box19941_26_gram361_run0 0 0 3 11 (-103523979092148) false = box19941_26_gram361_left := by decide +kernel

private def box19941_26_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram361_run0 0 0 3 11 (-103523979092148) true).map Grid.toRows)
private def box19941_26_gram361_right : Option (Grid 12) := box19941_26_gram361_rightRows.map Grid.ofRows
private theorem box19941_26_gram361_right_eq : splitChild? row19941Orientation.signs box19941_26_gram361_run0 0 0 3 11 (-103523979092148) true = box19941_26_gram361_right := by decide +kernel

private def box19941_26_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram361_left.bind (run row19941Orientation.signs 32 0xa91091a6a09661a5a675a9b49174907490626152653263b092b0b690b980b9409740609490748073b2539062605292b150b19081976190314031612043bab6a79375b26561b460b4b974a974a6749574917487b3b0736052653264b150b197816381b671b3414031612074ba43ba61b460b4918487b381b370b3b07364b143b1b671b731b03184b0))).map Grid.toRows)
private def box19941_26_gram362_run0 : Option (Grid 12) := box19941_26_gram362_run0Rows.map Grid.ofRows
private theorem box19941_26_gram362_run0_eq : (box19941_26_gram361_left.bind (run row19941Orientation.signs 32 0xa91091a6a09661a5a675a9b49174907490626152653263b092b0b690b980b9409740609490748073b2539062605292b150b19081976190314031612043bab6a79375b26561b460b4b974a974a6749574917487b3b0736052653264b150b197816381b671b3414031612074ba43ba61b460b4918487b381b370b3b07364b143b1b671b731b03184b0)) = box19941_26_gram362_run0 := by decide +kernel

private def box19941_26_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram362_run0.bind (run row19941Orientation.signs 32 0xa91091a6a09661a5a675a9b49174907490626152653263b092b0b690b980b9409740609490748073b2539062605292b150b19081976190314031612043bab6a79375b26561b460b4))).map Grid.toRows)
private def box19941_26_gram362_run32 : Option (Grid 12) := box19941_26_gram362_run32Rows.map Grid.ofRows
private theorem box19941_26_gram362_run32_eq : (box19941_26_gram362_run0.bind (run row19941Orientation.signs 32 0xa91091a6a09661a5a675a9b49174907490626152653263b092b0b690b980b9409740609490748073b2539062605292b150b19081976190314031612043bab6a79375b26561b460b4)) = box19941_26_gram362_run32 := by decide +kernel

private def box19941_26_gram362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram362_run32.bind (run row19941Orientation.signs 4 0xa91091a6a09661a5))).map Grid.toRows)
private def box19941_26_gram362_run64 : Option (Grid 12) := box19941_26_gram362_run64Rows.map Grid.ofRows
private theorem box19941_26_gram362_run64_eq : (box19941_26_gram362_run32.bind (run row19941Orientation.signs 4 0xa91091a6a09661a5)) = box19941_26_gram362_run64 := by decide +kernel

private theorem box19941_26_gram362_run : box19941_26_gram361_left.bind (run row19941Orientation.signs 68 0xa91091a6a09661a5a675a9b49174907490626152653263b092b0b690b980b9409740609490748073b2539062605292b150b19081976190314031612043bab6a79375b26561b460b4b974a974a6749574917487b3b0736052653264b150b197816381b671b3414031612074ba43ba61b460b4918487b381b370b3b07364b143b1b671b731b03184b0) = box19941_26_gram362_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0xa91091a6a09661a5a675a9b49174907490626152653263b092b0b690b980b9409740609490748073b2539062605292b150b19081976190314031612043bab6a79375b26561b460b4b974a974a6749574917487b3b0736052653264b150b197816381b671b3414031612074ba43ba61b460b4918487b381b370b3b07364b143b1b671b731b03184b0 box19941_26_gram362_run0_eq (run_from_eq row19941Orientation.signs 32 4 0xa91091a6a09661a5a675a9b49174907490626152653263b092b0b690b980b9409740609490748073b2539062605292b150b19081976190314031612043bab6a79375b26561b460b4 box19941_26_gram362_run32_eq (box19941_26_gram362_run64_eq))

def box19941_26_gram362 : Tree 12 := .close 68 0xa91091a6a09661a5a675a9b49174907490626152653263b092b0b690b980b9409740609490748073b2539062605292b150b19081976190314031612043bab6a79375b26561b460b4b974a974a6749574917487b3b0736052653264b150b197816381b671b3414031612074ba43ba61b460b4918487b381b370b3b07364b143b1b671b731b03184b0
private theorem box19941_26_gram362_checked : box19941_26_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram361_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram362_run (by decide +kernel)

private def box19941_26_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram361_right.bind (run row19941Orientation.signs 32 0x63b5b6a5a6b3a5b365b3b6a3a563b653a65353626532a34163b0321063b8b6a721b5b2535362b632a6326032b6714351b251b051503121306320321021b5b253a25353626152653221306320321021b5b253605250b12130321021b5b073b253))).map Grid.toRows)
private def box19941_26_gram363_run0 : Option (Grid 12) := box19941_26_gram363_run0Rows.map Grid.ofRows
private theorem box19941_26_gram363_run0_eq : (box19941_26_gram361_right.bind (run row19941Orientation.signs 32 0x63b5b6a5a6b3a5b365b3b6a3a563b653a65353626532a34163b0321063b8b6a721b5b2535362b632a6326032b6714351b251b051503121306320321021b5b253a25353626152653221306320321021b5b253605250b12130321021b5b073b253)) = box19941_26_gram363_run0 := by decide +kernel

private def box19941_26_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram363_run0.bind (run row19941Orientation.signs 16 0x63b5b6a5a6b3a5b365b3b6a3a563b653a65353626532a34163b0321063b8b6a7))).map Grid.toRows)
private def box19941_26_gram363_run32 : Option (Grid 12) := box19941_26_gram363_run32Rows.map Grid.ofRows
private theorem box19941_26_gram363_run32_eq : (box19941_26_gram363_run0.bind (run row19941Orientation.signs 16 0x63b5b6a5a6b3a5b365b3b6a3a563b653a65353626532a34163b0321063b8b6a7)) = box19941_26_gram363_run32 := by decide +kernel

private theorem box19941_26_gram363_run : box19941_26_gram361_right.bind (run row19941Orientation.signs 48 0x63b5b6a5a6b3a5b365b3b6a3a563b653a65353626532a34163b0321063b8b6a721b5b2535362b632a6326032b6714351b251b051503121306320321021b5b253a25353626152653221306320321021b5b253605250b12130321021b5b073b253) = box19941_26_gram363_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x63b5b6a5a6b3a5b365b3b6a3a563b653a65353626532a34163b0321063b8b6a721b5b2535362b632a6326032b6714351b251b051503121306320321021b5b253a25353626152653221306320321021b5b253605250b12130321021b5b073b253 box19941_26_gram363_run0_eq (box19941_26_gram363_run32_eq)

def box19941_26_gram363 : Tree 12 := .close 48 0x63b5b6a5a6b3a5b365b3b6a3a563b653a65353626532a34163b0321063b8b6a721b5b2535362b632a6326032b6714351b251b051503121306320321021b5b253a25353626152653221306320321021b5b253605250b12130321021b5b073b253
private theorem box19941_26_gram363_checked : box19941_26_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram361_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram363_run (by decide +kernel)

def box19941_26_gram361 : Tree 12 := .split 23 0xb754403174ba43bab6a7b754a653b341a341612074bab754605250b14351a05171baa5b475b4a1b4b07354b1b341 3 11 (-103523979092148) box19941_26_gram362 box19941_26_gram363
private theorem box19941_26_gram361_checked : box19941_26_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram360_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram361_run box19941_26_gram361_left_eq box19941_26_gram361_right_eq box19941_26_gram362_checked box19941_26_gram363_checked

private def box19941_26_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram360_right.bind (run row19941Orientation.signs 32 0x40baa096a076a67575b46094a974a674907490626052653292b19081976175419031403164b06370612074ba65a775b461b460b4a6749174b6714371b741754164b0612074bab6a7937597b495a491a4b974a974a653605250b1b7a175a1b671a051b741a3417031403174ba43ba71baa9b4a5b4a1b4b07354b1b741b341))).map Grid.toRows)
private def box19941_26_gram364_run0 : Option (Grid 12) := box19941_26_gram364_run0Rows.map Grid.ofRows
private theorem box19941_26_gram364_run0_eq : (box19941_26_gram360_right.bind (run row19941Orientation.signs 32 0x40baa096a076a67575b46094a974a674907490626052653292b19081976175419031403164b06370612074ba65a775b461b460b4a6749174b6714371b741754164b0612074bab6a7937597b495a491a4b974a974a653605250b1b7a175a1b671a051b741a3417031403174ba43ba71baa9b4a5b4a1b4b07354b1b741b341)) = box19941_26_gram364_run0 := by decide +kernel

private def box19941_26_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram364_run0.bind (run row19941Orientation.signs 31 0x40baa096a076a67575b46094a974a674907490626052653292b19081976175419031403164b06370612074ba65a775b461b460b4a6749174b6714371b741))).map Grid.toRows)
private def box19941_26_gram364_run32 : Option (Grid 12) := box19941_26_gram364_run32Rows.map Grid.ofRows
private theorem box19941_26_gram364_run32_eq : (box19941_26_gram364_run0.bind (run row19941Orientation.signs 31 0x40baa096a076a67575b46094a974a674907490626052653292b19081976175419031403164b06370612074ba65a775b461b460b4a6749174b6714371b741)) = box19941_26_gram364_run32 := by decide +kernel

private theorem box19941_26_gram364_run : box19941_26_gram360_right.bind (run row19941Orientation.signs 63 0x40baa096a076a67575b46094a974a674907490626052653292b19081976175419031403164b06370612074ba65a775b461b460b4a6749174b6714371b741754164b0612074bab6a7937597b495a491a4b974a974a653605250b1b7a175a1b671a051b741a3417031403174ba43ba71baa9b4a5b4a1b4b07354b1b741b341) = box19941_26_gram364_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x40baa096a076a67575b46094a974a674907490626052653292b19081976175419031403164b06370612074ba65a775b461b460b4a6749174b6714371b741754164b0612074bab6a7937597b495a491a4b974a974a653605250b1b7a175a1b671a051b741a3417031403174ba43ba71baa9b4a5b4a1b4b07354b1b741b341 box19941_26_gram364_run0_eq (box19941_26_gram364_run32_eq)

def box19941_26_gram364 : Tree 12 := .close 63 0x40baa096a076a67575b46094a974a674907490626052653292b19081976175419031403164b06370612074ba65a775b461b460b4a6749174b6714371b741754164b0612074bab6a7937597b495a491a4b974a974a653605250b1b7a175a1b671a051b741a3417031403174ba43ba71baa9b4a5b4a1b4b07354b1b741b341
private theorem box19941_26_gram364_checked : box19941_26_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram360_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram364_run (by decide +kernel)

def box19941_26_gram360 : Tree 12 := .split 11 0x65326320605250b1b0736571435171baa1b454b1b051 4 11 (84273847033508) box19941_26_gram361 box19941_26_gram364
private theorem box19941_26_gram360_checked : box19941_26_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram359_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram360_run box19941_26_gram360_left_eq box19941_26_gram360_right_eq box19941_26_gram361_checked box19941_26_gram364_checked

private def box19941_26_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram359_right.bind (run row19941Orientation.signs 32 0x321032ba21baa276a67572949274a5b375b3a2b392b3a653b25372536532a5b153b1978193816381b3417531423121306120321074ba937575b49184b9749574a35497b387b384b381b371b3215354b193b153b143b1b341b731))).map Grid.toRows)
private def box19941_26_gram365_run0 : Option (Grid 12) := box19941_26_gram365_run0Rows.map Grid.ofRows
private theorem box19941_26_gram365_run0_eq : (box19941_26_gram359_right.bind (run row19941Orientation.signs 32 0x321032ba21baa276a67572949274a5b375b3a2b392b3a653b25372536532a5b153b1978193816381b3417531423121306120321074ba937575b49184b9749574a35497b387b384b381b371b3215354b193b153b143b1b341b731)) = box19941_26_gram365_run0 := by decide +kernel

private def box19941_26_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram365_run0.bind (run row19941Orientation.signs 13 0x321032ba21baa276a67572949274a5b375b3a2b392b3a653b253))).map Grid.toRows)
private def box19941_26_gram365_run32 : Option (Grid 12) := box19941_26_gram365_run32Rows.map Grid.ofRows
private theorem box19941_26_gram365_run32_eq : (box19941_26_gram365_run0.bind (run row19941Orientation.signs 13 0x321032ba21baa276a67572949274a5b375b3a2b392b3a653b253)) = box19941_26_gram365_run32 := by decide +kernel

private theorem box19941_26_gram365_run : box19941_26_gram359_right.bind (run row19941Orientation.signs 45 0x321032ba21baa276a67572949274a5b375b3a2b392b3a653b25372536532a5b153b1978193816381b3417531423121306120321074ba937575b49184b9749574a35497b387b384b381b371b3215354b193b153b143b1b341b731) = box19941_26_gram365_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x321032ba21baa276a67572949274a5b375b3a2b392b3a653b25372536532a5b153b1978193816381b3417531423121306120321074ba937575b49184b9749574a35497b387b384b381b371b3215354b193b153b143b1b341b731 box19941_26_gram365_run0_eq (box19941_26_gram365_run32_eq)

def box19941_26_gram365 : Tree 12 := .close 45 0x321032ba21baa276a67572949274a5b375b3a2b392b3a653b25372536532a5b153b1978193816381b3417531423121306120321074ba937575b49184b9749574a35497b387b384b381b371b3215354b193b153b143b1b341b731
private theorem box19941_26_gram365_checked : box19941_26_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram359_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram365_run (by decide +kernel)

def box19941_26_gram359 : Tree 12 := .split 10 0x957175b470b495a4a974b073708174ba81b3b731 1 11 (106910469005980) box19941_26_gram360 box19941_26_gram365
private theorem box19941_26_gram359_checked : box19941_26_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram358_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram359_run box19941_26_gram359_left_eq box19941_26_gram359_right_eq box19941_26_gram360_checked box19941_26_gram365_checked

private def box19941_26_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram358_right.bind (run row19941Orientation.signs 14 0x32102130321021b5b25350212130321021b5b2532130321021b5b253))).map Grid.toRows)
private def box19941_26_gram366_run0 : Option (Grid 12) := box19941_26_gram366_run0Rows.map Grid.ofRows
private theorem box19941_26_gram366_run0_eq : (box19941_26_gram358_right.bind (run row19941Orientation.signs 14 0x32102130321021b5b25350212130321021b5b2532130321021b5b253)) = box19941_26_gram366_run0 := by decide +kernel

private theorem box19941_26_gram366_run : box19941_26_gram358_right.bind (run row19941Orientation.signs 14 0x32102130321021b5b25350212130321021b5b2532130321021b5b253) = box19941_26_gram366_run0 :=
  box19941_26_gram366_run0_eq

private def box19941_26_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram366_run0 0 0 1 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram366_left : Option (Grid 12) := box19941_26_gram366_leftRows.map Grid.ofRows
private theorem box19941_26_gram366_left_eq : splitChild? row19941Orientation.signs box19941_26_gram366_run0 0 0 1 11 (106910469005980) false = box19941_26_gram366_left := by decide +kernel

private def box19941_26_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram366_run0 0 0 1 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram366_right : Option (Grid 12) := box19941_26_gram366_rightRows.map Grid.ofRows
private theorem box19941_26_gram366_right_eq : splitChild? row19941Orientation.signs box19941_26_gram366_run0 0 0 1 11 (106910469005980) true = box19941_26_gram366_right := by decide +kernel

private def box19941_26_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram366_left.bind (run row19941Orientation.signs 23 0x63a5a365a354a5b3a6535362653243516320321021b5a354b253536260526532502121306320321021b5a5b454b1))).map Grid.toRows)
private def box19941_26_gram367_run0 : Option (Grid 12) := box19941_26_gram367_run0Rows.map Grid.ofRows
private theorem box19941_26_gram367_run0_eq : (box19941_26_gram366_left.bind (run row19941Orientation.signs 23 0x63a5a365a354a5b3a6535362653243516320321021b5a354b253536260526532502121306320321021b5a5b454b1)) = box19941_26_gram367_run0 := by decide +kernel

private theorem box19941_26_gram367_run : box19941_26_gram366_left.bind (run row19941Orientation.signs 23 0x63a5a365a354a5b3a6535362653243516320321021b5a354b253536260526532502121306320321021b5a5b454b1) = box19941_26_gram367_run0 :=
  box19941_26_gram367_run0_eq

def box19941_26_gram367 : Tree 12 := .close 23 0x63a5a365a354a5b3a6535362653243516320321021b5a354b253536260526532502121306320321021b5a5b454b1
private theorem box19941_26_gram367_checked : box19941_26_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram366_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram367_run (by decide +kernel)

private def box19941_26_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram366_right.bind (run row19941Orientation.signs 32 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b73074ba70b4b0736532b730632070b4b754b0736052403174ba75b470b4b7544351754174ba54b1b051b731))).map Grid.toRows)
private def box19941_26_gram368_run0 : Option (Grid 12) := box19941_26_gram368_run0Rows.map Grid.ofRows
private theorem box19941_26_gram368_run0_eq : (box19941_26_gram366_right.bind (run row19941Orientation.signs 32 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b73074ba70b4b0736532b730632070b4b754b0736052403174ba75b470b4b7544351754174ba54b1b051b731)) = box19941_26_gram368_run0 := by decide +kernel

private def box19941_26_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram368_run0.bind (run row19941Orientation.signs 7 0x74ba75b4b75474ba75b4b75474ba))).map Grid.toRows)
private def box19941_26_gram368_run32 : Option (Grid 12) := box19941_26_gram368_run32Rows.map Grid.ofRows
private theorem box19941_26_gram368_run32_eq : (box19941_26_gram368_run0.bind (run row19941Orientation.signs 7 0x74ba75b4b75474ba75b4b75474ba)) = box19941_26_gram368_run32 := by decide +kernel

private theorem box19941_26_gram368_run : box19941_26_gram366_right.bind (run row19941Orientation.signs 39 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b73074ba70b4b0736532b730632070b4b754b0736052403174ba75b470b4b7544351754174ba54b1b051b731) = box19941_26_gram368_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b73074ba70b4b0736532b730632070b4b754b0736052403174ba75b470b4b7544351754174ba54b1b051b731 box19941_26_gram368_run0_eq (box19941_26_gram368_run32_eq)

private def box19941_26_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram368_run32 0 0 4 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram368_left : Option (Grid 12) := box19941_26_gram368_leftRows.map Grid.ofRows
private theorem box19941_26_gram368_left_eq : splitChild? row19941Orientation.signs box19941_26_gram368_run32 0 0 4 11 (84273847033508) false = box19941_26_gram368_left := by decide +kernel

private def box19941_26_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram368_run32 0 0 4 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram368_right : Option (Grid 12) := box19941_26_gram368_rightRows.map Grid.ofRows
private theorem box19941_26_gram368_right_eq : splitChild? row19941Orientation.signs box19941_26_gram368_run32 0 0 4 11 (84273847033508) true = box19941_26_gram368_right := by decide +kernel

private def box19941_26_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram368_left.bind (run row19941Orientation.signs 32 0xb0a3a073a043a36263b063b8b6326320b6a7b7546052a632a341504140316320a2b3a653b253a25360524351a34153415041403174ba43baa5b475b4a1b4b75454b1))).map Grid.toRows)
private def box19941_26_gram369_run0 : Option (Grid 12) := box19941_26_gram369_run0Rows.map Grid.ofRows
private theorem box19941_26_gram369_run0_eq : (box19941_26_gram368_left.bind (run row19941Orientation.signs 32 0xb0a3a073a043a36263b063b8b6326320b6a7b7546052a632a341504140316320a2b3a653b253a25360524351a34153415041403174ba43baa5b475b4a1b4b75454b1)) = box19941_26_gram369_run0 := by decide +kernel

private def box19941_26_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram369_run0.bind (run row19941Orientation.signs 1 0xb0a3))).map Grid.toRows)
private def box19941_26_gram369_run32 : Option (Grid 12) := box19941_26_gram369_run32Rows.map Grid.ofRows
private theorem box19941_26_gram369_run32_eq : (box19941_26_gram369_run0.bind (run row19941Orientation.signs 1 0xb0a3)) = box19941_26_gram369_run32 := by decide +kernel

private theorem box19941_26_gram369_run : box19941_26_gram368_left.bind (run row19941Orientation.signs 33 0xb0a3a073a043a36263b063b8b6326320b6a7b7546052a632a341504140316320a2b3a653b253a25360524351a34153415041403174ba43baa5b475b4a1b4b75454b1) = box19941_26_gram369_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb0a3a073a043a36263b063b8b6326320b6a7b7546052a632a341504140316320a2b3a653b253a25360524351a34153415041403174ba43baa5b475b4a1b4b75454b1 box19941_26_gram369_run0_eq (box19941_26_gram369_run32_eq)

def box19941_26_gram369 : Tree 12 := .close 33 0xb0a3a073a043a36263b063b8b6326320b6a7b7546052a632a341504140316320a2b3a653b253a25360524351a34153415041403174ba43baa5b475b4a1b4b75454b1
private theorem box19941_26_gram369_checked : box19941_26_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram368_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram369_run (by decide +kernel)

private def box19941_26_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram368_right.bind (run row19941Orientation.signs 32 0xb2a5b265a5b3a2b365a3b2a3a563a263b653a653b253a2535362653263b063b8b6a765a775b460b4b632a632b671b74174bab6a7637575b4a65361526532b741632074baa2536052b741a3415041403174ba43ba71baa5b4a1b4b75454b1))).map Grid.toRows)
private def box19941_26_gram370_run0 : Option (Grid 12) := box19941_26_gram370_run0Rows.map Grid.ofRows
private theorem box19941_26_gram370_run0_eq : (box19941_26_gram368_right.bind (run row19941Orientation.signs 32 0xb2a5b265a5b3a2b365a3b2a3a563a263b653a653b253a2535362653263b063b8b6a765a775b460b4b632a632b671b74174bab6a7637575b4a65361526532b741632074baa2536052b741a3415041403174ba43ba71baa5b4a1b4b75454b1)) = box19941_26_gram370_run0 := by decide +kernel

private def box19941_26_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram370_run0.bind (run row19941Orientation.signs 15 0xb2a5b265a5b3a2b365a3b2a3a563a263b653a653b253a2535362653263b0))).map Grid.toRows)
private def box19941_26_gram370_run32 : Option (Grid 12) := box19941_26_gram370_run32Rows.map Grid.ofRows
private theorem box19941_26_gram370_run32_eq : (box19941_26_gram370_run0.bind (run row19941Orientation.signs 15 0xb2a5b265a5b3a2b365a3b2a3a563a263b653a653b253a2535362653263b0)) = box19941_26_gram370_run32 := by decide +kernel

private theorem box19941_26_gram370_run : box19941_26_gram368_right.bind (run row19941Orientation.signs 47 0xb2a5b265a5b3a2b365a3b2a3a563a263b653a653b253a2535362653263b063b8b6a765a775b460b4b632a632b671b74174bab6a7637575b4a65361526532b741632074baa2536052b741a3415041403174ba43ba71baa5b4a1b4b75454b1) = box19941_26_gram370_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xb2a5b265a5b3a2b365a3b2a3a563a263b653a653b253a2535362653263b063b8b6a765a775b460b4b632a632b671b74174bab6a7637575b4a65361526532b741632074baa2536052b741a3415041403174ba43ba71baa5b4a1b4b75454b1 box19941_26_gram370_run0_eq (box19941_26_gram370_run32_eq)

def box19941_26_gram370 : Tree 12 := .close 47 0xb2a5b265a5b3a2b365a3b2a3a563a263b653a653b253a2535362653263b063b8b6a765a775b460b4b632a632b671b74174bab6a7637575b4a65361526532b741632074baa2536052b741a3415041403174ba43ba71baa5b4a1b4b75454b1
private theorem box19941_26_gram370_checked : box19941_26_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram368_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram370_run (by decide +kernel)

def box19941_26_gram368 : Tree 12 := .split 39 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b73074ba70b4b0736532b730632070b4b754b0736052403174ba75b470b4b7544351754174ba54b1b051b731 4 11 (84273847033508) box19941_26_gram369 box19941_26_gram370
private theorem box19941_26_gram368_checked : box19941_26_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram366_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram368_run box19941_26_gram368_left_eq box19941_26_gram368_right_eq box19941_26_gram369_checked box19941_26_gram370_checked

def box19941_26_gram366 : Tree 12 := .split 14 0x32102130321021b5b25350212130321021b5b2532130321021b5b253 1 11 (106910469005980) box19941_26_gram367 box19941_26_gram368
private theorem box19941_26_gram366_checked : box19941_26_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram358_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram366_run box19941_26_gram366_left_eq box19941_26_gram366_right_eq box19941_26_gram367_checked box19941_26_gram368_checked

def box19941_26_gram358 : Tree 12 := .split 6 0x4351a2517541a5b4a1b454b1 3 11 (-95387588646065) box19941_26_gram359 box19941_26_gram366
private theorem box19941_26_gram358_checked : box19941_26_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram357_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram358_run box19941_26_gram358_left_eq box19941_26_gram358_right_eq box19941_26_gram359_checked box19941_26_gram366_checked

private def box19941_26_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram357_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram371_run0 : Option (Grid 12) := box19941_26_gram371_run0Rows.map Grid.ofRows
private theorem box19941_26_gram371_run0_eq : (box19941_26_gram357_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram371_run0 := by decide +kernel

private theorem box19941_26_gram371_run : box19941_26_gram357_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram371_run0 :=
  box19941_26_gram371_run0_eq

private def box19941_26_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram371_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram371_left : Option (Grid 12) := box19941_26_gram371_leftRows.map Grid.ofRows
private theorem box19941_26_gram371_left_eq : splitChild? row19941Orientation.signs box19941_26_gram371_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram371_left := by decide +kernel

private def box19941_26_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram371_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram371_right : Option (Grid 12) := box19941_26_gram371_rightRows.map Grid.ofRows
private theorem box19941_26_gram371_right_eq : splitChild? row19941Orientation.signs box19941_26_gram371_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram371_right := by decide +kernel

private def box19941_26_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram371_left.bind (run row19941Orientation.signs 32 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a761b4b974917487b36152653264b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461536152653264b1b671b74174ba63b8b6a797b4a674b073615365b2b671b741703174ba86b963b870b491a4b974a974b0737081b671b74174ba71ba87b381b3b731))).map Grid.toRows)
private def box19941_26_gram372_run0 : Option (Grid 12) := box19941_26_gram372_run0Rows.map Grid.ofRows
private theorem box19941_26_gram372_run0_eq : (box19941_26_gram371_left.bind (run row19941Orientation.signs 32 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a761b4b974917487b36152653264b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461536152653264b1b671b74174ba63b8b6a797b4a674b073615365b2b671b741703174ba86b963b870b491a4b974a974b0737081b671b74174ba71ba87b381b3b731)) = box19941_26_gram372_run0 := by decide +kernel

private def box19941_26_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram372_run0.bind (run row19941Orientation.signs 32 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a761b4b974917487b36152653264b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a67491746153))).map Grid.toRows)
private def box19941_26_gram372_run32 : Option (Grid 12) := box19941_26_gram372_run32Rows.map Grid.ofRows
private theorem box19941_26_gram372_run32_eq : (box19941_26_gram372_run0.bind (run row19941Orientation.signs 32 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a761b4b974917487b36152653264b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a67491746153)) = box19941_26_gram372_run32 := by decide +kernel

private def box19941_26_gram372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram372_run32.bind (run row19941Orientation.signs 32 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a7))).map Grid.toRows)
private def box19941_26_gram372_run64 : Option (Grid 12) := box19941_26_gram372_run64Rows.map Grid.ofRows
private theorem box19941_26_gram372_run64_eq : (box19941_26_gram372_run32.bind (run row19941Orientation.signs 32 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a7)) = box19941_26_gram372_run64 := by decide +kernel

private def box19941_26_gram372_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram372_run64.bind (run row19941Orientation.signs 20 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b691))).map Grid.toRows)
private def box19941_26_gram372_run96 : Option (Grid 12) := box19941_26_gram372_run96Rows.map Grid.ofRows
private theorem box19941_26_gram372_run96_eq : (box19941_26_gram372_run64.bind (run row19941Orientation.signs 20 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b691)) = box19941_26_gram372_run96 := by decide +kernel

private theorem box19941_26_gram372_run : box19941_26_gram371_left.bind (run row19941Orientation.signs 116 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a761b4b974917487b36152653264b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461536152653264b1b671b74174ba63b8b6a797b4a674b073615365b2b671b741703174ba86b963b870b491a4b974a974b0737081b671b74174ba71ba87b381b3b731) = box19941_26_gram372_run96 :=
  run_from_eq row19941Orientation.signs 32 84 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a761b4b974917487b36152653264b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461536152653264b1b671b74174ba63b8b6a797b4a674b073615365b2b671b741703174ba86b963b870b491a4b974a974b0737081b671b74174ba71ba87b381b3b731 box19941_26_gram372_run0_eq (run_from_eq row19941Orientation.signs 32 52 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a761b4b974917487b36152653264b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a67491746153 box19941_26_gram372_run32_eq (run_from_eq row19941Orientation.signs 32 20 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a7 box19941_26_gram372_run64_eq (box19941_26_gram372_run96_eq)))

def box19941_26_gram372 : Tree 12 := .close 116 0x91626152653263912130612093103210219661b46094917490745362906261526052653264b1b69163916081976192619231502121306120321074ba93b8b6a764a7219661b460b4b974917480736152653264b192b1b691869193719761b74174ba63b8b6a764a761b4b974917487b36152653264b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461536152653264b1b671b74174ba63b8b6a797b4a674b073615365b2b671b741703174ba86b963b870b491a4b974a974b0737081b671b74174ba71ba87b381b3b731
private theorem box19941_26_gram372_checked : box19941_26_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram371_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram372_run (by decide +kernel)

private def box19941_26_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram371_right.bind (run row19941Orientation.signs 23 0x6052753265326032502121306320321074ba21b5b253605250212130321021b5b253657121306120321021b5b253))).map Grid.toRows)
private def box19941_26_gram373_run0 : Option (Grid 12) := box19941_26_gram373_run0Rows.map Grid.ofRows
private theorem box19941_26_gram373_run0_eq : (box19941_26_gram371_right.bind (run row19941Orientation.signs 23 0x6052753265326032502121306320321074ba21b5b253605250212130321021b5b253657121306120321021b5b253)) = box19941_26_gram373_run0 := by decide +kernel

private theorem box19941_26_gram373_run : box19941_26_gram371_right.bind (run row19941Orientation.signs 23 0x6052753265326032502121306320321074ba21b5b253605250212130321021b5b253657121306120321021b5b253) = box19941_26_gram373_run0 :=
  box19941_26_gram373_run0_eq

private def box19941_26_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram373_run0 0 0 1 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram373_left : Option (Grid 12) := box19941_26_gram373_leftRows.map Grid.ofRows
private theorem box19941_26_gram373_left_eq : splitChild? row19941Orientation.signs box19941_26_gram373_run0 0 0 1 11 (106910469005980) false = box19941_26_gram373_left := by decide +kernel

private def box19941_26_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram373_run0 0 0 1 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram373_right : Option (Grid 12) := box19941_26_gram373_rightRows.map Grid.ofRows
private theorem box19941_26_gram373_right_eq : splitChild? row19941Orientation.signs box19941_26_gram373_run0 0 0 1 11 (106910469005980) true = box19941_26_gram373_right := by decide +kernel

private def box19941_26_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram373_left.bind (run row19941Orientation.signs 29 0x63a5a675a375a36575b4a5b3a6535362653275316320321074ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1))).map Grid.toRows)
private def box19941_26_gram374_run0 : Option (Grid 12) := box19941_26_gram374_run0Rows.map Grid.ofRows
private theorem box19941_26_gram374_run0_eq : (box19941_26_gram373_left.bind (run row19941Orientation.signs 29 0x63a5a675a375a36575b4a5b3a6535362653275316320321074ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1)) = box19941_26_gram374_run0 := by decide +kernel

private theorem box19941_26_gram374_run : box19941_26_gram373_left.bind (run row19941Orientation.signs 29 0x63a5a675a375a36575b4a5b3a6535362653275316320321074ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1) = box19941_26_gram374_run0 :=
  box19941_26_gram374_run0_eq

def box19941_26_gram374 : Tree 12 := .close 29 0x63a5a675a375a36575b4a5b3a6535362653275316320321074ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1
private theorem box19941_26_gram374_checked : box19941_26_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram373_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram374_run (by decide +kernel)

private def box19941_26_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram373_right.bind (run row19941Orientation.signs 32 0xa1b5a16561b4a563b653a65353626152653264b163b0321063b8a3b7b6a764a7219661b491749783a6536152b632653264b192b1b74174ba93b863b8b6a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a7617591a4b974a97487b3b073a653b671b741703174ba71ba75b470b4a3544351b74174baa1b4a5b154b1b051b7316120))).map Grid.toRows)
private def box19941_26_gram375_run0 : Option (Grid 12) := box19941_26_gram375_run0Rows.map Grid.ofRows
private theorem box19941_26_gram375_run0_eq : (box19941_26_gram373_right.bind (run row19941Orientation.signs 32 0xa1b5a16561b4a563b653a65353626152653264b163b0321063b8a3b7b6a764a7219661b491749783a6536152b632653264b192b1b74174ba93b863b8b6a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a7617591a4b974a97487b3b073a653b671b741703174ba71ba75b470b4a3544351b74174baa1b4a5b154b1b051b7316120)) = box19941_26_gram375_run0 := by decide +kernel

private def box19941_26_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram375_run0.bind (run row19941Orientation.signs 32 0xa1b5a16561b4a563b653a65353626152653264b163b0321063b8a3b7b6a764a7219661b491749783a6536152b632653264b192b1b74174ba93b863b8b6a761b4b974a674917487b397836152b632))).map Grid.toRows)
private def box19941_26_gram375_run32 : Option (Grid 12) := box19941_26_gram375_run32Rows.map Grid.ofRows
private theorem box19941_26_gram375_run32_eq : (box19941_26_gram375_run0.bind (run row19941Orientation.signs 32 0xa1b5a16561b4a563b653a65353626152653264b163b0321063b8a3b7b6a764a7219661b491749783a6536152b632653264b192b1b74174ba93b863b8b6a761b4b974a674917487b397836152b632)) = box19941_26_gram375_run32 := by decide +kernel

private def box19941_26_gram375_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram375_run32.bind (run row19941Orientation.signs 7 0xa1b5a16561b4a563b653a6535362))).map Grid.toRows)
private def box19941_26_gram375_run64 : Option (Grid 12) := box19941_26_gram375_run64Rows.map Grid.ofRows
private theorem box19941_26_gram375_run64_eq : (box19941_26_gram375_run32.bind (run row19941Orientation.signs 7 0xa1b5a16561b4a563b653a6535362)) = box19941_26_gram375_run64 := by decide +kernel

private theorem box19941_26_gram375_run : box19941_26_gram373_right.bind (run row19941Orientation.signs 71 0xa1b5a16561b4a563b653a65353626152653264b163b0321063b8a3b7b6a764a7219661b491749783a6536152b632653264b192b1b74174ba93b863b8b6a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a7617591a4b974a97487b3b073a653b671b741703174ba71ba75b470b4a3544351b74174baa1b4a5b154b1b051b7316120) = box19941_26_gram375_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0xa1b5a16561b4a563b653a65353626152653264b163b0321063b8a3b7b6a764a7219661b491749783a6536152b632653264b192b1b74174ba93b863b8b6a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a7617591a4b974a97487b3b073a653b671b741703174ba71ba75b470b4a3544351b74174baa1b4a5b154b1b051b7316120 box19941_26_gram375_run0_eq (run_from_eq row19941Orientation.signs 32 7 0xa1b5a16561b4a563b653a65353626152653264b163b0321063b8a3b7b6a764a7219661b491749783a6536152b632653264b192b1b74174ba93b863b8b6a761b4b974a674917487b397836152b632 box19941_26_gram375_run32_eq (box19941_26_gram375_run64_eq))

def box19941_26_gram375 : Tree 12 := .close 71 0xa1b5a16561b4a563b653a65353626152653264b163b0321063b8a3b7b6a764a7219661b491749783a6536152b632653264b192b1b74174ba93b863b8b6a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a7617591a4b974a97487b3b073a653b671b741703174ba71ba75b470b4a3544351b74174baa1b4a5b154b1b051b7316120
private theorem box19941_26_gram375_checked : box19941_26_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram373_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram375_run (by decide +kernel)

def box19941_26_gram373 : Tree 12 := .split 23 0x6052753265326032502121306320321074ba21b5b253605250212130321021b5b253657121306120321021b5b253 1 11 (106910469005980) box19941_26_gram374 box19941_26_gram375
private theorem box19941_26_gram373_checked : box19941_26_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram371_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram373_run box19941_26_gram373_left_eq box19941_26_gram373_right_eq box19941_26_gram374_checked box19941_26_gram375_checked

def box19941_26_gram371 : Tree 12 := .split 1 0xa1b4 3 11 (-95592158019745) box19941_26_gram372 box19941_26_gram373
private theorem box19941_26_gram371_checked : box19941_26_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram357_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram371_run box19941_26_gram371_left_eq box19941_26_gram371_right_eq box19941_26_gram372_checked box19941_26_gram373_checked

def box19941_26_gram357 : Tree 12 := .split 3 0xb251b051b731 4 11 (95592158019744) box19941_26_gram358 box19941_26_gram371
theorem box19941_26_gram357_checked : box19941_26_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram335_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram357_run box19941_26_gram357_left_eq box19941_26_gram357_right_eq box19941_26_gram358_checked box19941_26_gram371_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
