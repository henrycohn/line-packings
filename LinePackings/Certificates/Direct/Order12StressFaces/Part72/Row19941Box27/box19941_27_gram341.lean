module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram321_right.bind (run row19941Orientation.signs 3 0xb251b051b731))).map Grid.toRows)
private def box19941_27_gram341_run0 : Option (Grid 12) := box19941_27_gram341_run0Rows.map Grid.ofRows
private theorem box19941_27_gram341_run0_eq : (box19941_27_gram321_right.bind (run row19941Orientation.signs 3 0xb251b051b731)) = box19941_27_gram341_run0 := by decide +kernel

private theorem box19941_27_gram341_run : box19941_27_gram321_right.bind (run row19941Orientation.signs 3 0xb251b051b731) = box19941_27_gram341_run0 :=
  box19941_27_gram341_run0_eq

private def box19941_27_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram341_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram341_left : Option (Grid 12) := box19941_27_gram341_leftRows.map Grid.ofRows
private theorem box19941_27_gram341_left_eq : splitChild? row19941Orientation.signs box19941_27_gram341_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram341_left := by decide +kernel

private def box19941_27_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram341_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram341_right : Option (Grid 12) := box19941_27_gram341_rightRows.map Grid.ofRows
private theorem box19941_27_gram341_right_eq : splitChild? row19941Orientation.signs box19941_27_gram341_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram341_right := by decide +kernel

private def box19941_27_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram341_left.bind (run row19941Orientation.signs 3 0x74ba81b3b731))).map Grid.toRows)
private def box19941_27_gram342_run0 : Option (Grid 12) := box19941_27_gram342_run0Rows.map Grid.ofRows
private theorem box19941_27_gram342_run0_eq : (box19941_27_gram341_left.bind (run row19941Orientation.signs 3 0x74ba81b3b731)) = box19941_27_gram342_run0 := by decide +kernel

private theorem box19941_27_gram342_run : box19941_27_gram341_left.bind (run row19941Orientation.signs 3 0x74ba81b3b731) = box19941_27_gram342_run0 :=
  box19941_27_gram342_run0_eq

private def box19941_27_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram342_run0 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram342_left : Option (Grid 12) := box19941_27_gram342_leftRows.map Grid.ofRows
private theorem box19941_27_gram342_left_eq : splitChild? row19941Orientation.signs box19941_27_gram342_run0 0 0 4 11 (96003797649717) false = box19941_27_gram342_left := by decide +kernel

private def box19941_27_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram342_run0 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram342_right : Option (Grid 12) := box19941_27_gram342_rightRows.map Grid.ofRows
private theorem box19941_27_gram342_right_eq : splitChild? row19941Orientation.signs box19941_27_gram342_run0 0 0 4 11 (96003797649717) true = box19941_27_gram342_right := by decide +kernel

private def box19941_27_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram342_left.bind (run row19941Orientation.signs 3 0x70b4b07370b4))).map Grid.toRows)
private def box19941_27_gram343_run0 : Option (Grid 12) := box19941_27_gram343_run0Rows.map Grid.ofRows
private theorem box19941_27_gram343_run0_eq : (box19941_27_gram342_left.bind (run row19941Orientation.signs 3 0x70b4b07370b4)) = box19941_27_gram343_run0 := by decide +kernel

private theorem box19941_27_gram343_run : box19941_27_gram342_left.bind (run row19941Orientation.signs 3 0x70b4b07370b4) = box19941_27_gram343_run0 :=
  box19941_27_gram343_run0_eq

private def box19941_27_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram343_run0 0 0 1 11 (107299416468302) false).map Grid.toRows)
private def box19941_27_gram343_left : Option (Grid 12) := box19941_27_gram343_leftRows.map Grid.ofRows
private theorem box19941_27_gram343_left_eq : splitChild? row19941Orientation.signs box19941_27_gram343_run0 0 0 1 11 (107299416468302) false = box19941_27_gram343_left := by decide +kernel

private def box19941_27_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram343_run0 0 0 1 11 (107299416468302) true).map Grid.toRows)
private def box19941_27_gram343_right : Option (Grid 12) := box19941_27_gram343_rightRows.map Grid.ofRows
private theorem box19941_27_gram343_right_eq : splitChild? row19941Orientation.signs box19941_27_gram343_run0 0 0 1 11 (107299416468302) true = box19941_27_gram343_right := by decide +kernel

private def box19941_27_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram343_left.bind (run row19941Orientation.signs 11 0x65326320605250b1b073657143516120605254b150b1))).map Grid.toRows)
private def box19941_27_gram344_run0 : Option (Grid 12) := box19941_27_gram344_run0Rows.map Grid.ofRows
private theorem box19941_27_gram344_run0_eq : (box19941_27_gram343_left.bind (run row19941Orientation.signs 11 0x65326320605250b1b073657143516120605254b150b1)) = box19941_27_gram344_run0 := by decide +kernel

private theorem box19941_27_gram344_run : box19941_27_gram343_left.bind (run row19941Orientation.signs 11 0x65326320605250b1b073657143516120605254b150b1) = box19941_27_gram344_run0 :=
  box19941_27_gram344_run0_eq

private def box19941_27_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram344_run0 0 0 4 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram344_left : Option (Grid 12) := box19941_27_gram344_leftRows.map Grid.ofRows
private theorem box19941_27_gram344_left_eq : splitChild? row19941Orientation.signs box19941_27_gram344_run0 0 0 4 11 (84708178831131) false = box19941_27_gram344_left := by decide +kernel

private def box19941_27_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram344_run0 0 0 4 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram344_right : Option (Grid 12) := box19941_27_gram344_rightRows.map Grid.ofRows
private theorem box19941_27_gram344_right_eq : splitChild? row19941Orientation.signs box19941_27_gram344_run0 0 0 4 11 (84708178831131) true = box19941_27_gram344_right := by decide +kernel

private def box19941_27_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram344_left.bind (run row19941Orientation.signs 17 0xb6a7a653b341a341403163206120605250b1435143ba71baa5b4a1b4b07354b1b341))).map Grid.toRows)
private def box19941_27_gram345_run0 : Option (Grid 12) := box19941_27_gram345_run0Rows.map Grid.ofRows
private theorem box19941_27_gram345_run0_eq : (box19941_27_gram344_left.bind (run row19941Orientation.signs 17 0xb6a7a653b341a341403163206120605250b1435143ba71baa5b4a1b4b07354b1b341)) = box19941_27_gram345_run0 := by decide +kernel

private theorem box19941_27_gram345_run : box19941_27_gram344_left.bind (run row19941Orientation.signs 17 0xb6a7a653b341a341403163206120605250b1435143ba71baa5b4a1b4b07354b1b341) = box19941_27_gram345_run0 :=
  box19941_27_gram345_run0_eq

private def box19941_27_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram345_run0 0 0 3 11 (-103522860042960) false).map Grid.toRows)
private def box19941_27_gram345_left : Option (Grid 12) := box19941_27_gram345_leftRows.map Grid.ofRows
private theorem box19941_27_gram345_left_eq : splitChild? row19941Orientation.signs box19941_27_gram345_run0 0 0 3 11 (-103522860042960) false = box19941_27_gram345_left := by decide +kernel

private def box19941_27_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram345_run0 0 0 3 11 (-103522860042960) true).map Grid.toRows)
private def box19941_27_gram345_right : Option (Grid 12) := box19941_27_gram345_rightRows.map Grid.ofRows
private theorem box19941_27_gram345_right_eq : splitChild? row19941Orientation.signs box19941_27_gram345_run0 0 0 3 11 (-103522860042960) true = box19941_27_gram345_right := by decide +kernel

private def box19941_27_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram345_left.bind (run row19941Orientation.signs 32 0xb3a7a365a5636532a6b163b0b630b6a7637575b461b460b4a674b0736052653264b150b16381b671b34140316120321074bab6a761b460b481b3b0732153605264b153b143b150b1b671b731b031))).map Grid.toRows)
private def box19941_27_gram346_run0 : Option (Grid 12) := box19941_27_gram346_run0Rows.map Grid.ofRows
private theorem box19941_27_gram346_run0_eq : (box19941_27_gram345_left.bind (run row19941Orientation.signs 32 0xb3a7a365a5636532a6b163b0b630b6a7637575b461b460b4a674b0736052653264b150b16381b671b34140316120321074bab6a761b460b481b3b0732153605264b153b143b150b1b671b731b031)) = box19941_27_gram346_run0 := by decide +kernel

private def box19941_27_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram346_run0.bind (run row19941Orientation.signs 7 0xb3a7a365a5636532a6b163b0b630))).map Grid.toRows)
private def box19941_27_gram346_run32 : Option (Grid 12) := box19941_27_gram346_run32Rows.map Grid.ofRows
private theorem box19941_27_gram346_run32_eq : (box19941_27_gram346_run0.bind (run row19941Orientation.signs 7 0xb3a7a365a5636532a6b163b0b630)) = box19941_27_gram346_run32 := by decide +kernel

private theorem box19941_27_gram346_run : box19941_27_gram345_left.bind (run row19941Orientation.signs 39 0xb3a7a365a5636532a6b163b0b630b6a7637575b461b460b4a674b0736052653264b150b16381b671b34140316120321074bab6a761b460b481b3b0732153605264b153b143b150b1b671b731b031) = box19941_27_gram346_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xb3a7a365a5636532a6b163b0b630b6a7637575b461b460b4a674b0736052653264b150b16381b671b34140316120321074bab6a761b460b481b3b0732153605264b153b143b150b1b671b731b031 box19941_27_gram346_run0_eq (box19941_27_gram346_run32_eq)

def box19941_27_gram346 : Tree 12 := .close 39 0xb3a7a365a5636532a6b163b0b630b6a7637575b461b460b4a674b0736052653264b150b16381b671b34140316120321074bab6a761b460b481b3b0732153605264b153b143b150b1b671b731b031
private theorem box19941_27_gram346_checked : box19941_27_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram345_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram346_run (by decide +kernel)

private def box19941_27_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram345_right.bind (run row19941Orientation.signs 32 0x63b5b6a5a5b3b6a365a3a563a65353626532a34163b0321063b8b6a721b560b3b2535362b632b6714351b251b051503121306320321021b5a653b25353626152653221306320321021b5b25353622130321021b5b253605250b12130321021b5b073b253))).map Grid.toRows)
private def box19941_27_gram347_run0 : Option (Grid 12) := box19941_27_gram347_run0Rows.map Grid.ofRows
private theorem box19941_27_gram347_run0_eq : (box19941_27_gram345_right.bind (run row19941Orientation.signs 32 0x63b5b6a5a5b3b6a365a3a563a65353626532a34163b0321063b8b6a721b560b3b2535362b632b6714351b251b051503121306320321021b5a653b25353626152653221306320321021b5b25353622130321021b5b253605250b12130321021b5b073b253)) = box19941_27_gram347_run0 := by decide +kernel

private def box19941_27_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram347_run0.bind (run row19941Orientation.signs 18 0x63b5b6a5a5b3b6a365a3a563a65353626532a34163b0321063b8b6a721b560b3b2535362))).map Grid.toRows)
private def box19941_27_gram347_run32 : Option (Grid 12) := box19941_27_gram347_run32Rows.map Grid.ofRows
private theorem box19941_27_gram347_run32_eq : (box19941_27_gram347_run0.bind (run row19941Orientation.signs 18 0x63b5b6a5a5b3b6a365a3a563a65353626532a34163b0321063b8b6a721b560b3b2535362)) = box19941_27_gram347_run32 := by decide +kernel

private theorem box19941_27_gram347_run : box19941_27_gram345_right.bind (run row19941Orientation.signs 50 0x63b5b6a5a5b3b6a365a3a563a65353626532a34163b0321063b8b6a721b560b3b2535362b632b6714351b251b051503121306320321021b5a653b25353626152653221306320321021b5b25353622130321021b5b253605250b12130321021b5b073b253) = box19941_27_gram347_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x63b5b6a5a5b3b6a365a3a563a65353626532a34163b0321063b8b6a721b560b3b2535362b632b6714351b251b051503121306320321021b5a653b25353626152653221306320321021b5b25353622130321021b5b253605250b12130321021b5b073b253 box19941_27_gram347_run0_eq (box19941_27_gram347_run32_eq)

def box19941_27_gram347 : Tree 12 := .close 50 0x63b5b6a5a5b3b6a365a3a563a65353626532a34163b0321063b8b6a721b560b3b2535362b632b6714351b251b051503121306320321021b5a653b25353626152653221306320321021b5b25353622130321021b5b253605250b12130321021b5b073b253
private theorem box19941_27_gram347_checked : box19941_27_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram345_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram347_run (by decide +kernel)

def box19941_27_gram345 : Tree 12 := .split 17 0xb6a7a653b341a341403163206120605250b1435143ba71baa5b4a1b4b07354b1b341 3 11 (-103522860042960) box19941_27_gram346 box19941_27_gram347
private theorem box19941_27_gram345_checked : box19941_27_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram344_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram345_run box19941_27_gram345_left_eq box19941_27_gram345_right_eq box19941_27_gram346_checked box19941_27_gram347_checked

private def box19941_27_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram344_right.bind (run row19941Orientation.signs 32 0xa910a096a67575b460949174907490626052653292b150b1a97175414031974074ba65a7637597b475b46094b974a974a67491749074b073b2539062653264b192b1908143719761b7417541b34190414031612074ba63b864a7b26561b460b4b974917464b1b6714371b7414031612074bab6a797b491a4a974a653b7a14371a051a341703174ba71baa9b4a5b4a1b454b1b341))).map Grid.toRows)
private def box19941_27_gram348_run0 : Option (Grid 12) := box19941_27_gram348_run0Rows.map Grid.ofRows
private theorem box19941_27_gram348_run0_eq : (box19941_27_gram344_right.bind (run row19941Orientation.signs 32 0xa910a096a67575b460949174907490626052653292b150b1a97175414031974074ba65a7637597b475b46094b974a974a67491749074b073b2539062653264b192b1908143719761b7417541b34190414031612074ba63b864a7b26561b460b4b974917464b1b6714371b7414031612074bab6a797b491a4a974a653b7a14371a051a341703174ba71baa9b4a5b4a1b454b1b341)) = box19941_27_gram348_run0 := by decide +kernel

private def box19941_27_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram348_run0.bind (run row19941Orientation.signs 32 0xa910a096a67575b460949174907490626052653292b150b1a97175414031974074ba65a7637597b475b46094b974a974a67491749074b073b2539062653264b192b1908143719761b7417541b341904140316120))).map Grid.toRows)
private def box19941_27_gram348_run32 : Option (Grid 12) := box19941_27_gram348_run32Rows.map Grid.ofRows
private theorem box19941_27_gram348_run32_eq : (box19941_27_gram348_run0.bind (run row19941Orientation.signs 32 0xa910a096a67575b460949174907490626052653292b150b1a97175414031974074ba65a7637597b475b46094b974a974a67491749074b073b2539062653264b192b1908143719761b7417541b341904140316120)) = box19941_27_gram348_run32 := by decide +kernel

private def box19941_27_gram348_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram348_run32.bind (run row19941Orientation.signs 10 0xa910a096a67575b4609491749074906260526532))).map Grid.toRows)
private def box19941_27_gram348_run64 : Option (Grid 12) := box19941_27_gram348_run64Rows.map Grid.ofRows
private theorem box19941_27_gram348_run64_eq : (box19941_27_gram348_run32.bind (run row19941Orientation.signs 10 0xa910a096a67575b4609491749074906260526532)) = box19941_27_gram348_run64 := by decide +kernel

private theorem box19941_27_gram348_run : box19941_27_gram344_right.bind (run row19941Orientation.signs 74 0xa910a096a67575b460949174907490626052653292b150b1a97175414031974074ba65a7637597b475b46094b974a974a67491749074b073b2539062653264b192b1908143719761b7417541b34190414031612074ba63b864a7b26561b460b4b974917464b1b6714371b7414031612074bab6a797b491a4a974a653b7a14371a051a341703174ba71baa9b4a5b4a1b454b1b341) = box19941_27_gram348_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0xa910a096a67575b460949174907490626052653292b150b1a97175414031974074ba65a7637597b475b46094b974a974a67491749074b073b2539062653264b192b1908143719761b7417541b34190414031612074ba63b864a7b26561b460b4b974917464b1b6714371b7414031612074bab6a797b491a4a974a653b7a14371a051a341703174ba71baa9b4a5b4a1b454b1b341 box19941_27_gram348_run0_eq (run_from_eq row19941Orientation.signs 32 10 0xa910a096a67575b460949174907490626052653292b150b1a97175414031974074ba65a7637597b475b46094b974a974a67491749074b073b2539062653264b192b1908143719761b7417541b341904140316120 box19941_27_gram348_run32_eq (box19941_27_gram348_run64_eq))

def box19941_27_gram348 : Tree 12 := .close 74 0xa910a096a67575b460949174907490626052653292b150b1a97175414031974074ba65a7637597b475b46094b974a974a67491749074b073b2539062653264b192b1908143719761b7417541b34190414031612074ba63b864a7b26561b460b4b974917464b1b6714371b7414031612074bab6a797b491a4a974a653b7a14371a051a341703174ba71baa9b4a5b4a1b454b1b341
private theorem box19941_27_gram348_checked : box19941_27_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram344_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram348_run (by decide +kernel)

def box19941_27_gram344 : Tree 12 := .split 11 0x65326320605250b1b073657143516120605254b150b1 4 11 (84708178831131) box19941_27_gram345 box19941_27_gram348
private theorem box19941_27_gram344_checked : box19941_27_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram343_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram344_run box19941_27_gram344_left_eq box19941_27_gram344_right_eq box19941_27_gram345_checked box19941_27_gram348_checked

private def box19941_27_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram343_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram349_run0 : Option (Grid 12) := box19941_27_gram349_run0Rows.map Grid.ofRows
private theorem box19941_27_gram349_run0_eq : (box19941_27_gram343_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram349_run0 := by decide +kernel

private theorem box19941_27_gram349_run : box19941_27_gram343_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram349_run0 :=
  box19941_27_gram349_run0_eq

def box19941_27_gram349 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram349_checked : box19941_27_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram343_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram349_run (by decide +kernel)

def box19941_27_gram343 : Tree 12 := .split 3 0x70b4b07370b4 1 11 (107299416468302) box19941_27_gram344 box19941_27_gram349
private theorem box19941_27_gram343_checked : box19941_27_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram342_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram343_run box19941_27_gram343_left_eq box19941_27_gram343_right_eq box19941_27_gram344_checked box19941_27_gram349_checked

private def box19941_27_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram342_right.bind (run row19941Orientation.signs 32 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974a67491746152653264b192b1b6919761b74174ba63b8b6a764a7b26561b4b97491746152653264b1b691b74174ba63b8b6a764a797b461b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461526532b671b74174ba63b897b465b2b6718671b74174ba91a4a97487b3b74174ba71baa9b4a1b4))).map Grid.toRows)
private def box19941_27_gram350_run0 : Option (Grid 12) := box19941_27_gram350_run0Rows.map Grid.ofRows
private theorem box19941_27_gram350_run0_eq : (box19941_27_gram342_right.bind (run row19941Orientation.signs 32 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974a67491746152653264b192b1b6919761b74174ba63b8b6a764a7b26561b4b97491746152653264b1b691b74174ba63b8b6a764a797b461b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461526532b671b74174ba63b897b465b2b6718671b74174ba91a4a97487b3b74174ba71baa9b4a1b4)) = box19941_27_gram350_run0 := by decide +kernel

private def box19941_27_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram350_run0.bind (run row19941Orientation.signs 32 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974a67491746152653264b192b1b6919761b74174ba63b8b6a764a7b26561b4b97491746152653264b1b691b74174ba63b8b6a764a797b461b4b974a67491746152))).map Grid.toRows)
private def box19941_27_gram350_run32 : Option (Grid 12) := box19941_27_gram350_run32Rows.map Grid.ofRows
private theorem box19941_27_gram350_run32_eq : (box19941_27_gram350_run0.bind (run row19941Orientation.signs 32 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974a67491746152653264b192b1b6919761b74174ba63b8b6a764a7b26561b4b97491746152653264b1b691b74174ba63b8b6a764a797b461b4b974a67491746152)) = box19941_27_gram350_run32 := by decide +kernel

private def box19941_27_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram350_run32.bind (run row19941Orientation.signs 32 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974))).map Grid.toRows)
private def box19941_27_gram350_run64 : Option (Grid 12) := box19941_27_gram350_run64Rows.map Grid.ofRows
private theorem box19941_27_gram350_run64_eq : (box19941_27_gram350_run32.bind (run row19941Orientation.signs 32 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974)) = box19941_27_gram350_run64 := by decide +kernel

private def box19941_27_gram350_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram350_run64.bind (run row19941Orientation.signs 24 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a67491749074536290626152))).map Grid.toRows)
private def box19941_27_gram350_run96 : Option (Grid 12) := box19941_27_gram350_run96Rows.map Grid.ofRows
private theorem box19941_27_gram350_run96_eq : (box19941_27_gram350_run64.bind (run row19941Orientation.signs 24 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a67491749074536290626152)) = box19941_27_gram350_run96 := by decide +kernel

private theorem box19941_27_gram350_run : box19941_27_gram342_right.bind (run row19941Orientation.signs 120 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974a67491746152653264b192b1b6919761b74174ba63b8b6a764a7b26561b4b97491746152653264b1b691b74174ba63b8b6a764a797b461b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461526532b671b74174ba63b897b465b2b6718671b74174ba91a4a97487b3b74174ba71baa9b4a1b4) = box19941_27_gram350_run96 :=
  run_from_eq row19941Orientation.signs 32 88 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974a67491746152653264b192b1b6919761b74174ba63b8b6a764a7b26561b4b97491746152653264b1b691b74174ba63b8b6a764a797b461b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461526532b671b74174ba63b897b465b2b6718671b74174ba91a4a97487b3b74174ba71baa9b4a1b4 box19941_27_gram350_run0_eq (run_from_eq row19941Orientation.signs 32 56 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974a67491746152653264b192b1b6919761b74174ba63b8b6a764a7b26561b4b97491746152653264b1b691b74174ba63b8b6a764a797b461b4b974a67491746152 box19941_27_gram350_run32_eq (run_from_eq row19941Orientation.signs 32 24 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974 box19941_27_gram350_run64_eq (box19941_27_gram350_run96_eq)))

def box19941_27_gram350 : Tree 12 := .close 120 0xa1626152a6326532a2b16391b291b961a261b2512130612093103210a296219661b46094a674917490745362906261526052653264b1b69163916081976192615021213032106497219661b491746152653264b1b691869197612130321074ba93b863b8a3b7b6a764a7219661b4b974a67491746152653264b192b1b6919761b74174ba63b8b6a764a7b26561b4b97491746152653264b1b691b74174ba63b8b6a764a797b461b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a674917461526532b671b74174ba63b897b465b2b6718671b74174ba91a4a97487b3b74174ba71baa9b4a1b4
private theorem box19941_27_gram350_checked : box19941_27_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram342_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram350_run (by decide +kernel)

def box19941_27_gram342 : Tree 12 := .split 3 0x74ba81b3b731 4 11 (96003797649717) box19941_27_gram343 box19941_27_gram350
private theorem box19941_27_gram342_checked : box19941_27_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram341_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram342_run box19941_27_gram342_left_eq box19941_27_gram342_right_eq box19941_27_gram343_checked box19941_27_gram350_checked

private def box19941_27_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram341_right.bind (run row19941Orientation.signs 22 0xb253753265326571213063206120321021b5b2536052603250212130321021b5b25321303210a2b521b5b253))).map Grid.toRows)
private def box19941_27_gram351_run0 : Option (Grid 12) := box19941_27_gram351_run0Rows.map Grid.ofRows
private theorem box19941_27_gram351_run0_eq : (box19941_27_gram341_right.bind (run row19941Orientation.signs 22 0xb253753265326571213063206120321021b5b2536052603250212130321021b5b25321303210a2b521b5b253)) = box19941_27_gram351_run0 := by decide +kernel

private theorem box19941_27_gram351_run : box19941_27_gram341_right.bind (run row19941Orientation.signs 22 0xb253753265326571213063206120321021b5b2536052603250212130321021b5b25321303210a2b521b5b253) = box19941_27_gram351_run0 :=
  box19941_27_gram351_run0_eq

private def box19941_27_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram351_run0 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram351_left : Option (Grid 12) := box19941_27_gram351_leftRows.map Grid.ofRows
private theorem box19941_27_gram351_left_eq : splitChild? row19941Orientation.signs box19941_27_gram351_run0 0 0 4 11 (96003797649717) false = box19941_27_gram351_left := by decide +kernel

private def box19941_27_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram351_run0 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram351_right : Option (Grid 12) := box19941_27_gram351_rightRows.map Grid.ofRows
private theorem box19941_27_gram351_right_eq : splitChild? row19941Orientation.signs box19941_27_gram351_run0 0 0 4 11 (96003797649717) true = box19941_27_gram351_right := by decide +kernel

private theorem box19941_27_gram352_run : box19941_27_gram351_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram351_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram351_left

private def box19941_27_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram351_left 0 0 1 11 (107299416468302) false).map Grid.toRows)
private def box19941_27_gram352_left : Option (Grid 12) := box19941_27_gram352_leftRows.map Grid.ofRows
private theorem box19941_27_gram352_left_eq : splitChild? row19941Orientation.signs box19941_27_gram351_left 0 0 1 11 (107299416468302) false = box19941_27_gram352_left := by decide +kernel

private def box19941_27_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram351_left 0 0 1 11 (107299416468302) true).map Grid.toRows)
private def box19941_27_gram352_right : Option (Grid 12) := box19941_27_gram352_rightRows.map Grid.ofRows
private theorem box19941_27_gram352_right_eq : splitChild? row19941Orientation.signs box19941_27_gram351_left 0 0 1 11 (107299416468302) true = box19941_27_gram352_right := by decide +kernel

private def box19941_27_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram352_left.bind (run row19941Orientation.signs 31 0xa632a35163203210a276a5b3a2b372b3a653b253725321535362605265327531502121306320321021b5a354b253536243512130321021b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram353_run0 : Option (Grid 12) := box19941_27_gram353_run0Rows.map Grid.ofRows
private theorem box19941_27_gram353_run0_eq : (box19941_27_gram352_left.bind (run row19941Orientation.signs 31 0xa632a35163203210a276a5b3a2b372b3a653b253725321535362605265327531502121306320321021b5a354b253536243512130321021b5a5b4a1b454b1)) = box19941_27_gram353_run0 := by decide +kernel

private theorem box19941_27_gram353_run : box19941_27_gram352_left.bind (run row19941Orientation.signs 31 0xa632a35163203210a276a5b3a2b372b3a653b253725321535362605265327531502121306320321021b5a354b253536243512130321021b5a5b4a1b454b1) = box19941_27_gram353_run0 :=
  box19941_27_gram353_run0_eq

def box19941_27_gram353 : Tree 12 := .close 31 0xa632a35163203210a276a5b3a2b372b3a653b253725321535362605265327531502121306320321021b5a354b253536243512130321021b5a5b4a1b454b1
private theorem box19941_27_gram353_checked : box19941_27_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram352_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram353_run (by decide +kernel)

private def box19941_27_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram352_right.bind (run row19941Orientation.signs 17 0x70b4b07374ba70b495a4b754403174bab754a354435175ba74baa5b454b1b051b731))).map Grid.toRows)
private def box19941_27_gram354_run0 : Option (Grid 12) := box19941_27_gram354_run0Rows.map Grid.ofRows
private theorem box19941_27_gram354_run0_eq : (box19941_27_gram352_right.bind (run row19941Orientation.signs 17 0x70b4b07374ba70b495a4b754403174bab754a354435175ba74baa5b454b1b051b731)) = box19941_27_gram354_run0 := by decide +kernel

private theorem box19941_27_gram354_run : box19941_27_gram352_right.bind (run row19941Orientation.signs 17 0x70b4b07374ba70b495a4b754403174bab754a354435175ba74baa5b454b1b051b731) = box19941_27_gram354_run0 :=
  box19941_27_gram354_run0_eq

private def box19941_27_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram354_run0 0 0 3 11 (-84708178831133) false).map Grid.toRows)
private def box19941_27_gram354_left : Option (Grid 12) := box19941_27_gram354_leftRows.map Grid.ofRows
private theorem box19941_27_gram354_left_eq : splitChild? row19941Orientation.signs box19941_27_gram354_run0 0 0 3 11 (-84708178831133) false = box19941_27_gram354_left := by decide +kernel

private def box19941_27_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram354_run0 0 0 3 11 (-84708178831133) true).map Grid.toRows)
private def box19941_27_gram354_right : Option (Grid 12) := box19941_27_gram354_rightRows.map Grid.ofRows
private theorem box19941_27_gram354_right_eq : splitChild? row19941Orientation.signs box19941_27_gram354_run0 0 0 3 11 (-84708178831133) true = box19941_27_gram354_right := by decide +kernel

private def box19941_27_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram354_left.bind (run row19941Orientation.signs 32 0x61526532603297812130632032102130321021b591759574a653b253653221306320321021b575b4b2536153605250b197812130321074ba21b587b3a5b381b3b073b253b731))).map Grid.toRows)
private def box19941_27_gram355_run0 : Option (Grid 12) := box19941_27_gram355_run0Rows.map Grid.ofRows
private theorem box19941_27_gram355_run0_eq : (box19941_27_gram354_left.bind (run row19941Orientation.signs 32 0x61526532603297812130632032102130321021b591759574a653b253653221306320321021b575b4b2536153605250b197812130321074ba21b587b3a5b381b3b073b253b731)) = box19941_27_gram355_run0 := by decide +kernel

private def box19941_27_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram355_run0.bind (run row19941Orientation.signs 3 0x615265326032))).map Grid.toRows)
private def box19941_27_gram355_run32 : Option (Grid 12) := box19941_27_gram355_run32Rows.map Grid.ofRows
private theorem box19941_27_gram355_run32_eq : (box19941_27_gram355_run0.bind (run row19941Orientation.signs 3 0x615265326032)) = box19941_27_gram355_run32 := by decide +kernel

private theorem box19941_27_gram355_run : box19941_27_gram354_left.bind (run row19941Orientation.signs 35 0x61526532603297812130632032102130321021b591759574a653b253653221306320321021b575b4b2536153605250b197812130321074ba21b587b3a5b381b3b073b253b731) = box19941_27_gram355_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x61526532603297812130632032102130321021b591759574a653b253653221306320321021b575b4b2536153605250b197812130321074ba21b587b3a5b381b3b073b253b731 box19941_27_gram355_run0_eq (box19941_27_gram355_run32_eq)

private def box19941_27_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram355_run32 0 0 4 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram355_left : Option (Grid 12) := box19941_27_gram355_leftRows.map Grid.ofRows
private theorem box19941_27_gram355_left_eq : splitChild? row19941Orientation.signs box19941_27_gram355_run32 0 0 4 11 (84708178831131) false = box19941_27_gram355_left := by decide +kernel

private def box19941_27_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram355_run32 0 0 4 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram355_right : Option (Grid 12) := box19941_27_gram355_rightRows.map Grid.ofRows
private theorem box19941_27_gram355_right_eq : splitChild? row19941Orientation.signs box19941_27_gram355_run32 0 0 4 11 (84708178831131) true = box19941_27_gram355_right := by decide +kernel

private def box19941_27_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram355_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b060b3a253b63263203210b6a721b5b7546052a632a341504140316320b253a25360524351a051a34153415041403143baa5b475b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram356_run0 : Option (Grid 12) := box19941_27_gram356_run0Rows.map Grid.ofRows
private theorem box19941_27_gram356_run0_eq : (box19941_27_gram355_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b060b3a253b63263203210b6a721b5b7546052a632a341504140316320b253a25360524351a051a34153415041403143baa5b475b4a1b454b1)) = box19941_27_gram356_run0 := by decide +kernel

private theorem box19941_27_gram356_run : box19941_27_gram355_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b060b3a253b63263203210b6a721b5b7546052a632a341504140316320b253a25360524351a051a34153415041403143baa5b475b4a1b454b1) = box19941_27_gram356_run0 :=
  box19941_27_gram356_run0_eq

def box19941_27_gram356 : Tree 12 := .close 32 0xb0a3a073a36263b060b3a253b63263203210b6a721b5b7546052a632a341504140316320b253a25360524351a051a34153415041403143baa5b475b4a1b454b1
private theorem box19941_27_gram356_checked : box19941_27_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram355_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram356_run (by decide +kernel)

private def box19941_27_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram355_right.bind (run row19941Orientation.signs 32 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371b74121306320321074bab6a7a296429621b561b4b974a974917487b3a2b392b3a653b2536152653264b19781b671b741213063206120321074ba93b8b6a721b5937575b461b491a4b974a974957487b3a653b253605264b19781b6719571b741a34153415041403174ba43ba71bab6a79175a9b4a5b475b4a1b49574b75454b1))).map Grid.toRows)
private def box19941_27_gram357_run0 : Option (Grid 12) := box19941_27_gram357_run0Rows.map Grid.ofRows
private theorem box19941_27_gram357_run0_eq : (box19941_27_gram355_right.bind (run row19941Orientation.signs 32 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371b74121306320321074bab6a7a296429621b561b4b974a974917487b3a2b392b3a653b2536152653264b19781b671b741213063206120321074ba93b8b6a721b5937575b461b491a4b974a974957487b3a653b253605264b19781b6719571b741a34153415041403174ba43ba71bab6a79175a9b4a5b475b4a1b49574b75454b1)) = box19941_27_gram357_run0 := by decide +kernel

private def box19941_27_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram357_run0.bind (run row19941Orientation.signs 32 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371b74121306320321074bab6a7a296429621b561b4b974a974917487b3a2b392b3a653b2536152653264b19781b671b741213063206120321074ba93b8b6a721b5))).map Grid.toRows)
private def box19941_27_gram357_run32 : Option (Grid 12) := box19941_27_gram357_run32Rows.map Grid.ofRows
private theorem box19941_27_gram357_run32_eq : (box19941_27_gram357_run0.bind (run row19941Orientation.signs 32 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371b74121306320321074bab6a7a296429621b561b4b974a974917487b3a2b392b3a653b2536152653264b19781b671b741213063206120321074ba93b8b6a721b5)) = box19941_27_gram357_run32 := by decide +kernel

private def box19941_27_gram357_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram357_run32.bind (run row19941Orientation.signs 32 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371))).map Grid.toRows)
private def box19941_27_gram357_run64 : Option (Grid 12) := box19941_27_gram357_run64Rows.map Grid.ofRows
private theorem box19941_27_gram357_run64_eq : (box19941_27_gram357_run32.bind (run row19941Orientation.signs 32 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371)) = box19941_27_gram357_run64 := by decide +kernel

private def box19941_27_gram357_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram357_run64.bind (run row19941Orientation.signs 11 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0))).map Grid.toRows)
private def box19941_27_gram357_run96 : Option (Grid 12) := box19941_27_gram357_run96Rows.map Grid.ofRows
private theorem box19941_27_gram357_run96_eq : (box19941_27_gram357_run64.bind (run row19941Orientation.signs 11 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0)) = box19941_27_gram357_run96 := by decide +kernel

private theorem box19941_27_gram357_run : box19941_27_gram355_right.bind (run row19941Orientation.signs 107 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371b74121306320321074bab6a7a296429621b561b4b974a974917487b3a2b392b3a653b2536152653264b19781b671b741213063206120321074ba93b8b6a721b5937575b461b491a4b974a974957487b3a653b253605264b19781b6719571b741a34153415041403174ba43ba71bab6a79175a9b4a5b475b4a1b49574b75454b1) = box19941_27_gram357_run96 :=
  run_from_eq row19941Orientation.signs 32 75 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371b74121306320321074bab6a7a296429621b561b4b974a974917487b3a2b392b3a653b2536152653264b19781b671b741213063206120321074ba93b8b6a721b5937575b461b491a4b974a974957487b3a653b253605264b19781b6719571b741a34153415041403174ba43ba71bab6a79175a9b4a5b475b4a1b49574b75454b1 box19941_27_gram357_run0_eq (run_from_eq row19941Orientation.signs 32 43 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371b74121306320321074bab6a7a296429621b561b4b974a974917487b3a2b392b3a653b2536152653264b19781b671b741213063206120321074ba93b8b6a721b5 box19941_27_gram357_run32_eq (run_from_eq row19941Orientation.signs 32 11 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371 box19941_27_gram357_run64_eq (box19941_27_gram357_run96_eq)))

def box19941_27_gram357 : Tree 12 := .close 107 0xa16561b4a5b365b3b6a3a653a3626152b632653263b0321063b8b6a7a29621b460b4a974a2b3b253b632a63242b1b671b7412130321074ba63b8a296429621b59274a2b392b3b2537253a63264b142b19781b6719371b74121306320321074bab6a7a296429621b561b4b974a974917487b3a2b392b3a653b2536152653264b19781b671b741213063206120321074ba93b8b6a721b5937575b461b491a4b974a974957487b3a653b253605264b19781b6719571b741a34153415041403174ba43ba71bab6a79175a9b4a5b475b4a1b49574b75454b1
private theorem box19941_27_gram357_checked : box19941_27_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram355_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram357_run (by decide +kernel)

def box19941_27_gram355 : Tree 12 := .split 35 0x61526532603297812130632032102130321021b591759574a653b253653221306320321021b575b4b2536153605250b197812130321074ba21b587b3a5b381b3b073b253b731 4 11 (84708178831131) box19941_27_gram356 box19941_27_gram357
private theorem box19941_27_gram355_checked : box19941_27_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram354_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram355_run box19941_27_gram355_left_eq box19941_27_gram355_right_eq box19941_27_gram356_checked box19941_27_gram357_checked

private def box19941_27_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram354_right.bind (run row19941Orientation.signs 18 0x5362321065a721b575b4a5b3a653b253536265326320321074ba21b5a354a5b3b253b730))).map Grid.toRows)
private def box19941_27_gram358_run0 : Option (Grid 12) := box19941_27_gram358_run0Rows.map Grid.ofRows
private theorem box19941_27_gram358_run0_eq : (box19941_27_gram354_right.bind (run row19941Orientation.signs 18 0x5362321065a721b575b4a5b3a653b253536265326320321074ba21b5a354a5b3b253b730)) = box19941_27_gram358_run0 := by decide +kernel

private theorem box19941_27_gram358_run : box19941_27_gram354_right.bind (run row19941Orientation.signs 18 0x5362321065a721b575b4a5b3a653b253536265326320321074ba21b5a354a5b3b253b730) = box19941_27_gram358_run0 :=
  box19941_27_gram358_run0_eq

def box19941_27_gram358 : Tree 12 := .close 18 0x5362321065a721b575b4a5b3a653b253536265326320321074ba21b5a354a5b3b253b730
private theorem box19941_27_gram358_checked : box19941_27_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram354_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram358_run (by decide +kernel)

def box19941_27_gram354 : Tree 12 := .split 17 0x70b4b07374ba70b495a4b754403174bab754a354435175ba74baa5b454b1b051b731 3 11 (-84708178831133) box19941_27_gram355 box19941_27_gram358
private theorem box19941_27_gram354_checked : box19941_27_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram352_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram354_run box19941_27_gram354_left_eq box19941_27_gram354_right_eq box19941_27_gram355_checked box19941_27_gram358_checked

def box19941_27_gram352 : Tree 12 := .split 0 0x0 1 11 (107299416468302) box19941_27_gram353 box19941_27_gram354
private theorem box19941_27_gram352_checked : box19941_27_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram351_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram352_run box19941_27_gram352_left_eq box19941_27_gram352_right_eq box19941_27_gram353_checked box19941_27_gram354_checked

private def box19941_27_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram351_right.bind (run row19941Orientation.signs 2 0x74ba43ba))).map Grid.toRows)
private def box19941_27_gram359_run0 : Option (Grid 12) := box19941_27_gram359_run0Rows.map Grid.ofRows
private theorem box19941_27_gram359_run0_eq : (box19941_27_gram351_right.bind (run row19941Orientation.signs 2 0x74ba43ba)) = box19941_27_gram359_run0 := by decide +kernel

private theorem box19941_27_gram359_run : box19941_27_gram351_right.bind (run row19941Orientation.signs 2 0x74ba43ba) = box19941_27_gram359_run0 :=
  box19941_27_gram359_run0_eq

private def box19941_27_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram359_run0 0 0 1 11 (107299416468302) false).map Grid.toRows)
private def box19941_27_gram359_left : Option (Grid 12) := box19941_27_gram359_leftRows.map Grid.ofRows
private theorem box19941_27_gram359_left_eq : splitChild? row19941Orientation.signs box19941_27_gram359_run0 0 0 1 11 (107299416468302) false = box19941_27_gram359_left := by decide +kernel

private def box19941_27_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram359_run0 0 0 1 11 (107299416468302) true).map Grid.toRows)
private def box19941_27_gram359_right : Option (Grid 12) := box19941_27_gram359_rightRows.map Grid.ofRows
private theorem box19941_27_gram359_right_eq : splitChild? row19941Orientation.signs box19941_27_gram359_run0 0 0 1 11 (107299416468302) true = box19941_27_gram359_right := by decide +kernel

private def box19941_27_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram359_left.bind (run row19941Orientation.signs 32 0x631061ba63b8b6a7b653a653615353626052b63265326032b7a1b671b741502121306320321074ba71ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1))).map Grid.toRows)
private def box19941_27_gram360_run0 : Option (Grid 12) := box19941_27_gram360_run0Rows.map Grid.ofRows
private theorem box19941_27_gram360_run0_eq : (box19941_27_gram359_left.bind (run row19941Orientation.signs 32 0x631061ba63b8b6a7b653a653615353626052b63265326032b7a1b671b741502121306320321074ba71ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1)) = box19941_27_gram360_run0 := by decide +kernel

private def box19941_27_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram360_run0.bind (run row19941Orientation.signs 5 0x631061ba63b8b6a7b653))).map Grid.toRows)
private def box19941_27_gram360_run32 : Option (Grid 12) := box19941_27_gram360_run32Rows.map Grid.ofRows
private theorem box19941_27_gram360_run32_eq : (box19941_27_gram360_run0.bind (run row19941Orientation.signs 5 0x631061ba63b8b6a7b653)) = box19941_27_gram360_run32 := by decide +kernel

private theorem box19941_27_gram360_run : box19941_27_gram359_left.bind (run row19941Orientation.signs 37 0x631061ba63b8b6a7b653a653615353626052b63265326032b7a1b671b741502121306320321074ba71ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1) = box19941_27_gram360_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x631061ba63b8b6a7b653a653615353626052b63265326032b7a1b671b741502121306320321074ba71ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1 box19941_27_gram360_run0_eq (box19941_27_gram360_run32_eq)

def box19941_27_gram360 : Tree 12 := .close 37 0x631061ba63b8b6a7b653a653615353626052b63265326032b7a1b671b741502121306320321074ba71ba21b5a354b25353626052a5b14351b74150212130321074ba21b5a1b4b75454b1
private theorem box19941_27_gram360_checked : box19941_27_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram359_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram360_run (by decide +kernel)

private def box19941_27_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram359_right.bind (run row19941Orientation.signs 32 0xa19661b5a67575b461b4a9749174a6b39783b653653263b074ba93b863b8b6a7b97487b360b3a653b6326532b74174ba63b8a3b7b6a7a67464b1b671b74174bab6a7b073a653b74174ba71ba70b4a354a5b14351b74174baa1b454b1b051b731))).map Grid.toRows)
private def box19941_27_gram361_run0 : Option (Grid 12) := box19941_27_gram361_run0Rows.map Grid.ofRows
private theorem box19941_27_gram361_run0_eq : (box19941_27_gram359_right.bind (run row19941Orientation.signs 32 0xa19661b5a67575b461b4a9749174a6b39783b653653263b074ba93b863b8b6a7b97487b360b3a653b6326532b74174ba63b8a3b7b6a7a67464b1b671b74174bab6a7b073a653b74174ba71ba70b4a354a5b14351b74174baa1b454b1b051b731)) = box19941_27_gram361_run0 := by decide +kernel

private def box19941_27_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram361_run0.bind (run row19941Orientation.signs 16 0xa19661b5a67575b461b4a9749174a6b39783b653653263b074ba93b863b8b6a7))).map Grid.toRows)
private def box19941_27_gram361_run32 : Option (Grid 12) := box19941_27_gram361_run32Rows.map Grid.ofRows
private theorem box19941_27_gram361_run32_eq : (box19941_27_gram361_run0.bind (run row19941Orientation.signs 16 0xa19661b5a67575b461b4a9749174a6b39783b653653263b074ba93b863b8b6a7)) = box19941_27_gram361_run32 := by decide +kernel

private theorem box19941_27_gram361_run : box19941_27_gram359_right.bind (run row19941Orientation.signs 48 0xa19661b5a67575b461b4a9749174a6b39783b653653263b074ba93b863b8b6a7b97487b360b3a653b6326532b74174ba63b8a3b7b6a7a67464b1b671b74174bab6a7b073a653b74174ba71ba70b4a354a5b14351b74174baa1b454b1b051b731) = box19941_27_gram361_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0xa19661b5a67575b461b4a9749174a6b39783b653653263b074ba93b863b8b6a7b97487b360b3a653b6326532b74174ba63b8a3b7b6a7a67464b1b671b74174bab6a7b073a653b74174ba71ba70b4a354a5b14351b74174baa1b454b1b051b731 box19941_27_gram361_run0_eq (box19941_27_gram361_run32_eq)

def box19941_27_gram361 : Tree 12 := .close 48 0xa19661b5a67575b461b4a9749174a6b39783b653653263b074ba93b863b8b6a7b97487b360b3a653b6326532b74174ba63b8a3b7b6a7a67464b1b671b74174bab6a7b073a653b74174ba71ba70b4a354a5b14351b74174baa1b454b1b051b731
private theorem box19941_27_gram361_checked : box19941_27_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram359_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram361_run (by decide +kernel)

def box19941_27_gram359 : Tree 12 := .split 2 0x74ba43ba 1 11 (107299416468302) box19941_27_gram360 box19941_27_gram361
private theorem box19941_27_gram359_checked : box19941_27_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram351_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram359_run box19941_27_gram359_left_eq box19941_27_gram359_right_eq box19941_27_gram360_checked box19941_27_gram361_checked

def box19941_27_gram351 : Tree 12 := .split 22 0xb253753265326571213063206120321021b5b2536052603250212130321021b5b25321303210a2b521b5b253 4 11 (96003797649717) box19941_27_gram352 box19941_27_gram359
private theorem box19941_27_gram351_checked : box19941_27_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram341_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram351_run box19941_27_gram351_left_eq box19941_27_gram351_right_eq box19941_27_gram352_checked box19941_27_gram359_checked

def box19941_27_gram341 : Tree 12 := .split 3 0xb251b051b731 3 11 (-96003797649718) box19941_27_gram342 box19941_27_gram351
theorem box19941_27_gram341_checked : box19941_27_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram321_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram341_run box19941_27_gram341_left_eq box19941_27_gram341_right_eq box19941_27_gram342_checked box19941_27_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
