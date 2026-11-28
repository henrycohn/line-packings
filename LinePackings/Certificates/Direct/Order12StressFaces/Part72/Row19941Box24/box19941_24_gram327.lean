module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram327_run : box19941_24_gram267_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram267_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram267_right

private def box19941_24_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram267_right 0 0 1 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram327_left : Option (Grid 12) := box19941_24_gram327_leftRows.map Grid.ofRows
private theorem box19941_24_gram327_left_eq : splitChild? row19941Orientation.signs box19941_24_gram267_right 0 0 1 11 (94769787918475) false = box19941_24_gram327_left := by decide +kernel

private def box19941_24_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram267_right 0 0 1 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram327_right : Option (Grid 12) := box19941_24_gram327_rightRows.map Grid.ofRows
private theorem box19941_24_gram327_right_eq : splitChild? row19941Orientation.signs box19941_24_gram267_right 0 0 1 11 (94769787918475) true = box19941_24_gram327_right := by decide +kernel

private def box19941_24_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram327_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_24_gram328_run0 : Option (Grid 12) := box19941_24_gram328_run0Rows.map Grid.ofRows
private theorem box19941_24_gram328_run0_eq : (box19941_24_gram327_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_24_gram328_run0 := by decide +kernel

private theorem box19941_24_gram328_run : box19941_24_gram327_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_24_gram328_run0 :=
  box19941_24_gram328_run0_eq

private def box19941_24_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram328_run0 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram328_left : Option (Grid 12) := box19941_24_gram328_leftRows.map Grid.ofRows
private theorem box19941_24_gram328_left_eq : splitChild? row19941Orientation.signs box19941_24_gram328_run0 0 0 3 11 (-94769787918477) false = box19941_24_gram328_left := by decide +kernel

private def box19941_24_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram328_run0 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram328_right : Option (Grid 12) := box19941_24_gram328_rightRows.map Grid.ofRows
private theorem box19941_24_gram328_right_eq : splitChild? row19941Orientation.signs box19941_24_gram328_run0 0 0 3 11 (-94769787918477) true = box19941_24_gram328_right := by decide +kernel

private def box19941_24_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram328_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_24_gram329_run0 : Option (Grid 12) := box19941_24_gram329_run0Rows.map Grid.ofRows
private theorem box19941_24_gram329_run0_eq : (box19941_24_gram328_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_24_gram329_run0 := by decide +kernel

private theorem box19941_24_gram329_run : box19941_24_gram328_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_24_gram329_run0 :=
  box19941_24_gram329_run0_eq

private def box19941_24_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram329_run0 0 0 4 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram329_left : Option (Grid 12) := box19941_24_gram329_leftRows.map Grid.ofRows
private theorem box19941_24_gram329_left_eq : splitChild? row19941Orientation.signs box19941_24_gram329_run0 0 0 4 11 (94769787918475) false = box19941_24_gram329_left := by decide +kernel

private def box19941_24_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram329_run0 0 0 4 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram329_right : Option (Grid 12) := box19941_24_gram329_rightRows.map Grid.ofRows
private theorem box19941_24_gram329_right_eq : splitChild? row19941Orientation.signs box19941_24_gram329_run0 0 0 4 11 (94769787918475) true = box19941_24_gram329_right := by decide +kernel

private def box19941_24_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram329_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_24_gram330_run0 : Option (Grid 12) := box19941_24_gram330_run0Rows.map Grid.ofRows
private theorem box19941_24_gram330_run0_eq : (box19941_24_gram329_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_24_gram330_run0 := by decide +kernel

private theorem box19941_24_gram330_run : box19941_24_gram329_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_24_gram330_run0 :=
  box19941_24_gram330_run0_eq

private def box19941_24_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram330_run0 0 0 1 11 (83406183512805) false).map Grid.toRows)
private def box19941_24_gram330_left : Option (Grid 12) := box19941_24_gram330_leftRows.map Grid.ofRows
private theorem box19941_24_gram330_left_eq : splitChild? row19941Orientation.signs box19941_24_gram330_run0 0 0 1 11 (83406183512805) false = box19941_24_gram330_left := by decide +kernel

private def box19941_24_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram330_run0 0 0 1 11 (83406183512805) true).map Grid.toRows)
private def box19941_24_gram330_right : Option (Grid 12) := box19941_24_gram330_rightRows.map Grid.ofRows
private theorem box19941_24_gram330_right_eq : splitChild? row19941Orientation.signs box19941_24_gram330_run0 0 0 1 11 (83406183512805) true = box19941_24_gram330_right := by decide +kernel

private def box19941_24_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram330_left.bind (run row19941Orientation.signs 32 0xb641b6a764a761a7a1b471b461b4b7a4a67474b164b1b671b471b74161b074bab6a76175a67474b164b1b671b741754174ba61526532b7a1b741637074ba6175b741703175ba74ba71ba605274b150b1b730b0736571703171ba70b4b754b07374b174ba70b4b75475ba74baa1b4b652a5b174b154b1b051b731))).map Grid.toRows)
private def box19941_24_gram331_run0 : Option (Grid 12) := box19941_24_gram331_run0Rows.map Grid.ofRows
private theorem box19941_24_gram331_run0_eq : (box19941_24_gram330_left.bind (run row19941Orientation.signs 32 0xb641b6a764a761a7a1b471b461b4b7a4a67474b164b1b671b471b74161b074bab6a76175a67474b164b1b671b741754174ba61526532b7a1b741637074ba6175b741703175ba74ba71ba605274b150b1b730b0736571703171ba70b4b754b07374b174ba70b4b75475ba74baa1b4b652a5b174b154b1b051b731)) = box19941_24_gram331_run0 := by decide +kernel

private def box19941_24_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram331_run0.bind (run row19941Orientation.signs 29 0xb641b6a764a761a7a1b471b461b4b7a4a67474b164b1b671b471b74161b074bab6a76175a67474b164b1b671b741754174ba61526532b7a1b741))).map Grid.toRows)
private def box19941_24_gram331_run32 : Option (Grid 12) := box19941_24_gram331_run32Rows.map Grid.ofRows
private theorem box19941_24_gram331_run32_eq : (box19941_24_gram331_run0.bind (run row19941Orientation.signs 29 0xb641b6a764a761a7a1b471b461b4b7a4a67474b164b1b671b471b74161b074bab6a76175a67474b164b1b671b741754174ba61526532b7a1b741)) = box19941_24_gram331_run32 := by decide +kernel

private theorem box19941_24_gram331_run : box19941_24_gram330_left.bind (run row19941Orientation.signs 61 0xb641b6a764a761a7a1b471b461b4b7a4a67474b164b1b671b471b74161b074bab6a76175a67474b164b1b671b741754174ba61526532b7a1b741637074ba6175b741703175ba74ba71ba605274b150b1b730b0736571703171ba70b4b754b07374b174ba70b4b75475ba74baa1b4b652a5b174b154b1b051b731) = box19941_24_gram331_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb641b6a764a761a7a1b471b461b4b7a4a67474b164b1b671b471b74161b074bab6a76175a67474b164b1b671b741754174ba61526532b7a1b741637074ba6175b741703175ba74ba71ba605274b150b1b730b0736571703171ba70b4b754b07374b174ba70b4b75475ba74baa1b4b652a5b174b154b1b051b731 box19941_24_gram331_run0_eq (box19941_24_gram331_run32_eq)

def box19941_24_gram331 : Tree 12 := .close 61 0xb641b6a764a761a7a1b471b461b4b7a4a67474b164b1b671b471b74161b074bab6a76175a67474b164b1b671b741754174ba61526532b7a1b741637074ba6175b741703175ba74ba71ba605274b150b1b730b0736571703171ba70b4b754b07374b174ba70b4b75475ba74baa1b4b652a5b174b154b1b051b731
private theorem box19941_24_gram331_checked : box19941_24_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram330_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram331_run (by decide +kernel)

private def box19941_24_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram330_right.bind (run row19941Orientation.signs 32 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b253906292b190819761b7419041612074bab6a7b26561b460b4b9749174a6b164b1b671b741612074bab6a797b461b460b491a4b671b74174bab6a7a974a67464b1b671b74174bab74174bab741612074ba605250b140b16571b74174bab073b741703174ba71ba70b4b754435175ba74baa5b4a1b481b3b652a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_24_gram332_run0 : Option (Grid 12) := box19941_24_gram332_run0Rows.map Grid.ofRows
private theorem box19941_24_gram332_run0_eq : (box19941_24_gram330_right.bind (run row19941Orientation.signs 32 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b253906292b190819761b7419041612074bab6a7b26561b460b4b9749174a6b164b1b671b741612074bab6a797b461b460b491a4b671b74174bab6a7a974a67464b1b671b74174bab74174bab741612074ba605250b140b16571b74174bab073b741703174ba71ba70b4b754435175ba74baa5b4a1b481b3b652a5b154b1b251b051b731)) = box19941_24_gram332_run0 := by decide +kernel

private def box19941_24_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram332_run0.bind (run row19941Orientation.signs 32 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b253906292b190819761b7419041612074bab6a7b26561b460b4b9749174a6b164b1b671b741612074bab6a797b461b460b491a4b671b74174bab6a7a974a67464b1b671))).map Grid.toRows)
private def box19941_24_gram332_run32 : Option (Grid 12) := box19941_24_gram332_run32Rows.map Grid.ofRows
private theorem box19941_24_gram332_run32_eq : (box19941_24_gram332_run0.bind (run row19941Orientation.signs 32 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b253906292b190819761b7419041612074bab6a7b26561b460b4b9749174a6b164b1b671b741612074bab6a797b461b460b491a4b671b74174bab6a7a974a67464b1b671)) = box19941_24_gram332_run32 := by decide +kernel

private def box19941_24_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram332_run32.bind (run row19941Orientation.signs 32 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b2539062))).map Grid.toRows)
private def box19941_24_gram332_run64 : Option (Grid 12) := box19941_24_gram332_run64Rows.map Grid.ofRows
private theorem box19941_24_gram332_run64_eq : (box19941_24_gram332_run32.bind (run row19941Orientation.signs 32 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b2539062)) = box19941_24_gram332_run64 := by decide +kernel

private def box19941_24_gram332_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram332_run64.bind (run row19941Orientation.signs 2 0x96429271))).map Grid.toRows)
private def box19941_24_gram332_run96 : Option (Grid 12) := box19941_24_gram332_run96Rows.map Grid.ofRows
private theorem box19941_24_gram332_run96_eq : (box19941_24_gram332_run64.bind (run row19941Orientation.signs 2 0x96429271)) = box19941_24_gram332_run96 := by decide +kernel

private theorem box19941_24_gram332_run : box19941_24_gram330_right.bind (run row19941Orientation.signs 98 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b253906292b190819761b7419041612074bab6a7b26561b460b4b9749174a6b164b1b671b741612074bab6a797b461b460b491a4b671b74174bab6a7a974a67464b1b671b74174bab74174bab741612074ba605250b140b16571b74174bab073b741703174ba71ba70b4b754435175ba74baa5b4a1b481b3b652a5b154b1b251b051b731) = box19941_24_gram332_run96 :=
  run_from_eq row19941Orientation.signs 32 66 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b253906292b190819761b7419041612074bab6a7b26561b460b4b9749174a6b164b1b671b741612074bab6a797b461b460b491a4b671b74174bab6a7a974a67464b1b671b74174bab74174bab741612074ba605250b140b16571b74174bab073b741703174ba71ba70b4b754435175ba74baa5b4a1b481b3b652a5b154b1b251b051b731 box19941_24_gram332_run0_eq (run_from_eq row19941Orientation.signs 32 34 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b253906292b190819761b7419041612074bab6a7b26561b460b4b9749174a6b164b1b671b741612074bab6a797b461b460b491a4b671b74174bab6a7a974a67464b1b671 box19941_24_gram332_run32_eq (run_from_eq row19941Orientation.signs 32 2 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b2539062 box19941_24_gram332_run64_eq (box19941_24_gram332_run96_eq)))

def box19941_24_gram332 : Tree 12 := .close 98 0x96429271423164907190974072407230713021304310321074ba649740974296219661b470949174906292b1b6714371b74164909740612074ba609491749074b253906292b190819761b7419041612074bab6a7b26561b460b4b9749174a6b164b1b671b741612074bab6a797b461b460b491a4b671b74174bab6a7a974a67464b1b671b74174bab74174bab741612074ba605250b140b16571b74174bab073b741703174ba71ba70b4b754435175ba74baa5b4a1b481b3b652a5b154b1b251b051b731
private theorem box19941_24_gram332_checked : box19941_24_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram330_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram332_run (by decide +kernel)

def box19941_24_gram330 : Tree 12 := .split 1 0xa1b4 1 11 (83406183512805) box19941_24_gram331 box19941_24_gram332
private theorem box19941_24_gram330_checked : box19941_24_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram329_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram330_run box19941_24_gram330_left_eq box19941_24_gram330_right_eq box19941_24_gram331_checked box19941_24_gram332_checked

private def box19941_24_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram329_right.bind (run row19941Orientation.signs 9 0xba71b74174ba71bab74174bab74174baa1b4))).map Grid.toRows)
private def box19941_24_gram333_run0 : Option (Grid 12) := box19941_24_gram333_run0Rows.map Grid.ofRows
private theorem box19941_24_gram333_run0_eq : (box19941_24_gram329_right.bind (run row19941Orientation.signs 9 0xba71b74174ba71bab74174bab74174baa1b4)) = box19941_24_gram333_run0 := by decide +kernel

private theorem box19941_24_gram333_run : box19941_24_gram329_right.bind (run row19941Orientation.signs 9 0xba71b74174ba71bab74174bab74174baa1b4) = box19941_24_gram333_run0 :=
  box19941_24_gram333_run0_eq

def box19941_24_gram333 : Tree 12 := .close 9 0xba71b74174ba71bab74174bab74174baa1b4
private theorem box19941_24_gram333_checked : box19941_24_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram329_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram333_run (by decide +kernel)

def box19941_24_gram329 : Tree 12 := .split 1 0xb731 4 11 (94769787918475) box19941_24_gram330 box19941_24_gram333
private theorem box19941_24_gram329_checked : box19941_24_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram328_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram329_run box19941_24_gram329_left_eq box19941_24_gram329_right_eq box19941_24_gram330_checked box19941_24_gram333_checked

private def box19941_24_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram328_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1))).map Grid.toRows)
private def box19941_24_gram334_run0 : Option (Grid 12) := box19941_24_gram334_run0Rows.map Grid.ofRows
private theorem box19941_24_gram334_run0_eq : (box19941_24_gram328_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1)) = box19941_24_gram334_run0 := by decide +kernel

private theorem box19941_24_gram334_run : box19941_24_gram328_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1) = box19941_24_gram334_run0 :=
  box19941_24_gram334_run0_eq

def box19941_24_gram334 : Tree 12 := .close 6 0xb2312130321021b5b25353b1
private theorem box19941_24_gram334_checked : box19941_24_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram328_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram334_run (by decide +kernel)

def box19941_24_gram328 : Tree 12 := .split 1 0xb251 3 11 (-94769787918477) box19941_24_gram329 box19941_24_gram334
private theorem box19941_24_gram328_checked : box19941_24_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram327_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram328_run box19941_24_gram328_left_eq box19941_24_gram328_right_eq box19941_24_gram329_checked box19941_24_gram334_checked

private def box19941_24_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram327_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_24_gram335_run0 : Option (Grid 12) := box19941_24_gram335_run0Rows.map Grid.ofRows
private theorem box19941_24_gram335_run0_eq : (box19941_24_gram327_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_24_gram335_run0 := by decide +kernel

private theorem box19941_24_gram335_run : box19941_24_gram327_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_24_gram335_run0 :=
  box19941_24_gram335_run0_eq

private def box19941_24_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram335_run0 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram335_left : Option (Grid 12) := box19941_24_gram335_leftRows.map Grid.ofRows
private theorem box19941_24_gram335_left_eq : splitChild? row19941Orientation.signs box19941_24_gram335_run0 0 0 3 11 (-94769787918477) false = box19941_24_gram335_left := by decide +kernel

private def box19941_24_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram335_run0 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram335_right : Option (Grid 12) := box19941_24_gram335_rightRows.map Grid.ofRows
private theorem box19941_24_gram335_right_eq : splitChild? row19941Orientation.signs box19941_24_gram335_run0 0 0 3 11 (-94769787918477) true = box19941_24_gram335_right := by decide +kernel

private def box19941_24_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram335_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_24_gram336_run0 : Option (Grid 12) := box19941_24_gram336_run0Rows.map Grid.ofRows
private theorem box19941_24_gram336_run0_eq : (box19941_24_gram335_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_24_gram336_run0 := by decide +kernel

private theorem box19941_24_gram336_run : box19941_24_gram335_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_24_gram336_run0 :=
  box19941_24_gram336_run0_eq

private def box19941_24_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram336_run0 0 0 4 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram336_left : Option (Grid 12) := box19941_24_gram336_leftRows.map Grid.ofRows
private theorem box19941_24_gram336_left_eq : splitChild? row19941Orientation.signs box19941_24_gram336_run0 0 0 4 11 (94769787918475) false = box19941_24_gram336_left := by decide +kernel

private def box19941_24_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram336_run0 0 0 4 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram336_right : Option (Grid 12) := box19941_24_gram336_rightRows.map Grid.ofRows
private theorem box19941_24_gram336_right_eq : splitChild? row19941Orientation.signs box19941_24_gram336_run0 0 0 4 11 (94769787918475) true = box19941_24_gram336_right := by decide +kernel

private def box19941_24_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram336_left.bind (run row19941Orientation.signs 10 0x84b070b44031b0734351a2b5a9b4a5b470b454b1))).map Grid.toRows)
private def box19941_24_gram337_run0 : Option (Grid 12) := box19941_24_gram337_run0Rows.map Grid.ofRows
private theorem box19941_24_gram337_run0_eq : (box19941_24_gram336_left.bind (run row19941Orientation.signs 10 0x84b070b44031b0734351a2b5a9b4a5b470b454b1)) = box19941_24_gram337_run0 := by decide +kernel

private theorem box19941_24_gram337_run : box19941_24_gram336_left.bind (run row19941Orientation.signs 10 0x84b070b44031b0734351a2b5a9b4a5b470b454b1) = box19941_24_gram337_run0 :=
  box19941_24_gram337_run0_eq

private def box19941_24_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram337_run0 0 0 1 11 (106133392324145) false).map Grid.toRows)
private def box19941_24_gram337_left : Option (Grid 12) := box19941_24_gram337_leftRows.map Grid.ofRows
private theorem box19941_24_gram337_left_eq : splitChild? row19941Orientation.signs box19941_24_gram337_run0 0 0 1 11 (106133392324145) false = box19941_24_gram337_left := by decide +kernel

private def box19941_24_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram337_run0 0 0 1 11 (106133392324145) true).map Grid.toRows)
private def box19941_24_gram337_right : Option (Grid 12) := box19941_24_gram337_rightRows.map Grid.ofRows
private theorem box19941_24_gram337_right_eq : splitChild? row19941Orientation.signs box19941_24_gram337_run0 0 0 1 11 (106133392324145) true = box19941_24_gram337_right := by decide +kernel

private def box19941_24_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram337_left.bind (run row19941Orientation.signs 5 0x6052a5b1a1b450b1b051))).map Grid.toRows)
private def box19941_24_gram338_run0 : Option (Grid 12) := box19941_24_gram338_run0Rows.map Grid.ofRows
private theorem box19941_24_gram338_run0_eq : (box19941_24_gram337_left.bind (run row19941Orientation.signs 5 0x6052a5b1a1b450b1b051)) = box19941_24_gram338_run0 := by decide +kernel

private theorem box19941_24_gram338_run : box19941_24_gram337_left.bind (run row19941Orientation.signs 5 0x6052a5b1a1b450b1b051) = box19941_24_gram338_run0 :=
  box19941_24_gram338_run0_eq

private def box19941_24_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram338_run0 0 0 3 11 (-106133392324147) false).map Grid.toRows)
private def box19941_24_gram338_left : Option (Grid 12) := box19941_24_gram338_leftRows.map Grid.ofRows
private theorem box19941_24_gram338_left_eq : splitChild? row19941Orientation.signs box19941_24_gram338_run0 0 0 3 11 (-106133392324147) false = box19941_24_gram338_left := by decide +kernel

private def box19941_24_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram338_run0 0 0 3 11 (-106133392324147) true).map Grid.toRows)
private def box19941_24_gram338_right : Option (Grid 12) := box19941_24_gram338_rightRows.map Grid.ofRows
private theorem box19941_24_gram338_right_eq : splitChild? row19941Orientation.signs box19941_24_gram338_run0 0 0 3 11 (-106133392324147) true = box19941_24_gram338_right := by decide +kernel

private def box19941_24_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram338_left.bind (run row19941Orientation.signs 32 0xb031b3a7a365a653653263b0b630b6a760b3a6536052653263b150b1b6716180b6a786a7a8b387b381b38173b0738073a6536052653250b1b34163b8a3b787b370b3b07343b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram339_run0 : Option (Grid 12) := box19941_24_gram339_run0Rows.map Grid.ofRows
private theorem box19941_24_gram339_run0_eq : (box19941_24_gram338_left.bind (run row19941Orientation.signs 32 0xb031b3a7a365a653653263b0b630b6a760b3a6536052653263b150b1b6716180b6a786a7a8b387b381b38173b0738073a6536052653250b1b34163b8a3b787b370b3b07343b1b671b731b031)) = box19941_24_gram339_run0 := by decide +kernel

private def box19941_24_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram339_run0.bind (run row19941Orientation.signs 6 0xb031b3a7a365a653653263b0))).map Grid.toRows)
private def box19941_24_gram339_run32 : Option (Grid 12) := box19941_24_gram339_run32Rows.map Grid.ofRows
private theorem box19941_24_gram339_run32_eq : (box19941_24_gram339_run0.bind (run row19941Orientation.signs 6 0xb031b3a7a365a653653263b0)) = box19941_24_gram339_run32 := by decide +kernel

private theorem box19941_24_gram339_run : box19941_24_gram338_left.bind (run row19941Orientation.signs 38 0xb031b3a7a365a653653263b0b630b6a760b3a6536052653263b150b1b6716180b6a786a7a8b387b381b38173b0738073a6536052653250b1b34163b8a3b787b370b3b07343b1b671b731b031) = box19941_24_gram339_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xb031b3a7a365a653653263b0b630b6a760b3a6536052653263b150b1b6716180b6a786a7a8b387b381b38173b0738073a6536052653250b1b34163b8a3b787b370b3b07343b1b671b731b031 box19941_24_gram339_run0_eq (box19941_24_gram339_run32_eq)

def box19941_24_gram339 : Tree 12 := .close 38 0xb031b3a7a365a653653263b0b630b6a760b3a6536052653263b150b1b6716180b6a786a7a8b387b381b38173b0738073a6536052653250b1b34163b8a3b787b370b3b07343b1b671b731b031
private theorem box19941_24_gram339_checked : box19941_24_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram338_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram339_run (by decide +kernel)

private def box19941_24_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram338_right.bind (run row19941Orientation.signs 27 0x6532321021b5a653b25321306320321021b5b2532130321074ba21b575b4a354b2536052653250b1b73021306320321021b5b073b253))).map Grid.toRows)
private def box19941_24_gram340_run0 : Option (Grid 12) := box19941_24_gram340_run0Rows.map Grid.ofRows
private theorem box19941_24_gram340_run0_eq : (box19941_24_gram338_right.bind (run row19941Orientation.signs 27 0x6532321021b5a653b25321306320321021b5b2532130321074ba21b575b4a354b2536052653250b1b73021306320321021b5b073b253)) = box19941_24_gram340_run0 := by decide +kernel

private theorem box19941_24_gram340_run : box19941_24_gram338_right.bind (run row19941Orientation.signs 27 0x6532321021b5a653b25321306320321021b5b2532130321074ba21b575b4a354b2536052653250b1b73021306320321021b5b073b253) = box19941_24_gram340_run0 :=
  box19941_24_gram340_run0_eq

private def box19941_24_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram340_run0 0 0 4 11 (83406183512805) false).map Grid.toRows)
private def box19941_24_gram340_left : Option (Grid 12) := box19941_24_gram340_leftRows.map Grid.ofRows
private theorem box19941_24_gram340_left_eq : splitChild? row19941Orientation.signs box19941_24_gram340_run0 0 0 4 11 (83406183512805) false = box19941_24_gram340_left := by decide +kernel

private def box19941_24_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram340_run0 0 0 4 11 (83406183512805) true).map Grid.toRows)
private def box19941_24_gram340_right : Option (Grid 12) := box19941_24_gram340_rightRows.map Grid.ofRows
private theorem box19941_24_gram340_right_eq : splitChild? row19941Orientation.signs box19941_24_gram340_run0 0 0 4 11 (83406183512805) true = box19941_24_gram340_right := by decide +kernel

private def box19941_24_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram340_left.bind (run row19941Orientation.signs 32 0x61ba61a561b4b653a6536152653263b060b4b63264b1b671b74174bab6a7637575b4a65361526532b74174ba637575b4b74174bab74174bab741a34174bab75474ba71baa5b475b4a1b4b75454b1))).map Grid.toRows)
private def box19941_24_gram341_run0 : Option (Grid 12) := box19941_24_gram341_run0Rows.map Grid.ofRows
private theorem box19941_24_gram341_run0_eq : (box19941_24_gram340_left.bind (run row19941Orientation.signs 32 0x61ba61a561b4b653a6536152653263b060b4b63264b1b671b74174bab6a7637575b4a65361526532b74174ba637575b4b74174bab74174bab741a34174bab75474ba71baa5b475b4a1b4b75454b1)) = box19941_24_gram341_run0 := by decide +kernel

private def box19941_24_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram341_run0.bind (run row19941Orientation.signs 7 0x61ba61a561b4b653a65361526532))).map Grid.toRows)
private def box19941_24_gram341_run32 : Option (Grid 12) := box19941_24_gram341_run32Rows.map Grid.ofRows
private theorem box19941_24_gram341_run32_eq : (box19941_24_gram341_run0.bind (run row19941Orientation.signs 7 0x61ba61a561b4b653a65361526532)) = box19941_24_gram341_run32 := by decide +kernel

private theorem box19941_24_gram341_run : box19941_24_gram340_left.bind (run row19941Orientation.signs 39 0x61ba61a561b4b653a6536152653263b060b4b63264b1b671b74174bab6a7637575b4a65361526532b74174ba637575b4b74174bab74174bab741a34174bab75474ba71baa5b475b4a1b4b75454b1) = box19941_24_gram341_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x61ba61a561b4b653a6536152653263b060b4b63264b1b671b74174bab6a7637575b4a65361526532b74174ba637575b4b74174bab74174bab741a34174bab75474ba71baa5b475b4a1b4b75454b1 box19941_24_gram341_run0_eq (box19941_24_gram341_run32_eq)

def box19941_24_gram341 : Tree 12 := .close 39 0x61ba61a561b4b653a6536152653263b060b4b63264b1b671b74174bab6a7637575b4a65361526532b74174ba637575b4b74174bab74174bab741a34174bab75474ba71baa5b475b4a1b4b75454b1
private theorem box19941_24_gram341_checked : box19941_24_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram340_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram341_run (by decide +kernel)

private def box19941_24_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram340_right.bind (run row19941Orientation.signs 25 0x536263b0b630b6a765a7637575b460b4a653b63264b1b7a175a1b671b74174ba71bab6a7a375a5b475b4a1b454b140b1b741))).map Grid.toRows)
private def box19941_24_gram342_run0 : Option (Grid 12) := box19941_24_gram342_run0Rows.map Grid.ofRows
private theorem box19941_24_gram342_run0_eq : (box19941_24_gram340_right.bind (run row19941Orientation.signs 25 0x536263b0b630b6a765a7637575b460b4a653b63264b1b7a175a1b671b74174ba71bab6a7a375a5b475b4a1b454b140b1b741)) = box19941_24_gram342_run0 := by decide +kernel

private theorem box19941_24_gram342_run : box19941_24_gram340_right.bind (run row19941Orientation.signs 25 0x536263b0b630b6a765a7637575b460b4a653b63264b1b7a175a1b671b74174ba71bab6a7a375a5b475b4a1b454b140b1b741) = box19941_24_gram342_run0 :=
  box19941_24_gram342_run0_eq

def box19941_24_gram342 : Tree 12 := .close 25 0x536263b0b630b6a765a7637575b460b4a653b63264b1b7a175a1b671b74174ba71bab6a7a375a5b475b4a1b454b140b1b741
private theorem box19941_24_gram342_checked : box19941_24_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram340_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram342_run (by decide +kernel)

def box19941_24_gram340 : Tree 12 := .split 27 0x6532321021b5a653b25321306320321021b5b2532130321074ba21b575b4a354b2536052653250b1b73021306320321021b5b073b253 4 11 (83406183512805) box19941_24_gram341 box19941_24_gram342
private theorem box19941_24_gram340_checked : box19941_24_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram338_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram340_run box19941_24_gram340_left_eq box19941_24_gram340_right_eq box19941_24_gram341_checked box19941_24_gram342_checked

def box19941_24_gram338 : Tree 12 := .split 5 0x6052a5b1a1b450b1b051 3 11 (-106133392324147) box19941_24_gram339 box19941_24_gram340
private theorem box19941_24_gram338_checked : box19941_24_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram337_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram338_run box19941_24_gram338_left_eq box19941_24_gram338_right_eq box19941_24_gram339_checked box19941_24_gram340_checked

private def box19941_24_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram337_right.bind (run row19941Orientation.signs 32 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052b632653264b163b192b150b197819081b631b0319031403161803210b6a786a7937575b4b974a97495749174a8b387b381b371b370b361838073a653b25360526532a5b1a3b153b143b150b197816381a051b341b03121306120321074baa1b495a4918487b381b370b361532153605254b153b143b150b1b051b341b731b031))).map Grid.toRows)
private def box19941_24_gram343_run0 : Option (Grid 12) := box19941_24_gram343_run0Rows.map Grid.ofRows
private theorem box19941_24_gram343_run0_eq : (box19941_24_gram337_right.bind (run row19941Orientation.signs 32 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052b632653264b163b192b150b197819081b631b0319031403161803210b6a786a7937575b4b974a97495749174a8b387b381b371b370b361838073a653b25360526532a5b1a3b153b143b150b197816381a051b341b03121306120321074baa1b495a4918487b381b370b361532153605254b153b143b150b1b051b341b731b031)) = box19941_24_gram343_run0 := by decide +kernel

private def box19941_24_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram343_run0.bind (run row19941Orientation.signs 32 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052b632653264b163b192b150b197819081b631b0319031403161803210b6a786a7937575b4b974a97495749174a8b387b381b371b370b361838073a653b2536052))).map Grid.toRows)
private def box19941_24_gram343_run32 : Option (Grid 12) := box19941_24_gram343_run32Rows.map Grid.ofRows
private theorem box19941_24_gram343_run32_eq : (box19941_24_gram343_run0.bind (run row19941Orientation.signs 32 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052b632653264b163b192b150b197819081b631b0319031403161803210b6a786a7937575b4b974a97495749174a8b387b381b371b370b361838073a653b2536052)) = box19941_24_gram343_run32 := by decide +kernel

private def box19941_24_gram343_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram343_run32.bind (run row19941Orientation.signs 21 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052))).map Grid.toRows)
private def box19941_24_gram343_run64 : Option (Grid 12) := box19941_24_gram343_run64Rows.map Grid.ofRows
private theorem box19941_24_gram343_run64_eq : (box19941_24_gram343_run32.bind (run row19941Orientation.signs 21 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052)) = box19941_24_gram343_run64 := by decide +kernel

private theorem box19941_24_gram343_run : box19941_24_gram337_right.bind (run row19941Orientation.signs 85 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052b632653264b163b192b150b197819081b631b0319031403161803210b6a786a7937575b4b974a97495749174a8b387b381b371b370b361838073a653b25360526532a5b1a3b153b143b150b197816381a051b341b03121306120321074baa1b495a4918487b381b370b361532153605254b153b143b150b1b051b341b731b031) = box19941_24_gram343_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052b632653264b163b192b150b197819081b631b0319031403161803210b6a786a7937575b4b974a97495749174a8b387b381b371b370b361838073a653b25360526532a5b1a3b153b143b150b197816381a051b341b03121306120321074baa1b495a4918487b381b370b361532153605254b153b143b150b1b051b341b731b031 box19941_24_gram343_run0_eq (run_from_eq row19941Orientation.signs 32 21 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052b632653264b163b192b150b197819081b631b0319031403161803210b6a786a7937575b4b974a97495749174a8b387b381b371b370b361838073a653b2536052 box19941_24_gram343_run32_eq (box19941_24_gram343_run64_eq))

def box19941_24_gram343 : Tree 12 := .close 85 0xb6a3b653a36253626532a3b063b03210a2962196a096a076a67561b460b491749074a2b3b653a6536052b632653264b163b192b150b197819081b631b0319031403161803210b6a786a7937575b4b974a97495749174a8b387b381b371b370b361838073a653b25360526532a5b1a3b153b143b150b197816381a051b341b03121306120321074baa1b495a4918487b381b370b361532153605254b153b143b150b1b051b341b731b031
private theorem box19941_24_gram343_checked : box19941_24_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram337_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram343_run (by decide +kernel)

def box19941_24_gram337 : Tree 12 := .split 10 0x84b070b44031b0734351a2b5a9b4a5b470b454b1 1 11 (106133392324145) box19941_24_gram338 box19941_24_gram343
private theorem box19941_24_gram337_checked : box19941_24_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram336_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram337_run box19941_24_gram337_left_eq box19941_24_gram337_right_eq box19941_24_gram338_checked box19941_24_gram343_checked

private def box19941_24_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram336_right.bind (run row19941Orientation.signs 32 0x219661b49174619291626152653264b1b691639197619261932121306120321074ba93b864a7219661b460b491746152653264b192b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a67491746152653264b1b671b74174ba63b8b6a797b491a4a974a674b671b74174bab073b74174ba71baa1b470b4))).map Grid.toRows)
private def box19941_24_gram344_run0 : Option (Grid 12) := box19941_24_gram344_run0Rows.map Grid.ofRows
private theorem box19941_24_gram344_run0_eq : (box19941_24_gram336_right.bind (run row19941Orientation.signs 32 0x219661b49174619291626152653264b1b691639197619261932121306120321074ba93b864a7219661b460b491746152653264b192b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a67491746152653264b1b671b74174ba63b8b6a797b491a4a974a674b671b74174bab073b74174ba71baa1b470b4)) = box19941_24_gram344_run0 := by decide +kernel

private def box19941_24_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram344_run0.bind (run row19941Orientation.signs 32 0x219661b49174619291626152653264b1b691639197619261932121306120321074ba93b864a7219661b460b491746152653264b192b1b6919761b74174ba63b8b6a764a761b4b974a674917461526532))).map Grid.toRows)
private def box19941_24_gram344_run32 : Option (Grid 12) := box19941_24_gram344_run32Rows.map Grid.ofRows
private theorem box19941_24_gram344_run32_eq : (box19941_24_gram344_run0.bind (run row19941Orientation.signs 32 0x219661b49174619291626152653264b1b691639197619261932121306120321074ba93b864a7219661b460b491746152653264b192b1b6919761b74174ba63b8b6a764a761b4b974a674917461526532)) = box19941_24_gram344_run32 := by decide +kernel

private def box19941_24_gram344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram344_run32.bind (run row19941Orientation.signs 8 0x219661b49174619291626152653264b1))).map Grid.toRows)
private def box19941_24_gram344_run64 : Option (Grid 12) := box19941_24_gram344_run64Rows.map Grid.ofRows
private theorem box19941_24_gram344_run64_eq : (box19941_24_gram344_run32.bind (run row19941Orientation.signs 8 0x219661b49174619291626152653264b1)) = box19941_24_gram344_run64 := by decide +kernel

private theorem box19941_24_gram344_run : box19941_24_gram336_right.bind (run row19941Orientation.signs 72 0x219661b49174619291626152653264b1b691639197619261932121306120321074ba93b864a7219661b460b491746152653264b192b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a67491746152653264b1b671b74174ba63b8b6a797b491a4a974a674b671b74174bab073b74174ba71baa1b470b4) = box19941_24_gram344_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x219661b49174619291626152653264b1b691639197619261932121306120321074ba93b864a7219661b460b491746152653264b192b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a67491746152653264b1b671b74174ba63b8b6a797b491a4a974a674b671b74174bab073b74174ba71baa1b470b4 box19941_24_gram344_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x219661b49174619291626152653264b1b691639197619261932121306120321074ba93b864a7219661b460b491746152653264b192b1b6919761b74174ba63b8b6a764a761b4b974a674917461526532 box19941_24_gram344_run32_eq (box19941_24_gram344_run64_eq))

def box19941_24_gram344 : Tree 12 := .close 72 0x219661b49174619291626152653264b1b691639197619261932121306120321074ba93b864a7219661b460b491746152653264b192b1b6919761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974a67491746152653264b1b671b74174ba63b8b6a797b491a4a974a674b671b74174bab073b74174ba71baa1b470b4
private theorem box19941_24_gram344_checked : box19941_24_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram336_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram344_run (by decide +kernel)

def box19941_24_gram336 : Tree 12 := .split 2 0x74bab731 4 11 (94769787918475) box19941_24_gram337 box19941_24_gram344
private theorem box19941_24_gram336_checked : box19941_24_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram335_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram336_run box19941_24_gram336_left_eq box19941_24_gram336_right_eq box19941_24_gram337_checked box19941_24_gram344_checked

private def box19941_24_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram335_right.bind (run row19941Orientation.signs 32 0x5362532121303210637521535362653275312130632032102153536260522130321021b5b253536250212130321021b5b2535362321021b5b25353622130321021b5b2535362653221306320321021b5b2532130321021b5b2532130321021b5b253))).map Grid.toRows)
private def box19941_24_gram345_run0 : Option (Grid 12) := box19941_24_gram345_run0Rows.map Grid.ofRows
private theorem box19941_24_gram345_run0_eq : (box19941_24_gram335_right.bind (run row19941Orientation.signs 32 0x5362532121303210637521535362653275312130632032102153536260522130321021b5b253536250212130321021b5b2535362321021b5b25353622130321021b5b2535362653221306320321021b5b2532130321021b5b2532130321021b5b253)) = box19941_24_gram345_run0 := by decide +kernel

private def box19941_24_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram345_run0.bind (run row19941Orientation.signs 17 0x53625321213032106375215353626532753121306320321021535362605221303210))).map Grid.toRows)
private def box19941_24_gram345_run32 : Option (Grid 12) := box19941_24_gram345_run32Rows.map Grid.ofRows
private theorem box19941_24_gram345_run32_eq : (box19941_24_gram345_run0.bind (run row19941Orientation.signs 17 0x53625321213032106375215353626532753121306320321021535362605221303210)) = box19941_24_gram345_run32 := by decide +kernel

private theorem box19941_24_gram345_run : box19941_24_gram335_right.bind (run row19941Orientation.signs 49 0x5362532121303210637521535362653275312130632032102153536260522130321021b5b253536250212130321021b5b2535362321021b5b25353622130321021b5b2535362653221306320321021b5b2532130321021b5b2532130321021b5b253) = box19941_24_gram345_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x5362532121303210637521535362653275312130632032102153536260522130321021b5b253536250212130321021b5b2535362321021b5b25353622130321021b5b2535362653221306320321021b5b2532130321021b5b2532130321021b5b253 box19941_24_gram345_run0_eq (box19941_24_gram345_run32_eq)

def box19941_24_gram345 : Tree 12 := .close 49 0x5362532121303210637521535362653275312130632032102153536260522130321021b5b253536250212130321021b5b2535362321021b5b25353622130321021b5b2535362653221306320321021b5b2532130321021b5b2532130321021b5b253
private theorem box19941_24_gram345_checked : box19941_24_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram335_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram345_run (by decide +kernel)

def box19941_24_gram335 : Tree 12 := .split 2 0xb251b051 3 11 (-94769787918477) box19941_24_gram336 box19941_24_gram345
private theorem box19941_24_gram335_checked : box19941_24_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram327_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram335_run box19941_24_gram335_left_eq box19941_24_gram335_right_eq box19941_24_gram336_checked box19941_24_gram345_checked

def box19941_24_gram327 : Tree 12 := .split 0 0x0 1 11 (94769787918475) box19941_24_gram328 box19941_24_gram335
theorem box19941_24_gram327_checked : box19941_24_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram267_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram327_run box19941_24_gram327_left_eq box19941_24_gram327_right_eq box19941_24_gram328_checked box19941_24_gram335_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
