module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram379_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_29_gram380_run0 : Option (Grid 12) := box19941_29_gram380_run0Rows.map Grid.ofRows
private theorem box19941_29_gram380_run0_eq : (box19941_29_gram379_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_29_gram380_run0 := by decide +kernel

private theorem box19941_29_gram380_run : box19941_29_gram379_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_29_gram380_run0 :=
  box19941_29_gram380_run0_eq

private def box19941_29_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram380_run0 0 0 4 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram380_left : Option (Grid 12) := box19941_29_gram380_leftRows.map Grid.ofRows
private theorem box19941_29_gram380_left_eq : splitChild? row19941Orientation.signs box19941_29_gram380_run0 0 0 4 11 (96827986068339) false = box19941_29_gram380_left := by decide +kernel

private def box19941_29_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram380_run0 0 0 4 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram380_right : Option (Grid 12) := box19941_29_gram380_rightRows.map Grid.ofRows
private theorem box19941_29_gram380_right_eq : splitChild? row19941Orientation.signs box19941_29_gram380_run0 0 0 4 11 (96827986068339) true = box19941_29_gram380_right := by decide +kernel

private theorem box19941_29_gram381_run : box19941_29_gram380_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram380_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram380_left

private def box19941_29_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram380_left 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram381_left : Option (Grid 12) := box19941_29_gram381_leftRows.map Grid.ofRows
private theorem box19941_29_gram381_left_eq : splitChild? row19941Orientation.signs box19941_29_gram380_left 0 0 3 11 (-96827986068340) false = box19941_29_gram381_left := by decide +kernel

private def box19941_29_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram380_left 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram381_right : Option (Grid 12) := box19941_29_gram381_rightRows.map Grid.ofRows
private theorem box19941_29_gram381_right_eq : splitChild? row19941Orientation.signs box19941_29_gram380_left 0 0 3 11 (-96827986068340) true = box19941_29_gram381_right := by decide +kernel

private theorem box19941_29_gram382_run : box19941_29_gram381_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram381_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram381_left

private def box19941_29_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram381_left 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram382_left : Option (Grid 12) := box19941_29_gram382_leftRows.map Grid.ofRows
private theorem box19941_29_gram382_left_eq : splitChild? row19941Orientation.signs box19941_29_gram381_left 0 0 1 11 (85577842500922) false = box19941_29_gram382_left := by decide +kernel

private def box19941_29_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram381_left 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram382_right : Option (Grid 12) := box19941_29_gram382_rightRows.map Grid.ofRows
private theorem box19941_29_gram382_right_eq : splitChild? row19941Orientation.signs box19941_29_gram381_left 0 0 1 11 (85577842500922) true = box19941_29_gram382_right := by decide +kernel

private def box19941_29_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram382_left.bind (run row19941Orientation.signs 6 0x70b475baa5b174baa1b4b731))).map Grid.toRows)
private def box19941_29_gram383_run0 : Option (Grid 12) := box19941_29_gram383_run0Rows.map Grid.ofRows
private theorem box19941_29_gram383_run0_eq : (box19941_29_gram382_left.bind (run row19941Orientation.signs 6 0x70b475baa5b174baa1b4b731)) = box19941_29_gram383_run0 := by decide +kernel

private theorem box19941_29_gram383_run : box19941_29_gram382_left.bind (run row19941Orientation.signs 6 0x70b475baa5b174baa1b4b731) = box19941_29_gram383_run0 :=
  box19941_29_gram383_run0_eq

private def box19941_29_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram383_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
private def box19941_29_gram383_left : Option (Grid 12) := box19941_29_gram383_leftRows.map Grid.ofRows
private theorem box19941_29_gram383_left_eq : splitChild? row19941Orientation.signs box19941_29_gram383_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram383_left := by decide +kernel

private def box19941_29_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram383_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
private def box19941_29_gram383_right : Option (Grid 12) := box19941_29_gram383_rightRows.map Grid.ofRows
private theorem box19941_29_gram383_right_eq : splitChild? row19941Orientation.signs box19941_29_gram383_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram383_right := by decide +kernel

private def box19941_29_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram383_left.bind (run row19941Orientation.signs 32 0xa940a910a096a0766094a67491749074a9649062a97164909740609491749074906264b192b1908197619041612074bab26561b460b49174b671b74174bab6a797b491a4b974a974a674b74174ba64b1b7a1b74174bab671b74174baa051b741612074ba6052653250b140b16571b74174ba63b86175b073b671b741703174ba71ba70b481b3b073b731))).map Grid.toRows)
private def box19941_29_gram384_run0 : Option (Grid 12) := box19941_29_gram384_run0Rows.map Grid.ofRows
private theorem box19941_29_gram384_run0_eq : (box19941_29_gram383_left.bind (run row19941Orientation.signs 32 0xa940a910a096a0766094a67491749074a9649062a97164909740609491749074906264b192b1908197619041612074bab26561b460b49174b671b74174bab6a797b491a4b974a974a674b74174ba64b1b7a1b74174bab671b74174baa051b741612074ba6052653250b140b16571b74174ba63b86175b073b671b741703174ba71ba70b481b3b073b731)) = box19941_29_gram384_run0 := by decide +kernel

private def box19941_29_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram384_run0.bind (run row19941Orientation.signs 32 0xa940a910a096a0766094a67491749074a9649062a97164909740609491749074906264b192b1908197619041612074bab26561b460b49174b671b74174bab6a797b491a4b974a974a674))).map Grid.toRows)
private def box19941_29_gram384_run32 : Option (Grid 12) := box19941_29_gram384_run32Rows.map Grid.ofRows
private theorem box19941_29_gram384_run32_eq : (box19941_29_gram384_run0.bind (run row19941Orientation.signs 32 0xa940a910a096a0766094a67491749074a9649062a97164909740609491749074906264b192b1908197619041612074bab26561b460b49174b671b74174bab6a797b491a4b974a974a674)) = box19941_29_gram384_run32 := by decide +kernel

private def box19941_29_gram384_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram384_run32.bind (run row19941Orientation.signs 5 0xa940a910a096a0766094))).map Grid.toRows)
private def box19941_29_gram384_run64 : Option (Grid 12) := box19941_29_gram384_run64Rows.map Grid.ofRows
private theorem box19941_29_gram384_run64_eq : (box19941_29_gram384_run32.bind (run row19941Orientation.signs 5 0xa940a910a096a0766094)) = box19941_29_gram384_run64 := by decide +kernel

private theorem box19941_29_gram384_run : box19941_29_gram383_left.bind (run row19941Orientation.signs 69 0xa940a910a096a0766094a67491749074a9649062a97164909740609491749074906264b192b1908197619041612074bab26561b460b49174b671b74174bab6a797b491a4b974a974a674b74174ba64b1b7a1b74174bab671b74174baa051b741612074ba6052653250b140b16571b74174ba63b86175b073b671b741703174ba71ba70b481b3b073b731) = box19941_29_gram384_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0xa940a910a096a0766094a67491749074a9649062a97164909740609491749074906264b192b1908197619041612074bab26561b460b49174b671b74174bab6a797b491a4b974a974a674b74174ba64b1b7a1b74174bab671b74174baa051b741612074ba6052653250b140b16571b74174ba63b86175b073b671b741703174ba71ba70b481b3b073b731 box19941_29_gram384_run0_eq (run_from_eq row19941Orientation.signs 32 5 0xa940a910a096a0766094a67491749074a9649062a97164909740609491749074906264b192b1908197619041612074bab26561b460b49174b671b74174bab6a797b491a4b974a974a674 box19941_29_gram384_run32_eq (box19941_29_gram384_run64_eq))

def box19941_29_gram384 : Tree 12 := .close 69 0xa940a910a096a0766094a67491749074a9649062a97164909740609491749074906264b192b1908197619041612074bab26561b460b49174b671b74174bab6a797b491a4b974a974a674b74174ba64b1b7a1b74174bab671b74174baa051b741612074ba6052653250b140b16571b74174ba63b86175b073b671b741703174ba71ba70b481b3b073b731
private theorem box19941_29_gram384_checked : box19941_29_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram383_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram384_run (by decide +kernel)

private theorem box19941_29_gram385_run : box19941_29_gram383_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram383_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram383_right

private def box19941_29_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram383_right 0 0 4 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram385_left : Option (Grid 12) := box19941_29_gram385_leftRows.map Grid.ofRows
private theorem box19941_29_gram385_left_eq : splitChild? row19941Orientation.signs box19941_29_gram383_right 0 0 4 11 (85577842500922) false = box19941_29_gram385_left := by decide +kernel

private def box19941_29_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram383_right 0 0 4 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram385_right : Option (Grid 12) := box19941_29_gram385_rightRows.map Grid.ofRows
private theorem box19941_29_gram385_right_eq : splitChild? row19941Orientation.signs box19941_29_gram383_right 0 0 4 11 (85577842500922) true = box19941_29_gram385_right := by decide +kernel

private def box19941_29_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram385_left.bind (run row19941Orientation.signs 22 0xb153536253b132506520b310531050b4b05454b343b140b1b03143bab073a3b1703171baa1b470b4b75454b1))).map Grid.toRows)
private def box19941_29_gram386_run0 : Option (Grid 12) := box19941_29_gram386_run0Rows.map Grid.ofRows
private theorem box19941_29_gram386_run0_eq : (box19941_29_gram385_left.bind (run row19941Orientation.signs 22 0xb153536253b132506520b310531050b4b05454b343b140b1b03143bab073a3b1703171baa1b470b4b75454b1)) = box19941_29_gram386_run0 := by decide +kernel

private theorem box19941_29_gram386_run : box19941_29_gram385_left.bind (run row19941Orientation.signs 22 0xb153536253b132506520b310531050b4b05454b343b140b1b03143bab073a3b1703171baa1b470b4b75454b1) = box19941_29_gram386_run0 :=
  box19941_29_gram386_run0_eq

def box19941_29_gram386 : Tree 12 := .close 22 0xb153536253b132506520b310531050b4b05454b343b140b1b03143bab073a3b1703171baa1b470b4b75454b1
private theorem box19941_29_gram386_checked : box19941_29_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram385_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram386_run (by decide +kernel)

private def box19941_29_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram385_right.bind (run row19941Orientation.signs 9 0xb1a771b3b7a1b74174ba71baa1b4b75454b1))).map Grid.toRows)
private def box19941_29_gram387_run0 : Option (Grid 12) := box19941_29_gram387_run0Rows.map Grid.ofRows
private theorem box19941_29_gram387_run0_eq : (box19941_29_gram385_right.bind (run row19941Orientation.signs 9 0xb1a771b3b7a1b74174ba71baa1b4b75454b1)) = box19941_29_gram387_run0 := by decide +kernel

private theorem box19941_29_gram387_run : box19941_29_gram385_right.bind (run row19941Orientation.signs 9 0xb1a771b3b7a1b74174ba71baa1b4b75454b1) = box19941_29_gram387_run0 :=
  box19941_29_gram387_run0_eq

def box19941_29_gram387 : Tree 12 := .close 9 0xb1a771b3b7a1b74174ba71baa1b4b75454b1
private theorem box19941_29_gram387_checked : box19941_29_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram385_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram387_run (by decide +kernel)

def box19941_29_gram385 : Tree 12 := .split 0 0x0 4 11 (85577842500922) box19941_29_gram386 box19941_29_gram387
private theorem box19941_29_gram385_checked : box19941_29_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram383_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram385_run box19941_29_gram385_left_eq box19941_29_gram385_right_eq box19941_29_gram386_checked box19941_29_gram387_checked

def box19941_29_gram383 : Tree 12 := .split 6 0x70b475baa5b174baa1b4b731 3 11 (-108078129635757) box19941_29_gram384 box19941_29_gram385
private theorem box19941_29_gram383_checked : box19941_29_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram382_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram383_run box19941_29_gram383_left_eq box19941_29_gram383_right_eq box19941_29_gram384_checked box19941_29_gram385_checked

private def box19941_29_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram382_right.bind (run row19941Orientation.signs 14 0x65717031617570b4435175ba74ba71baa5b4a1b454b1b251b051b731))).map Grid.toRows)
private def box19941_29_gram388_run0 : Option (Grid 12) := box19941_29_gram388_run0Rows.map Grid.ofRows
private theorem box19941_29_gram388_run0_eq : (box19941_29_gram382_right.bind (run row19941Orientation.signs 14 0x65717031617570b4435175ba74ba71baa5b4a1b454b1b251b051b731)) = box19941_29_gram388_run0 := by decide +kernel

private theorem box19941_29_gram388_run : box19941_29_gram382_right.bind (run row19941Orientation.signs 14 0x65717031617570b4435175ba74ba71baa5b4a1b454b1b251b051b731) = box19941_29_gram388_run0 :=
  box19941_29_gram388_run0_eq

private def box19941_29_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram388_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
private def box19941_29_gram388_left : Option (Grid 12) := box19941_29_gram388_leftRows.map Grid.ofRows
private theorem box19941_29_gram388_left_eq : splitChild? row19941Orientation.signs box19941_29_gram388_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram388_left := by decide +kernel

private def box19941_29_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram388_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
private def box19941_29_gram388_right : Option (Grid 12) := box19941_29_gram388_rightRows.map Grid.ofRows
private theorem box19941_29_gram388_right_eq : splitChild? row19941Orientation.signs box19941_29_gram388_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram388_right := by decide +kernel

private def box19941_29_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram388_left.bind (run row19941Orientation.signs 32 0x74bab6a791a4a974a67487b3b671b74164b074bab671b74174bab6a7b74174bab74174baa674b74174bab74174bab74174bab74174bab74174bab741612074ba81736052653264b150b140b1b74174ba63b887b381b3b073b671b731))).map Grid.toRows)
private def box19941_29_gram389_run0 : Option (Grid 12) := box19941_29_gram389_run0Rows.map Grid.ofRows
private theorem box19941_29_gram389_run0_eq : (box19941_29_gram388_left.bind (run row19941Orientation.signs 32 0x74bab6a791a4a974a67487b3b671b74164b074bab671b74174bab6a7b74174bab74174baa674b74174bab74174bab74174bab74174bab74174bab741612074ba81736052653264b150b140b1b74174ba63b887b381b3b073b671b731)) = box19941_29_gram389_run0 := by decide +kernel

private def box19941_29_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram389_run0.bind (run row19941Orientation.signs 14 0x74bab6a791a4a974a67487b3b671b74164b074bab671b74174bab6a7))).map Grid.toRows)
private def box19941_29_gram389_run32 : Option (Grid 12) := box19941_29_gram389_run32Rows.map Grid.ofRows
private theorem box19941_29_gram389_run32_eq : (box19941_29_gram389_run0.bind (run row19941Orientation.signs 14 0x74bab6a791a4a974a67487b3b671b74164b074bab671b74174bab6a7)) = box19941_29_gram389_run32 := by decide +kernel

private theorem box19941_29_gram389_run : box19941_29_gram388_left.bind (run row19941Orientation.signs 46 0x74bab6a791a4a974a67487b3b671b74164b074bab671b74174bab6a7b74174bab74174baa674b74174bab74174bab74174bab74174bab74174bab741612074ba81736052653264b150b140b1b74174ba63b887b381b3b073b671b731) = box19941_29_gram389_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x74bab6a791a4a974a67487b3b671b74164b074bab671b74174bab6a7b74174bab74174baa674b74174bab74174bab74174bab74174bab74174bab741612074ba81736052653264b150b140b1b74174ba63b887b381b3b073b671b731 box19941_29_gram389_run0_eq (box19941_29_gram389_run32_eq)

private def box19941_29_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram389_run32 0 0 4 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram389_left : Option (Grid 12) := box19941_29_gram389_leftRows.map Grid.ofRows
private theorem box19941_29_gram389_left_eq : splitChild? row19941Orientation.signs box19941_29_gram389_run32 0 0 4 11 (85577842500922) false = box19941_29_gram389_left := by decide +kernel

private def box19941_29_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram389_run32 0 0 4 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram389_right : Option (Grid 12) := box19941_29_gram389_rightRows.map Grid.ofRows
private theorem box19941_29_gram389_right_eq : splitChild? row19941Orientation.signs box19941_29_gram389_run32 0 0 4 11 (85577842500922) true = box19941_29_gram389_right := by decide +kernel

private def box19941_29_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram389_left.bind (run row19941Orientation.signs 32 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b380739062653292b18691b6719761b741b9806180637074bab26561b460b4917487b380739062653264b192b186919081b6719761b741612074ba63b8b6a786a7b26561b460b4b974a674917487b38173653264b1b7a19781b671b74190417031612074ba71ba63b8b6a7a1b461b460b4a674917487b340b19781b671b74164b0))).map Grid.toRows)
private def box19941_29_gram390_run0 : Option (Grid 12) := box19941_29_gram390_run0Rows.map Grid.ofRows
private theorem box19941_29_gram390_run0_eq : (box19941_29_gram389_left.bind (run row19941Orientation.signs 32 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b380739062653292b18691b6719761b741b9806180637074bab26561b460b4917487b380739062653264b192b186919081b6719761b741612074ba63b8b6a786a7b26561b460b4b974a674917487b38173653264b1b7a19781b671b74190417031612074ba71ba63b8b6a7a1b461b460b4a674917487b340b19781b671b74164b0)) = box19941_29_gram390_run0 := by decide +kernel

private def box19941_29_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram390_run0.bind (run row19941Orientation.signs 32 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b380739062653292b18691b6719761b741b9806180637074bab26561b460b4917487b380739062653264b192b186919081b6719761b741612074ba63b8b6a786a7))).map Grid.toRows)
private def box19941_29_gram390_run32 : Option (Grid 12) := box19941_29_gram390_run32Rows.map Grid.ofRows
private theorem box19941_29_gram390_run32_eq : (box19941_29_gram390_run0.bind (run row19941Orientation.signs 32 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b380739062653292b18691b6719761b741b9806180637074bab26561b460b4917487b380739062653264b192b186919081b6719761b741612074ba63b8b6a786a7)) = box19941_29_gram390_run32 := by decide +kernel

private def box19941_29_gram390_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram390_run32.bind (run row19941Orientation.signs 32 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b3))).map Grid.toRows)
private def box19941_29_gram390_run64 : Option (Grid 12) := box19941_29_gram390_run64Rows.map Grid.ofRows
private theorem box19941_29_gram390_run64_eq : (box19941_29_gram390_run32.bind (run row19941Orientation.signs 32 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b3)) = box19941_29_gram390_run64 := by decide +kernel

private def box19941_29_gram390_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram390_run64.bind (run row19941Orientation.signs 32 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b9809180))).map Grid.toRows)
private def box19941_29_gram390_run96 : Option (Grid 12) := box19941_29_gram390_run96Rows.map Grid.ofRows
private theorem box19941_29_gram390_run96_eq : (box19941_29_gram390_run64.bind (run row19941Orientation.signs 32 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b9809180)) = box19941_29_gram390_run96 := by decide +kernel

private def box19941_29_gram390_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram390_run96.bind (run row19941Orientation.signs 1 0x9642))).map Grid.toRows)
private def box19941_29_gram390_run128 : Option (Grid 12) := box19941_29_gram390_run128Rows.map Grid.ofRows
private theorem box19941_29_gram390_run128_eq : (box19941_29_gram390_run96.bind (run row19941Orientation.signs 1 0x9642)) = box19941_29_gram390_run128 := by decide +kernel

private theorem box19941_29_gram390_run : box19941_29_gram389_left.bind (run row19941Orientation.signs 129 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b380739062653292b18691b6719761b741b9806180637074bab26561b460b4917487b380739062653264b192b186919081b6719761b741612074ba63b8b6a786a7b26561b460b4b974a674917487b38173653264b1b7a19781b671b74190417031612074ba71ba63b8b6a7a1b461b460b4a674917487b340b19781b671b74164b0) = box19941_29_gram390_run128 :=
  run_from_eq row19941Orientation.signs 32 97 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b380739062653292b18691b6719761b741b9806180637074bab26561b460b4917487b380739062653264b192b186919081b6719761b741612074ba63b8b6a786a7b26561b460b4b974a674917487b38173653264b1b7a19781b671b74190417031612074ba71ba63b8b6a7a1b461b460b4a674917487b340b19781b671b74164b0 box19941_29_gram390_run0_eq (run_from_eq row19941Orientation.signs 32 65 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b380739062653292b18691b6719761b741b9806180637074bab26561b460b4917487b380739062653264b192b186919081b6719761b741612074ba63b8b6a786a7 box19941_29_gram390_run32_eq (run_from_eq row19941Orientation.signs 32 33 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b3 box19941_29_gram390_run64_eq (run_from_eq row19941Orientation.signs 32 1 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b9809180 box19941_29_gram390_run96_eq (box19941_29_gram390_run128_eq))))

def box19941_29_gram390 : Tree 12 := .close 129 0x964242b1b2919261b251b9809180b940213061203210649740974296219661b460b470949174807390626152653292b140b1b691b09163b0749064908190b98091806180637097402130321074bab6a76497b265709460949174907487b380739062653292b1b6918691b741b98061806370974074bab26561b460949174907487b380739062653292b18691b6719761b741b9806180637074bab26561b460b4917487b380739062653264b192b186919081b6719761b741612074ba63b8b6a786a7b26561b460b4b974a674917487b38173653264b1b7a19781b671b74190417031612074ba71ba63b8b6a7a1b461b460b4a674917487b340b19781b671b74164b0
private theorem box19941_29_gram390_checked : box19941_29_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram389_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram390_run (by decide +kernel)

private def box19941_29_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram389_right.bind (run row19941Orientation.signs 32 0x61b9b6a761a7a67575b4b974917465329761b741754163b06370612074bab6a761b460b4a674917464b1b7a1b671b7417031612074ba71bab6a7a5b4a1b460b4a67464b154b140b19781b671b741))).map Grid.toRows)
private def box19941_29_gram391_run0 : Option (Grid 12) := box19941_29_gram391_run0Rows.map Grid.ofRows
private theorem box19941_29_gram391_run0_eq : (box19941_29_gram389_right.bind (run row19941Orientation.signs 32 0x61b9b6a761a7a67575b4b974917465329761b741754163b06370612074bab6a761b460b4a674917464b1b7a1b671b7417031612074ba71bab6a7a5b4a1b460b4a67464b154b140b19781b671b741)) = box19941_29_gram391_run0 := by decide +kernel

private def box19941_29_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram391_run0.bind (run row19941Orientation.signs 7 0x61b9b6a761a7a67575b4b9749174))).map Grid.toRows)
private def box19941_29_gram391_run32 : Option (Grid 12) := box19941_29_gram391_run32Rows.map Grid.ofRows
private theorem box19941_29_gram391_run32_eq : (box19941_29_gram391_run0.bind (run row19941Orientation.signs 7 0x61b9b6a761a7a67575b4b9749174)) = box19941_29_gram391_run32 := by decide +kernel

private theorem box19941_29_gram391_run : box19941_29_gram389_right.bind (run row19941Orientation.signs 39 0x61b9b6a761a7a67575b4b974917465329761b741754163b06370612074bab6a761b460b4a674917464b1b7a1b671b7417031612074ba71bab6a7a5b4a1b460b4a67464b154b140b19781b671b741) = box19941_29_gram391_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x61b9b6a761a7a67575b4b974917465329761b741754163b06370612074bab6a761b460b4a674917464b1b7a1b671b7417031612074ba71bab6a7a5b4a1b460b4a67464b154b140b19781b671b741 box19941_29_gram391_run0_eq (box19941_29_gram391_run32_eq)

def box19941_29_gram391 : Tree 12 := .close 39 0x61b9b6a761a7a67575b4b974917465329761b741754163b06370612074bab6a761b460b4a674917464b1b7a1b671b7417031612074ba71bab6a7a5b4a1b460b4a67464b154b140b19781b671b741
private theorem box19941_29_gram391_checked : box19941_29_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram389_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram391_run (by decide +kernel)

def box19941_29_gram389 : Tree 12 := .split 46 0x74bab6a791a4a974a67487b3b671b74164b074bab671b74174bab6a7b74174bab74174baa674b74174bab74174bab74174bab74174bab74174bab741612074ba81736052653264b150b140b1b74174ba63b887b381b3b073b671b731 4 11 (85577842500922) box19941_29_gram390 box19941_29_gram391
private theorem box19941_29_gram389_checked : box19941_29_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram388_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram389_run box19941_29_gram389_left_eq box19941_29_gram389_right_eq box19941_29_gram390_checked box19941_29_gram391_checked

private def box19941_29_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram388_right.bind (run row19941Orientation.signs 7 0x615265326320605250b181b3b073))).map Grid.toRows)
private def box19941_29_gram392_run0 : Option (Grid 12) := box19941_29_gram392_run0Rows.map Grid.ofRows
private theorem box19941_29_gram392_run0_eq : (box19941_29_gram388_right.bind (run row19941Orientation.signs 7 0x615265326320605250b181b3b073)) = box19941_29_gram392_run0 := by decide +kernel

private theorem box19941_29_gram392_run : box19941_29_gram388_right.bind (run row19941Orientation.signs 7 0x615265326320605250b181b3b073) = box19941_29_gram392_run0 :=
  box19941_29_gram392_run0_eq

private def box19941_29_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram392_run0 0 0 4 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram392_left : Option (Grid 12) := box19941_29_gram392_leftRows.map Grid.ofRows
private theorem box19941_29_gram392_left_eq : splitChild? row19941Orientation.signs box19941_29_gram392_run0 0 0 4 11 (85577842500922) false = box19941_29_gram392_left := by decide +kernel

private def box19941_29_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram392_run0 0 0 4 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram392_right : Option (Grid 12) := box19941_29_gram392_rightRows.map Grid.ofRows
private theorem box19941_29_gram392_right_eq : splitChild? row19941Orientation.signs box19941_29_gram392_run0 0 0 4 11 (85577842500922) true = box19941_29_gram392_right := by decide +kernel

private def box19941_29_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram392_left.bind (run row19941Orientation.signs 4 0x74bab75475b454b1))).map Grid.toRows)
private def box19941_29_gram393_run0 : Option (Grid 12) := box19941_29_gram393_run0Rows.map Grid.ofRows
private theorem box19941_29_gram393_run0_eq : (box19941_29_gram392_left.bind (run row19941Orientation.signs 4 0x74bab75475b454b1)) = box19941_29_gram393_run0 := by decide +kernel

private theorem box19941_29_gram393_run : box19941_29_gram392_left.bind (run row19941Orientation.signs 4 0x74bab75475b454b1) = box19941_29_gram393_run0 :=
  box19941_29_gram393_run0_eq

private def box19941_29_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram393_run0 0 0 1 11 (91202914284630) false).map Grid.toRows)
private def box19941_29_gram393_left : Option (Grid 12) := box19941_29_gram393_leftRows.map Grid.ofRows
private theorem box19941_29_gram393_left_eq : splitChild? row19941Orientation.signs box19941_29_gram393_run0 0 0 1 11 (91202914284630) false = box19941_29_gram393_left := by decide +kernel

private def box19941_29_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram393_run0 0 0 1 11 (91202914284630) true).map Grid.toRows)
private def box19941_29_gram393_right : Option (Grid 12) := box19941_29_gram393_rightRows.map Grid.ofRows
private theorem box19941_29_gram393_right_eq : splitChild? row19941Orientation.signs box19941_29_gram393_run0 0 0 1 11 (91202914284630) true = box19941_29_gram393_right := by decide +kernel

private def box19941_29_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram393_left.bind (run row19941Orientation.signs 32 0xb3a7a365a653653263b06370b6a760b4a6b1b671b7a1b74174bab6a76175a65361526532a5b1b741a3417031632074ba71baa1b4b754605254b150b140b1b051))).map Grid.toRows)
private def box19941_29_gram394_run0 : Option (Grid 12) := box19941_29_gram394_run0Rows.map Grid.ofRows
private theorem box19941_29_gram394_run0_eq : (box19941_29_gram393_left.bind (run row19941Orientation.signs 32 0xb3a7a365a653653263b06370b6a760b4a6b1b671b7a1b74174bab6a76175a65361526532a5b1b741a3417031632074ba71baa1b4b754605254b150b140b1b051)) = box19941_29_gram394_run0 := by decide +kernel

private theorem box19941_29_gram394_run : box19941_29_gram393_left.bind (run row19941Orientation.signs 32 0xb3a7a365a653653263b06370b6a760b4a6b1b671b7a1b74174bab6a76175a65361526532a5b1b741a3417031632074ba71baa1b4b754605254b150b140b1b051) = box19941_29_gram394_run0 :=
  box19941_29_gram394_run0_eq

def box19941_29_gram394 : Tree 12 := .close 32 0xb3a7a365a653653263b06370b6a760b4a6b1b671b7a1b74174bab6a76175a65361526532a5b1b741a3417031632074ba71baa1b4b754605254b150b140b1b051
private theorem box19941_29_gram394_checked : box19941_29_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram393_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram394_run (by decide +kernel)

private def box19941_29_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram393_right.bind (run row19941Orientation.signs 32 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b74175419041612074ba63b8b26561b460b4b974a974a674917487b39781b671b74164b0612074bab6a760b491a4a97487b3b7a1b671b741612074ba60b4b671b74174bab74174bab6a7b74174bab74174ba21536152b74174bab74174bab754a6536532a5b1632075ba74ba71baa5b4a1b481b3605254b1a3b150b140b1b051b731))).map Grid.toRows)
private def box19941_29_gram395_run0 : Option (Grid 12) := box19941_29_gram395_run0Rows.map Grid.ofRows
private theorem box19941_29_gram395_run0_eq : (box19941_29_gram393_right.bind (run row19941Orientation.signs 32 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b74175419041612074ba63b8b26561b460b4b974a974a674917487b39781b671b74164b0612074bab6a760b491a4a97487b3b7a1b671b741612074ba60b4b671b74174bab74174bab6a7b74174bab74174ba21536152b74174bab74174bab754a6536532a5b1632075ba74ba71baa5b4a1b481b3605254b1a3b150b140b1b051b731)) = box19941_29_gram395_run0 := by decide +kernel

private def box19941_29_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram395_run0.bind (run row19941Orientation.signs 32 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b74175419041612074ba63b8b26561b460b4b974a974a674917487b39781b671b74164b0612074bab6a760b491a4a97487b3b7a1b671b741612074ba60b4b671b741))).map Grid.toRows)
private def box19941_29_gram395_run32 : Option (Grid 12) := box19941_29_gram395_run32Rows.map Grid.ofRows
private theorem box19941_29_gram395_run32_eq : (box19941_29_gram395_run0.bind (run row19941Orientation.signs 32 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b74175419041612074ba63b8b26561b460b4b974a974a674917487b39781b671b74164b0612074bab6a760b491a4a97487b3b7a1b671b741612074ba60b4b671b741)) = box19941_29_gram395_run32 := by decide +kernel

private def box19941_29_gram395_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram395_run32.bind (run row19941Orientation.signs 32 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b741))).map Grid.toRows)
private def box19941_29_gram395_run64 : Option (Grid 12) := box19941_29_gram395_run64Rows.map Grid.ofRows
private theorem box19941_29_gram395_run64_eq : (box19941_29_gram395_run32.bind (run row19941Orientation.signs 32 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b741)) = box19941_29_gram395_run64 := by decide +kernel

private def box19941_29_gram395_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram395_run64.bind (run row19941Orientation.signs 1 0xa196))).map Grid.toRows)
private def box19941_29_gram395_run96 : Option (Grid 12) := box19941_29_gram395_run96Rows.map Grid.ofRows
private theorem box19941_29_gram395_run96_eq : (box19941_29_gram395_run64.bind (run row19941Orientation.signs 1 0xa196)) = box19941_29_gram395_run96 := by decide +kernel

private theorem box19941_29_gram395_run : box19941_29_gram393_right.bind (run row19941Orientation.signs 97 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b74175419041612074ba63b8b26561b460b4b974a974a674917487b39781b671b74164b0612074bab6a760b491a4a97487b3b7a1b671b741612074ba60b4b671b74174bab74174bab6a7b74174bab74174ba21536152b74174bab74174bab754a6536532a5b1632075ba74ba71baa5b4a1b481b3605254b1a3b150b140b1b051b731) = box19941_29_gram395_run96 :=
  run_from_eq row19941Orientation.signs 32 65 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b74175419041612074ba63b8b26561b460b4b974a974a674917487b39781b671b74164b0612074bab6a760b491a4a97487b3b7a1b671b741612074ba60b4b671b74174bab74174bab6a7b74174bab74174ba21536152b74174bab74174bab754a6536532a5b1632075ba74ba71baa5b4a1b481b3605254b1a3b150b140b1b051b731 box19941_29_gram395_run0_eq (run_from_eq row19941Orientation.signs 32 33 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b74175419041612074ba63b8b26561b460b4b974a974a674917487b39781b671b74164b0612074bab6a760b491a4a97487b3b7a1b671b741612074ba60b4b671b741 box19941_29_gram395_run32_eq (run_from_eq row19941Orientation.signs 32 1 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b741 box19941_29_gram395_run64_eq (box19941_29_gram395_run96_eq)))

def box19941_29_gram395 : Tree 12 := .close 97 0xa19661a5a675a165a9b475b461b49174a654b6536152653263b074906490b980b9409740b630321074bab6a721b590748073b253906292b19081b6719761b251b74175419041612074ba63b8b26561b460b4b974a974a674917487b39781b671b74164b0612074bab6a760b491a4a97487b3b7a1b671b741612074ba60b4b671b74174bab74174bab6a7b74174bab74174ba21536152b74174bab74174bab754a6536532a5b1632075ba74ba71baa5b4a1b481b3605254b1a3b150b140b1b051b731
private theorem box19941_29_gram395_checked : box19941_29_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram393_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram395_run (by decide +kernel)

def box19941_29_gram393 : Tree 12 := .split 4 0x74bab75475b454b1 1 11 (91202914284630) box19941_29_gram394 box19941_29_gram395
private theorem box19941_29_gram393_checked : box19941_29_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram392_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram393_run box19941_29_gram393_left_eq box19941_29_gram393_right_eq box19941_29_gram394_checked box19941_29_gram395_checked

private def box19941_29_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram392_right.bind (run row19941Orientation.signs 31 0x536263b06370b6a765a775b460b4a67464b1b671b7417541618074bab6a786a76175a8b387b3a653b7a1b741a341703174ba71baa5b475b4a1b454b140b1))).map Grid.toRows)
private def box19941_29_gram396_run0 : Option (Grid 12) := box19941_29_gram396_run0Rows.map Grid.ofRows
private theorem box19941_29_gram396_run0_eq : (box19941_29_gram392_right.bind (run row19941Orientation.signs 31 0x536263b06370b6a765a775b460b4a67464b1b671b7417541618074bab6a786a76175a8b387b3a653b7a1b741a341703174ba71baa5b475b4a1b454b140b1)) = box19941_29_gram396_run0 := by decide +kernel

private theorem box19941_29_gram396_run : box19941_29_gram392_right.bind (run row19941Orientation.signs 31 0x536263b06370b6a765a775b460b4a67464b1b671b7417541618074bab6a786a76175a8b387b3a653b7a1b741a341703174ba71baa5b475b4a1b454b140b1) = box19941_29_gram396_run0 :=
  box19941_29_gram396_run0_eq

def box19941_29_gram396 : Tree 12 := .close 31 0x536263b06370b6a765a775b460b4a67464b1b671b7417541618074bab6a786a76175a8b387b3a653b7a1b741a341703174ba71baa5b475b4a1b454b140b1
private theorem box19941_29_gram396_checked : box19941_29_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram392_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram396_run (by decide +kernel)

def box19941_29_gram392 : Tree 12 := .split 7 0x615265326320605250b181b3b073 4 11 (85577842500922) box19941_29_gram393 box19941_29_gram396
private theorem box19941_29_gram392_checked : box19941_29_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram388_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram392_run box19941_29_gram392_left_eq box19941_29_gram392_right_eq box19941_29_gram393_checked box19941_29_gram396_checked

def box19941_29_gram388 : Tree 12 := .split 14 0x65717031617570b4435175ba74ba71baa5b4a1b454b1b251b051b731 3 11 (-108078129635757) box19941_29_gram389 box19941_29_gram392
private theorem box19941_29_gram388_checked : box19941_29_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram382_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram388_run box19941_29_gram388_left_eq box19941_29_gram388_right_eq box19941_29_gram389_checked box19941_29_gram392_checked

def box19941_29_gram382 : Tree 12 := .split 0 0x0 1 11 (85577842500922) box19941_29_gram383 box19941_29_gram388
private theorem box19941_29_gram382_checked : box19941_29_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram381_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram382_run box19941_29_gram382_left_eq box19941_29_gram382_right_eq box19941_29_gram383_checked box19941_29_gram388_checked

private def box19941_29_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram381_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_29_gram397_run0 : Option (Grid 12) := box19941_29_gram397_run0Rows.map Grid.ofRows
private theorem box19941_29_gram397_run0_eq : (box19941_29_gram381_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_29_gram397_run0 := by decide +kernel

private theorem box19941_29_gram397_run : box19941_29_gram381_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_29_gram397_run0 :=
  box19941_29_gram397_run0_eq

private def box19941_29_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram397_run0 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram397_left : Option (Grid 12) := box19941_29_gram397_leftRows.map Grid.ofRows
private theorem box19941_29_gram397_left_eq : splitChild? row19941Orientation.signs box19941_29_gram397_run0 0 0 1 11 (85577842500922) false = box19941_29_gram397_left := by decide +kernel

private def box19941_29_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram397_run0 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram397_right : Option (Grid 12) := box19941_29_gram397_rightRows.map Grid.ofRows
private theorem box19941_29_gram397_right_eq : splitChild? row19941Orientation.signs box19941_29_gram397_run0 0 0 1 11 (85577842500922) true = box19941_29_gram397_right := by decide +kernel

private def box19941_29_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram397_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_29_gram398_run0 : Option (Grid 12) := box19941_29_gram398_run0Rows.map Grid.ofRows
private theorem box19941_29_gram398_run0_eq : (box19941_29_gram397_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_29_gram398_run0 := by decide +kernel

private theorem box19941_29_gram398_run : box19941_29_gram397_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_29_gram398_run0 :=
  box19941_29_gram398_run0_eq

def box19941_29_gram398 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_29_gram398_checked : box19941_29_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram397_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram398_run (by decide +kernel)

private def box19941_29_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram397_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_29_gram399_run0 : Option (Grid 12) := box19941_29_gram399_run0Rows.map Grid.ofRows
private theorem box19941_29_gram399_run0_eq : (box19941_29_gram397_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251)) = box19941_29_gram399_run0 := by decide +kernel

private theorem box19941_29_gram399_run : box19941_29_gram397_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251) = box19941_29_gram399_run0 :=
  box19941_29_gram399_run0_eq

def box19941_29_gram399 : Tree 12 := .close 8 0xb251b2312130321021b5b25353b1b251
private theorem box19941_29_gram399_checked : box19941_29_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram397_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram399_run (by decide +kernel)

def box19941_29_gram397 : Tree 12 := .split 1 0xb083 1 11 (85577842500922) box19941_29_gram398 box19941_29_gram399
private theorem box19941_29_gram397_checked : box19941_29_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram381_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram397_run box19941_29_gram397_left_eq box19941_29_gram397_right_eq box19941_29_gram398_checked box19941_29_gram399_checked

def box19941_29_gram381 : Tree 12 := .split 0 0x0 3 11 (-96827986068340) box19941_29_gram382 box19941_29_gram397
private theorem box19941_29_gram381_checked : box19941_29_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram380_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram381_run box19941_29_gram381_left_eq box19941_29_gram381_right_eq box19941_29_gram382_checked box19941_29_gram397_checked

private def box19941_29_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram380_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_29_gram400_run0 : Option (Grid 12) := box19941_29_gram400_run0Rows.map Grid.ofRows
private theorem box19941_29_gram400_run0_eq : (box19941_29_gram380_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_29_gram400_run0 := by decide +kernel

private theorem box19941_29_gram400_run : box19941_29_gram380_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_29_gram400_run0 :=
  box19941_29_gram400_run0_eq

private def box19941_29_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram400_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram400_left : Option (Grid 12) := box19941_29_gram400_leftRows.map Grid.ofRows
private theorem box19941_29_gram400_left_eq : splitChild? row19941Orientation.signs box19941_29_gram400_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram400_left := by decide +kernel

private def box19941_29_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram400_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram400_right : Option (Grid 12) := box19941_29_gram400_rightRows.map Grid.ofRows
private theorem box19941_29_gram400_right_eq : splitChild? row19941Orientation.signs box19941_29_gram400_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram400_right := by decide +kernel

private def box19941_29_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram400_left.bind (run row19941Orientation.signs 32 0x61b9b6a761a7a1b471b4b974a674917464b1b671b471b74174bab6a7617597b475b4a6746152653254b16571b471b74174ba63b8b7a1b671b74174ba71bab74174bab731))).map Grid.toRows)
private def box19941_29_gram401_run0 : Option (Grid 12) := box19941_29_gram401_run0Rows.map Grid.ofRows
private theorem box19941_29_gram401_run0_eq : (box19941_29_gram400_left.bind (run row19941Orientation.signs 32 0x61b9b6a761a7a1b471b4b974a674917464b1b671b471b74174bab6a7617597b475b4a6746152653254b16571b471b74174ba63b8b7a1b671b74174ba71bab74174bab731)) = box19941_29_gram401_run0 := by decide +kernel

private def box19941_29_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram401_run0.bind (run row19941Orientation.signs 2 0x61b9b6a7))).map Grid.toRows)
private def box19941_29_gram401_run32 : Option (Grid 12) := box19941_29_gram401_run32Rows.map Grid.ofRows
private theorem box19941_29_gram401_run32_eq : (box19941_29_gram401_run0.bind (run row19941Orientation.signs 2 0x61b9b6a7)) = box19941_29_gram401_run32 := by decide +kernel

private theorem box19941_29_gram401_run : box19941_29_gram400_left.bind (run row19941Orientation.signs 34 0x61b9b6a761a7a1b471b4b974a674917464b1b671b471b74174bab6a7617597b475b4a6746152653254b16571b471b74174ba63b8b7a1b671b74174ba71bab74174bab731) = box19941_29_gram401_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x61b9b6a761a7a1b471b4b974a674917464b1b671b471b74174bab6a7617597b475b4a6746152653254b16571b471b74174ba63b8b7a1b671b74174ba71bab74174bab731 box19941_29_gram401_run0_eq (box19941_29_gram401_run32_eq)

def box19941_29_gram401 : Tree 12 := .close 34 0x61b9b6a761a7a1b471b4b974a674917464b1b671b471b74174bab6a7617597b475b4a6746152653254b16571b471b74174ba63b8b7a1b671b74174ba71bab74174bab731
private theorem box19941_29_gram401_checked : box19941_29_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram400_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram401_run (by decide +kernel)

private def box19941_29_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram400_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_29_gram402_run0 : Option (Grid 12) := box19941_29_gram402_run0Rows.map Grid.ofRows
private theorem box19941_29_gram402_run0_eq : (box19941_29_gram400_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_29_gram402_run0 := by decide +kernel

private theorem box19941_29_gram402_run : box19941_29_gram400_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_29_gram402_run0 :=
  box19941_29_gram402_run0_eq

private def box19941_29_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram402_run0 0 0 4 11 (108078129635756) false).map Grid.toRows)
private def box19941_29_gram402_left : Option (Grid 12) := box19941_29_gram402_leftRows.map Grid.ofRows
private theorem box19941_29_gram402_left_eq : splitChild? row19941Orientation.signs box19941_29_gram402_run0 0 0 4 11 (108078129635756) false = box19941_29_gram402_left := by decide +kernel

private def box19941_29_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram402_run0 0 0 4 11 (108078129635756) true).map Grid.toRows)
private def box19941_29_gram402_right : Option (Grid 12) := box19941_29_gram402_rightRows.map Grid.ofRows
private theorem box19941_29_gram402_right_eq : splitChild? row19941Orientation.signs box19941_29_gram402_run0 0 0 4 11 (108078129635756) true = box19941_29_gram402_right := by decide +kernel

private theorem box19941_29_gram403_run : box19941_29_gram402_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram402_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram402_left

private def box19941_29_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram402_left 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram403_left : Option (Grid 12) := box19941_29_gram403_leftRows.map Grid.ofRows
private theorem box19941_29_gram403_left_eq : splitChild? row19941Orientation.signs box19941_29_gram402_left 0 0 1 11 (85577842500922) false = box19941_29_gram403_left := by decide +kernel

private def box19941_29_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram402_left 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram403_right : Option (Grid 12) := box19941_29_gram403_rightRows.map Grid.ofRows
private theorem box19941_29_gram403_right_eq : splitChild? row19941Orientation.signs box19941_29_gram402_left 0 0 1 11 (85577842500922) true = box19941_29_gram403_right := by decide +kernel

private def box19941_29_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram403_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_29_gram404_run0 : Option (Grid 12) := box19941_29_gram404_run0Rows.map Grid.ofRows
private theorem box19941_29_gram404_run0_eq : (box19941_29_gram403_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_29_gram404_run0 := by decide +kernel

private theorem box19941_29_gram404_run : box19941_29_gram403_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_29_gram404_run0 :=
  box19941_29_gram404_run0_eq

def box19941_29_gram404 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_29_gram404_checked : box19941_29_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram403_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram404_run (by decide +kernel)

private def box19941_29_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram403_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_29_gram405_run0 : Option (Grid 12) := box19941_29_gram405_run0Rows.map Grid.ofRows
private theorem box19941_29_gram405_run0_eq : (box19941_29_gram403_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251)) = box19941_29_gram405_run0 := by decide +kernel

private theorem box19941_29_gram405_run : box19941_29_gram403_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251) = box19941_29_gram405_run0 :=
  box19941_29_gram405_run0_eq

def box19941_29_gram405 : Tree 12 := .close 8 0xb251b2312130321021b5b25353b1b251
private theorem box19941_29_gram405_checked : box19941_29_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram403_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram405_run (by decide +kernel)

def box19941_29_gram403 : Tree 12 := .split 0 0x0 1 11 (85577842500922) box19941_29_gram404 box19941_29_gram405
private theorem box19941_29_gram403_checked : box19941_29_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram402_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram403_run box19941_29_gram403_left_eq box19941_29_gram403_right_eq box19941_29_gram404_checked box19941_29_gram405_checked

private theorem box19941_29_gram406_run : box19941_29_gram402_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram402_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram402_right

private def box19941_29_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram402_right 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram406_left : Option (Grid 12) := box19941_29_gram406_leftRows.map Grid.ofRows
private theorem box19941_29_gram406_left_eq : splitChild? row19941Orientation.signs box19941_29_gram402_right 0 0 1 11 (85577842500922) false = box19941_29_gram406_left := by decide +kernel

private def box19941_29_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram402_right 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram406_right : Option (Grid 12) := box19941_29_gram406_rightRows.map Grid.ofRows
private theorem box19941_29_gram406_right_eq : splitChild? row19941Orientation.signs box19941_29_gram402_right 0 0 1 11 (85577842500922) true = box19941_29_gram406_right := by decide +kernel

private def box19941_29_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram406_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_29_gram407_run0 : Option (Grid 12) := box19941_29_gram407_run0Rows.map Grid.ofRows
private theorem box19941_29_gram407_run0_eq : (box19941_29_gram406_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_29_gram407_run0 := by decide +kernel

private theorem box19941_29_gram407_run : box19941_29_gram406_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_29_gram407_run0 :=
  box19941_29_gram407_run0_eq

def box19941_29_gram407 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_29_gram407_checked : box19941_29_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram406_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram407_run (by decide +kernel)

private def box19941_29_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram406_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_29_gram408_run0 : Option (Grid 12) := box19941_29_gram408_run0Rows.map Grid.ofRows
private theorem box19941_29_gram408_run0_eq : (box19941_29_gram406_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251)) = box19941_29_gram408_run0 := by decide +kernel

private theorem box19941_29_gram408_run : box19941_29_gram406_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251) = box19941_29_gram408_run0 :=
  box19941_29_gram408_run0_eq

def box19941_29_gram408 : Tree 12 := .close 8 0xb251b2312130321021b5b25353b1b251
private theorem box19941_29_gram408_checked : box19941_29_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram406_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram408_run (by decide +kernel)

def box19941_29_gram406 : Tree 12 := .split 0 0x0 1 11 (85577842500922) box19941_29_gram407 box19941_29_gram408
private theorem box19941_29_gram406_checked : box19941_29_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram402_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram406_run box19941_29_gram406_left_eq box19941_29_gram406_right_eq box19941_29_gram407_checked box19941_29_gram408_checked

def box19941_29_gram402 : Tree 12 := .split 1 0xb083 4 11 (108078129635756) box19941_29_gram403 box19941_29_gram406
private theorem box19941_29_gram402_checked : box19941_29_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram400_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram402_run box19941_29_gram402_left_eq box19941_29_gram402_right_eq box19941_29_gram403_checked box19941_29_gram406_checked

def box19941_29_gram400 : Tree 12 := .split 1 0xa1b4 3 11 (-96827986068340) box19941_29_gram401 box19941_29_gram402
private theorem box19941_29_gram400_checked : box19941_29_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram380_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram400_run box19941_29_gram400_left_eq box19941_29_gram400_right_eq box19941_29_gram401_checked box19941_29_gram402_checked

def box19941_29_gram380 : Tree 12 := .split 1 0xb051 4 11 (96827986068339) box19941_29_gram381 box19941_29_gram400
theorem box19941_29_gram380_checked : box19941_29_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram379_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram380_run box19941_29_gram380_left_eq box19941_29_gram380_right_eq box19941_29_gram381_checked box19941_29_gram400_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
