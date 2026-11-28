module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box30398_1_start : Option (Grid 12) := box30398_1_startRows.map Grid.ofRows
private theorem box30398_1_start_eq : (some (angleStart row30398Pattern row30398Cuts (204526754952379, 205265626766245))) = box30398_1_start := by decide +kernel

private def box30398_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_1_start.bind (run row30398Orientation.signs 8 0x75b3b38774b975b8b897b697b8937263))).map Grid.toRows)
private def box30398_1_gram0_run0 : Option (Grid 12) := box30398_1_gram0_run0Rows.map Grid.ofRows
private theorem box30398_1_gram0_run0_eq : (box30398_1_start.bind (run row30398Orientation.signs 8 0x75b3b38774b975b8b897b697b8937263)) = box30398_1_gram0_run0 := by decide +kernel

private theorem box30398_1_gram0_run : box30398_1_start.bind (run row30398Orientation.signs 8 0x75b3b38774b975b8b897b697b8937263) = box30398_1_gram0_run0 :=
  box30398_1_gram0_run0_eq

private def box30398_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_1_gram0_run0 0 0 4 7 (-102536410834023) false).map Grid.toRows)
private def box30398_1_gram0_left : Option (Grid 12) := box30398_1_gram0_leftRows.map Grid.ofRows
private theorem box30398_1_gram0_left_eq : splitChild? row30398Orientation.signs box30398_1_gram0_run0 0 0 4 7 (-102536410834023) false = box30398_1_gram0_left := by decide +kernel

private def box30398_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_1_gram0_run0 0 0 4 7 (-102536410834023) true).map Grid.toRows)
private def box30398_1_gram0_right : Option (Grid 12) := box30398_1_gram0_rightRows.map Grid.ofRows
private theorem box30398_1_gram0_right_eq : splitChild? row30398Orientation.signs box30398_1_gram0_run0 0 0 4 7 (-102536410834023) true = box30398_1_gram0_right := by decide +kernel

private def box30398_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_1_gram0_left.bind (run row30398Orientation.signs 32 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b392b342b343b26152b63265322130321072b932b9a8b7439792b6429621b4b6a46194ba7465b364b392b372b3ba8174813210b187918792b6429671b4b6a42153ba81748132b9a8b74397b18792b671b4b6a492b342b3b632ba8174813210a8b74397b18771b42153ba81748142b581b531b571b4b15454b354b7649743977184))).map Grid.toRows)
private def box30398_1_gram1_run0 : Option (Grid 12) := box30398_1_gram1_run0Rows.map Grid.ofRows
private theorem box30398_1_gram1_run0_eq : (box30398_1_gram0_left.bind (run row30398Orientation.signs 32 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b392b342b343b26152b63265322130321072b932b9a8b7439792b6429621b4b6a46194ba7465b364b392b372b3ba8174813210b187918792b6429671b4b6a42153ba81748132b9a8b74397b18792b671b4b6a492b342b3b632ba8174813210a8b74397b18771b42153ba81748142b581b531b571b4b15454b354b7649743977184)) = box30398_1_gram1_run0 := by decide +kernel

private def box30398_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_1_gram1_run0.bind (run row30398Orientation.signs 32 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b392b342b343b26152b63265322130321072b932b9a8b7439792b6429621b4b6a46194ba7465b364b392b372b3ba8174813210b187918792b6429671b4b6a42153))).map Grid.toRows)
private def box30398_1_gram1_run32 : Option (Grid 12) := box30398_1_gram1_run32Rows.map Grid.ofRows
private theorem box30398_1_gram1_run32_eq : (box30398_1_gram1_run0.bind (run row30398Orientation.signs 32 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b392b342b343b26152b63265322130321072b932b9a8b7439792b6429621b4b6a46194ba7465b364b392b372b3ba8174813210b187918792b6429671b4b6a42153)) = box30398_1_gram1_run32 := by decide +kernel

private def box30398_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_1_gram1_run32.bind (run row30398Orientation.signs 31 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b3))).map Grid.toRows)
private def box30398_1_gram1_run64 : Option (Grid 12) := box30398_1_gram1_run64Rows.map Grid.ofRows
private theorem box30398_1_gram1_run64_eq : (box30398_1_gram1_run32.bind (run row30398Orientation.signs 31 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b3)) = box30398_1_gram1_run64 := by decide +kernel

private theorem box30398_1_gram1_run : box30398_1_gram0_left.bind (run row30398Orientation.signs 95 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b392b342b343b26152b63265322130321072b932b9a8b7439792b6429621b4b6a46194ba7465b364b392b372b3ba8174813210b187918792b6429671b4b6a42153ba81748132b9a8b74397b18792b671b4b6a492b342b3b632ba8174813210a8b74397b18771b42153ba81748142b581b531b571b4b15454b354b7649743977184) = box30398_1_gram1_run64 :=
  run_from_eq row30398Orientation.signs 32 63 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b392b342b343b26152b63265322130321072b932b9a8b7439792b6429621b4b6a46194ba7465b364b392b372b3ba8174813210b187918792b6429671b4b6a42153ba81748132b9a8b74397b18792b671b4b6a492b342b3b632ba8174813210a8b74397b18771b42153ba81748142b581b531b571b4b15454b354b7649743977184 box30398_1_gram1_run0_eq (run_from_eq row30398Orientation.signs 32 31 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b392b342b343b26152b63265322130321072b932b9a8b7439792b6429621b4b6a46194ba7465b364b392b372b3ba8174813210b187918792b6429671b4b6a42153 box30398_1_gram1_run32_eq (box30398_1_gram1_run64_eq))

def box30398_1_gram1 : Tree 12 := .close 95 0xb6a7ba97a9b6ba85b6a4ba7464b3748343b2ba62a962a562b632653276a1a281a5412130321076b963b932b9829792b6429671b421b4b6a465b364b354b392b342b343b26152b63265322130321072b932b9a8b7439792b6429621b4b6a46194ba7465b364b392b372b3ba8174813210b187918792b6429671b4b6a42153ba81748132b9a8b74397b18792b671b4b6a492b342b3b632ba8174813210a8b74397b18771b42153ba81748142b581b531b571b4b15454b354b7649743977184
private theorem box30398_1_gram1_checked : box30398_1_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box30398_1_gram1_run (by decide +kernel)

private def box30398_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_1_gram0_right.bind (run row30398Orientation.signs 15 0x3210a2b32153321081b531b52153b1a8a39781b531b5b1a8a9b7a8b7ba74))).map Grid.toRows)
private def box30398_1_gram2_run0 : Option (Grid 12) := box30398_1_gram2_run0Rows.map Grid.ofRows
private theorem box30398_1_gram2_run0_eq : (box30398_1_gram0_right.bind (run row30398Orientation.signs 15 0x3210a2b32153321081b531b52153b1a8a39781b531b5b1a8a9b7a8b7ba74)) = box30398_1_gram2_run0 := by decide +kernel

private theorem box30398_1_gram2_run : box30398_1_gram0_right.bind (run row30398Orientation.signs 15 0x3210a2b32153321081b531b52153b1a8a39781b531b5b1a8a9b7a8b7ba74) = box30398_1_gram2_run0 :=
  box30398_1_gram2_run0_eq

private def box30398_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_1_gram2_run0 0 0 4 7 (-59144970378955) false).map Grid.toRows)
private def box30398_1_gram2_left : Option (Grid 12) := box30398_1_gram2_leftRows.map Grid.ofRows
private theorem box30398_1_gram2_left_eq : splitChild? row30398Orientation.signs box30398_1_gram2_run0 0 0 4 7 (-59144970378955) false = box30398_1_gram2_left := by decide +kernel

private def box30398_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_1_gram2_run0 0 0 4 7 (-59144970378955) true).map Grid.toRows)
private def box30398_1_gram2_right : Option (Grid 12) := box30398_1_gram2_rightRows.map Grid.ofRows
private theorem box30398_1_gram2_right_eq : splitChild? row30398Orientation.signs box30398_1_gram2_run0 0 0 4 7 (-59144970378955) true = box30398_1_gram2_right := by decide +kernel

private def box30398_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_1_gram2_left.bind (run row30398Orientation.signs 32 0xa296a29492b342b342818251423021303120321032b943978297b387438792a681b531b5b9a4a2b32153408172b932b9a9b7b8978497a397b18792a671b4b9a47184ba74a974))).map Grid.toRows)
private def box30398_1_gram3_run0 : Option (Grid 12) := box30398_1_gram3_run0Rows.map Grid.ofRows
private theorem box30398_1_gram3_run0_eq : (box30398_1_gram2_left.bind (run row30398Orientation.signs 32 0xa296a29492b342b342818251423021303120321032b943978297b387438792a681b531b5b9a4a2b32153408172b932b9a9b7b8978497a397b18792a671b4b9a47184ba74a974)) = box30398_1_gram3_run0 := by decide +kernel

private def box30398_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_1_gram3_run0.bind (run row30398Orientation.signs 3 0xa296a29492b3))).map Grid.toRows)
private def box30398_1_gram3_run32 : Option (Grid 12) := box30398_1_gram3_run32Rows.map Grid.ofRows
private theorem box30398_1_gram3_run32_eq : (box30398_1_gram3_run0.bind (run row30398Orientation.signs 3 0xa296a29492b3)) = box30398_1_gram3_run32 := by decide +kernel

private theorem box30398_1_gram3_run : box30398_1_gram2_left.bind (run row30398Orientation.signs 35 0xa296a29492b342b342818251423021303120321032b943978297b387438792a681b531b5b9a4a2b32153408172b932b9a9b7b8978497a397b18792a671b4b9a47184ba74a974) = box30398_1_gram3_run32 :=
  run_from_eq row30398Orientation.signs 32 3 0xa296a29492b342b342818251423021303120321032b943978297b387438792a681b531b5b9a4a2b32153408172b932b9a9b7b8978497a397b18792a671b4b9a47184ba74a974 box30398_1_gram3_run0_eq (box30398_1_gram3_run32_eq)

def box30398_1_gram3 : Tree 12 := .close 35 0xa296a29492b342b342818251423021303120321032b943978297b387438792a681b531b5b9a4a2b32153408172b932b9a9b7b8978497a397b18792a671b4b9a47184ba74a974
private theorem box30398_1_gram3_checked : box30398_1_gram3.checkToFrom row30398Orientation.signs (fun _ => false) box30398_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30398_1_gram3_run (by decide +kernel)

private def box30398_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_1_gram2_right.bind (run row30398Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box30398_1_gram4_run0 : Option (Grid 12) := box30398_1_gram4_run0Rows.map Grid.ofRows
private theorem box30398_1_gram4_run0_eq : (box30398_1_gram2_right.bind (run row30398Orientation.signs 3 0xba7474baba74)) = box30398_1_gram4_run0 := by decide +kernel

private theorem box30398_1_gram4_run : box30398_1_gram2_right.bind (run row30398Orientation.signs 3 0xba7474baba74) = box30398_1_gram4_run0 :=
  box30398_1_gram4_run0_eq

def box30398_1_gram4 : Tree 12 := .close 3 0xba7474baba74
private theorem box30398_1_gram4_checked : box30398_1_gram4.checkToFrom row30398Orientation.signs (fun _ => false) box30398_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30398_1_gram4_run (by decide +kernel)

def box30398_1_gram2 : Tree 12 := .split 15 0x3210a2b32153321081b531b52153b1a8a39781b531b5b1a8a9b7a8b7ba74 4 7 (-59144970378955) box30398_1_gram3 box30398_1_gram4
private theorem box30398_1_gram2_checked : box30398_1_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30398_1_gram2_run box30398_1_gram2_left_eq box30398_1_gram2_right_eq box30398_1_gram3_checked box30398_1_gram4_checked

def box30398_1_gram0 : Tree 12 := .split 8 0x75b3b38774b975b8b897b697b8937263 4 7 (-102536410834023) box30398_1_gram1 box30398_1_gram2
private theorem box30398_1_gram0_checked : box30398_1_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_1_start = true :=
  Tree.checkToFrom_split_eq box30398_1_gram0_run box30398_1_gram0_left_eq box30398_1_gram0_right_eq box30398_1_gram1_checked box30398_1_gram2_checked

def box30398_1 : CoherenceTree 12 := .box box30398_1_gram0

theorem box30398_1_checked : box30398_1.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box30398_1_gram0)
    box30398_1_start_eq box30398_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
