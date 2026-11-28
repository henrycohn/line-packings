module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_9_gram200_run : box18909_9_gram162_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram162_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram162_right

private def box18909_9_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram162_right 0 0 5 9 (96981885010838) false).map Grid.toRows)
private def box18909_9_gram200_left : Option (Grid 12) := box18909_9_gram200_leftRows.map Grid.ofRows
private theorem box18909_9_gram200_left_eq : splitChild? row18909Orientation.signs box18909_9_gram162_right 0 0 5 9 (96981885010838) false = box18909_9_gram200_left := by decide +kernel

private def box18909_9_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram162_right 0 0 5 9 (96981885010838) true).map Grid.toRows)
private def box18909_9_gram200_right : Option (Grid 12) := box18909_9_gram200_rightRows.map Grid.ofRows
private theorem box18909_9_gram200_right_eq : splitChild? row18909Orientation.signs box18909_9_gram162_right 0 0 5 9 (96981885010838) true = box18909_9_gram200_right := by decide +kernel

private theorem box18909_9_gram201_run : box18909_9_gram200_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram200_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram200_left

private def box18909_9_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram200_left 0 0 1 9 (53376985817371) false).map Grid.toRows)
private def box18909_9_gram201_left : Option (Grid 12) := box18909_9_gram201_leftRows.map Grid.ofRows
private theorem box18909_9_gram201_left_eq : splitChild? row18909Orientation.signs box18909_9_gram200_left 0 0 1 9 (53376985817371) false = box18909_9_gram201_left := by decide +kernel

private def box18909_9_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram200_left 0 0 1 9 (53376985817371) true).map Grid.toRows)
private def box18909_9_gram201_right : Option (Grid 12) := box18909_9_gram201_rightRows.map Grid.ofRows
private theorem box18909_9_gram201_right_eq : splitChild? row18909Orientation.signs box18909_9_gram200_left 0 0 1 9 (53376985817371) true = box18909_9_gram201_right := by decide +kernel

private def box18909_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram201_left.bind (run row18909Orientation.signs 17 0x61946493639261929152615292519231932121306320321021936592329192519231))).map Grid.toRows)
private def box18909_9_gram202_run0 : Option (Grid 12) := box18909_9_gram202_run0Rows.map Grid.ofRows
private theorem box18909_9_gram202_run0_eq : (box18909_9_gram201_left.bind (run row18909Orientation.signs 17 0x61946493639261929152615292519231932121306320321021936592329192519231)) = box18909_9_gram202_run0 := by decide +kernel

private theorem box18909_9_gram202_run : box18909_9_gram201_left.bind (run row18909Orientation.signs 17 0x61946493639261929152615292519231932121306320321021936592329192519231) = box18909_9_gram202_run0 :=
  box18909_9_gram202_run0_eq

def box18909_9_gram202 : Tree 12 := .close 17 0x61946493639261929152615292519231932121306320321021936592329192519231
private theorem box18909_9_gram202_checked : box18909_9_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram201_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram202_run (by decide +kernel)

private def box18909_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram201_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_9_gram203_run0 : Option (Grid 12) := box18909_9_gram203_run0Rows.map Grid.ofRows
private theorem box18909_9_gram203_run0_eq : (box18909_9_gram201_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_9_gram203_run0 := by decide +kernel

private theorem box18909_9_gram203_run : box18909_9_gram201_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_9_gram203_run0 :=
  box18909_9_gram203_run0_eq

private def box18909_9_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram203_run0 0 0 3 9 (-46338011280155) false).map Grid.toRows)
private def box18909_9_gram203_left : Option (Grid 12) := box18909_9_gram203_leftRows.map Grid.ofRows
private theorem box18909_9_gram203_left_eq : splitChild? row18909Orientation.signs box18909_9_gram203_run0 0 0 3 9 (-46338011280155) false = box18909_9_gram203_left := by decide +kernel

private def box18909_9_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram203_run0 0 0 3 9 (-46338011280155) true).map Grid.toRows)
private def box18909_9_gram203_right : Option (Grid 12) := box18909_9_gram203_rightRows.map Grid.ofRows
private theorem box18909_9_gram203_right_eq : splitChild? row18909Orientation.signs box18909_9_gram203_run0 0 0 3 9 (-46338011280155) true = box18909_9_gram203_right := by decide +kernel

private def box18909_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram203_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_9_gram204_run0 : Option (Grid 12) := box18909_9_gram204_run0Rows.map Grid.ofRows
private theorem box18909_9_gram204_run0_eq : (box18909_9_gram203_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_9_gram204_run0 := by decide +kernel

private theorem box18909_9_gram204_run : box18909_9_gram203_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_9_gram204_run0 :=
  box18909_9_gram204_run0_eq

private def box18909_9_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram204_run0 0 0 5 9 (80018685767666) false).map Grid.toRows)
private def box18909_9_gram204_left : Option (Grid 12) := box18909_9_gram204_leftRows.map Grid.ofRows
private theorem box18909_9_gram204_left_eq : splitChild? row18909Orientation.signs box18909_9_gram204_run0 0 0 5 9 (80018685767666) false = box18909_9_gram204_left := by decide +kernel

private def box18909_9_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram204_run0 0 0 5 9 (80018685767666) true).map Grid.toRows)
private def box18909_9_gram204_right : Option (Grid 12) := box18909_9_gram204_rightRows.map Grid.ofRows
private theorem box18909_9_gram204_right_eq : splitChild? row18909Orientation.signs box18909_9_gram204_run0 0 0 5 9 (80018685767666) true = box18909_9_gram204_right := by decide +kernel

private def box18909_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram204_left.bind (run row18909Orientation.signs 11 0x60529051502121303210215321303210439521535391))).map Grid.toRows)
private def box18909_9_gram205_run0 : Option (Grid 12) := box18909_9_gram205_run0Rows.map Grid.ofRows
private theorem box18909_9_gram205_run0_eq : (box18909_9_gram204_left.bind (run row18909Orientation.signs 11 0x60529051502121303210215321303210439521535391)) = box18909_9_gram205_run0 := by decide +kernel

private theorem box18909_9_gram205_run : box18909_9_gram204_left.bind (run row18909Orientation.signs 11 0x60529051502121303210215321303210439521535391) = box18909_9_gram205_run0 :=
  box18909_9_gram205_run0_eq

private def box18909_9_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram205_run0 0 0 1 9 (68406775295099) false).map Grid.toRows)
private def box18909_9_gram205_left : Option (Grid 12) := box18909_9_gram205_leftRows.map Grid.ofRows
private theorem box18909_9_gram205_left_eq : splitChild? row18909Orientation.signs box18909_9_gram205_run0 0 0 1 9 (68406775295099) false = box18909_9_gram205_left := by decide +kernel

private def box18909_9_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram205_run0 0 0 1 9 (68406775295099) true).map Grid.toRows)
private def box18909_9_gram205_right : Option (Grid 12) := box18909_9_gram205_rightRows.map Grid.ofRows
private theorem box18909_9_gram205_right_eq : splitChild? row18909Orientation.signs box18909_9_gram205_run0 0 0 1 9 (68406775295099) true = box18909_9_gram205_right := by decide +kernel

private def box18909_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram205_left.bind (run row18909Orientation.signs 18 0x219661946493925363926152653263912130321061946593649392532153539143916390))).map Grid.toRows)
private def box18909_9_gram206_run0 : Option (Grid 12) := box18909_9_gram206_run0Rows.map Grid.ofRows
private theorem box18909_9_gram206_run0_eq : (box18909_9_gram205_left.bind (run row18909Orientation.signs 18 0x219661946493925363926152653263912130321061946593649392532153539143916390)) = box18909_9_gram206_run0 := by decide +kernel

private theorem box18909_9_gram206_run : box18909_9_gram205_left.bind (run row18909Orientation.signs 18 0x219661946493925363926152653263912130321061946593649392532153539143916390) = box18909_9_gram206_run0 :=
  box18909_9_gram206_run0_eq

def box18909_9_gram206 : Tree 12 := .close 18 0x219661946493925363926152653263912130321061946593649392532153539143916390
private theorem box18909_9_gram206_checked : box18909_9_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram205_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram206_run (by decide +kernel)

private def box18909_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram205_right.bind (run row18909Orientation.signs 32 0x635263425342643265916391534142314321213032104296219661946493925363926152653263916390213032106194659364939253215354915391439190516390))).map Grid.toRows)
private def box18909_9_gram207_run0 : Option (Grid 12) := box18909_9_gram207_run0Rows.map Grid.ofRows
private theorem box18909_9_gram207_run0_eq : (box18909_9_gram205_right.bind (run row18909Orientation.signs 32 0x635263425342643265916391534142314321213032104296219661946493925363926152653263916390213032106194659364939253215354915391439190516390)) = box18909_9_gram207_run0 := by decide +kernel

private def box18909_9_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram207_run0.bind (run row18909Orientation.signs 1 0x6352))).map Grid.toRows)
private def box18909_9_gram207_run32 : Option (Grid 12) := box18909_9_gram207_run32Rows.map Grid.ofRows
private theorem box18909_9_gram207_run32_eq : (box18909_9_gram207_run0.bind (run row18909Orientation.signs 1 0x6352)) = box18909_9_gram207_run32 := by decide +kernel

private theorem box18909_9_gram207_run : box18909_9_gram205_right.bind (run row18909Orientation.signs 33 0x635263425342643265916391534142314321213032104296219661946493925363926152653263916390213032106194659364939253215354915391439190516390) = box18909_9_gram207_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x635263425342643265916391534142314321213032104296219661946493925363926152653263916390213032106194659364939253215354915391439190516390 box18909_9_gram207_run0_eq (box18909_9_gram207_run32_eq)

def box18909_9_gram207 : Tree 12 := .close 33 0x635263425342643265916391534142314321213032104296219661946493925363926152653263916390213032106194659364939253215354915391439190516390
private theorem box18909_9_gram207_checked : box18909_9_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram205_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram207_run (by decide +kernel)

def box18909_9_gram205 : Tree 12 := .split 11 0x60529051502121303210215321303210439521535391 1 9 (68406775295099) box18909_9_gram206 box18909_9_gram207
private theorem box18909_9_gram205_checked : box18909_9_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram204_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram205_run box18909_9_gram205_left_eq box18909_9_gram205_right_eq box18909_9_gram206_checked box18909_9_gram207_checked

private def box18909_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram204_right.bind (run row18909Orientation.signs 25 0x2193925360529051502121303210219392532130321021939253213032102153213032102153213032104395659321535391))).map Grid.toRows)
private def box18909_9_gram208_run0 : Option (Grid 12) := box18909_9_gram208_run0Rows.map Grid.ofRows
private theorem box18909_9_gram208_run0_eq : (box18909_9_gram204_right.bind (run row18909Orientation.signs 25 0x2193925360529051502121303210219392532130321021939253213032102153213032102153213032104395659321535391)) = box18909_9_gram208_run0 := by decide +kernel

private theorem box18909_9_gram208_run : box18909_9_gram204_right.bind (run row18909Orientation.signs 25 0x2193925360529051502121303210219392532130321021939253213032102153213032102153213032104395659321535391) = box18909_9_gram208_run0 :=
  box18909_9_gram208_run0_eq

private def box18909_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram208_run0 0 0 1 9 (68406775295099) false).map Grid.toRows)
private def box18909_9_gram208_left : Option (Grid 12) := box18909_9_gram208_leftRows.map Grid.ofRows
private theorem box18909_9_gram208_left_eq : splitChild? row18909Orientation.signs box18909_9_gram208_run0 0 0 1 9 (68406775295099) false = box18909_9_gram208_left := by decide +kernel

private def box18909_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram208_run0 0 0 1 9 (68406775295099) true).map Grid.toRows)
private def box18909_9_gram208_right : Option (Grid 12) := box18909_9_gram208_rightRows.map Grid.ofRows
private theorem box18909_9_gram208_right_eq : splitChild? row18909Orientation.signs box18909_9_gram208_run0 0 0 1 9 (68406775295099) true = box18909_9_gram208_right := by decide +kernel

private def box18909_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram208_left.bind (run row18909Orientation.signs 10 0x3120219661946493619363924391925192316390))).map Grid.toRows)
private def box18909_9_gram209_run0 : Option (Grid 12) := box18909_9_gram209_run0Rows.map Grid.ofRows
private theorem box18909_9_gram209_run0_eq : (box18909_9_gram208_left.bind (run row18909Orientation.signs 10 0x3120219661946493619363924391925192316390)) = box18909_9_gram209_run0 := by decide +kernel

private theorem box18909_9_gram209_run : box18909_9_gram208_left.bind (run row18909Orientation.signs 10 0x3120219661946493619363924391925192316390) = box18909_9_gram209_run0 :=
  box18909_9_gram209_run0_eq

def box18909_9_gram209 : Tree 12 := .close 10 0x3120219661946493619363924391925192316390
private theorem box18909_9_gram209_checked : box18909_9_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram208_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram209_run (by decide +kernel)

private def box18909_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram208_right.bind (run row18909Orientation.signs 19 0x4296645392536392653263914231213032106194649392532153549153914391639021303210))).map Grid.toRows)
private def box18909_9_gram210_run0 : Option (Grid 12) := box18909_9_gram210_run0Rows.map Grid.ofRows
private theorem box18909_9_gram210_run0_eq : (box18909_9_gram208_right.bind (run row18909Orientation.signs 19 0x4296645392536392653263914231213032106194649392532153549153914391639021303210)) = box18909_9_gram210_run0 := by decide +kernel

private theorem box18909_9_gram210_run : box18909_9_gram208_right.bind (run row18909Orientation.signs 19 0x4296645392536392653263914231213032106194649392532153549153914391639021303210) = box18909_9_gram210_run0 :=
  box18909_9_gram210_run0_eq

def box18909_9_gram210 : Tree 12 := .close 19 0x4296645392536392653263914231213032106194649392532153549153914391639021303210
private theorem box18909_9_gram210_checked : box18909_9_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram208_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram210_run (by decide +kernel)

def box18909_9_gram208 : Tree 12 := .split 25 0x2193925360529051502121303210219392532130321021939253213032102153213032102153213032104395659321535391 1 9 (68406775295099) box18909_9_gram209 box18909_9_gram210
private theorem box18909_9_gram208_checked : box18909_9_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram204_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram208_run box18909_9_gram208_left_eq box18909_9_gram208_right_eq box18909_9_gram209_checked box18909_9_gram210_checked

def box18909_9_gram204 : Tree 12 := .split 1 0x9031 5 9 (80018685767666) box18909_9_gram205 box18909_9_gram208
private theorem box18909_9_gram204_checked : box18909_9_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram203_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram204_run box18909_9_gram204_left_eq box18909_9_gram204_right_eq box18909_9_gram205_checked box18909_9_gram208_checked

private def box18909_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram203_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619392536392439192316390213032104395219392539031))).map Grid.toRows)
private def box18909_9_gram211_run0 : Option (Grid 12) := box18909_9_gram211_run0Rows.map Grid.ofRows
private theorem box18909_9_gram211_run0_eq : (box18909_9_gram203_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619392536392439192316390213032104395219392539031)) = box18909_9_gram211_run0 := by decide +kernel

private theorem box18909_9_gram211_run : box18909_9_gram203_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619392536392439192316390213032104395219392539031) = box18909_9_gram211_run0 :=
  box18909_9_gram211_run0_eq

def box18909_9_gram211 : Tree 12 := .close 19 0x4321213032104296219661946493619392536392439192316390213032104395219392539031
private theorem box18909_9_gram211_checked : box18909_9_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram203_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram211_run (by decide +kernel)

def box18909_9_gram203 : Tree 12 := .split 2 0x54919051 3 9 (-46338011280155) box18909_9_gram204 box18909_9_gram211
private theorem box18909_9_gram203_checked : box18909_9_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram201_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram203_run box18909_9_gram203_left_eq box18909_9_gram203_right_eq box18909_9_gram204_checked box18909_9_gram211_checked

def box18909_9_gram201 : Tree 12 := .split 0 0x0 1 9 (53376985817371) box18909_9_gram202 box18909_9_gram203
private theorem box18909_9_gram201_checked : box18909_9_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram200_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram201_run box18909_9_gram201_left_eq box18909_9_gram201_right_eq box18909_9_gram202_checked box18909_9_gram203_checked

private def box18909_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram200_right.bind (run row18909Orientation.signs 32 0x21939132925121303210219391329251923121303210219391329251923121303210913221303210219392516390213032106052913292519051923190315021213032102193925391329251905192312130321021939253725391329251923121303210659321939253))).map Grid.toRows)
private def box18909_9_gram212_run0 : Option (Grid 12) := box18909_9_gram212_run0Rows.map Grid.ofRows
private theorem box18909_9_gram212_run0_eq : (box18909_9_gram200_right.bind (run row18909Orientation.signs 32 0x21939132925121303210219391329251923121303210219391329251923121303210913221303210219392516390213032106052913292519051923190315021213032102193925391329251905192312130321021939253725391329251923121303210659321939253)) = box18909_9_gram212_run0 := by decide +kernel

private def box18909_9_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram212_run0.bind (run row18909Orientation.signs 21 0x219391329251213032102193913292519231213032102193913292519231213032109132213032102193))).map Grid.toRows)
private def box18909_9_gram212_run32 : Option (Grid 12) := box18909_9_gram212_run32Rows.map Grid.ofRows
private theorem box18909_9_gram212_run32_eq : (box18909_9_gram212_run0.bind (run row18909Orientation.signs 21 0x219391329251213032102193913292519231213032102193913292519231213032109132213032102193)) = box18909_9_gram212_run32 := by decide +kernel

private theorem box18909_9_gram212_run : box18909_9_gram200_right.bind (run row18909Orientation.signs 53 0x21939132925121303210219391329251923121303210219391329251923121303210913221303210219392516390213032106052913292519051923190315021213032102193925391329251905192312130321021939253725391329251923121303210659321939253) = box18909_9_gram212_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x21939132925121303210219391329251923121303210219391329251923121303210913221303210219392516390213032106052913292519051923190315021213032102193925391329251905192312130321021939253725391329251923121303210659321939253 box18909_9_gram212_run0_eq (box18909_9_gram212_run32_eq)

private def box18909_9_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram212_run32 0 0 3 9 (-47186958922631) false).map Grid.toRows)
private def box18909_9_gram212_left : Option (Grid 12) := box18909_9_gram212_leftRows.map Grid.ofRows
private theorem box18909_9_gram212_left_eq : splitChild? row18909Orientation.signs box18909_9_gram212_run32 0 0 3 9 (-47186958922631) false = box18909_9_gram212_left := by decide +kernel

private def box18909_9_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram212_run32 0 0 3 9 (-47186958922631) true).map Grid.toRows)
private def box18909_9_gram212_right : Option (Grid 12) := box18909_9_gram212_rightRows.map Grid.ofRows
private theorem box18909_9_gram212_right_eq : splitChild? row18909Orientation.signs box18909_9_gram212_run32 0 0 3 9 (-47186958922631) true = box18909_9_gram212_right := by decide +kernel

private def box18909_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram212_left.bind (run row18909Orientation.signs 32 0x94324291926192314321213032104296219661946192647291327691749192519231423121303210429661946493729321936392619261526532913292519231213032106395769321939253639272919251923121303210))).map Grid.toRows)
private def box18909_9_gram213_run0 : Option (Grid 12) := box18909_9_gram213_run0Rows.map Grid.ofRows
private theorem box18909_9_gram213_run0_eq : (box18909_9_gram212_left.bind (run row18909Orientation.signs 32 0x94324291926192314321213032104296219661946192647291327691749192519231423121303210429661946493729321936392619261526532913292519231213032106395769321939253639272919251923121303210)) = box18909_9_gram213_run0 := by decide +kernel

private def box18909_9_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram213_run0.bind (run row18909Orientation.signs 12 0x943242919261923143212130321042962196619461926472))).map Grid.toRows)
private def box18909_9_gram213_run32 : Option (Grid 12) := box18909_9_gram213_run32Rows.map Grid.ofRows
private theorem box18909_9_gram213_run32_eq : (box18909_9_gram213_run0.bind (run row18909Orientation.signs 12 0x943242919261923143212130321042962196619461926472)) = box18909_9_gram213_run32 := by decide +kernel

private theorem box18909_9_gram213_run : box18909_9_gram212_left.bind (run row18909Orientation.signs 44 0x94324291926192314321213032104296219661946192647291327691749192519231423121303210429661946493729321936392619261526532913292519231213032106395769321939253639272919251923121303210) = box18909_9_gram213_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x94324291926192314321213032104296219661946192647291327691749192519231423121303210429661946493729321936392619261526532913292519231213032106395769321939253639272919251923121303210 box18909_9_gram213_run0_eq (box18909_9_gram213_run32_eq)

def box18909_9_gram213 : Tree 12 := .close 44 0x94324291926192314321213032104296219661946192647291327691749192519231423121303210429661946493729321936392619261526532913292519231213032106395769321939253639272919251923121303210
private theorem box18909_9_gram213_checked : box18909_9_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram212_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram213_run (by decide +kernel)

private def box18909_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram212_right.bind (run row18909Orientation.signs 2 0x91529231))).map Grid.toRows)
private def box18909_9_gram214_run0 : Option (Grid 12) := box18909_9_gram214_run0Rows.map Grid.ofRows
private theorem box18909_9_gram214_run0_eq : (box18909_9_gram212_right.bind (run row18909Orientation.signs 2 0x91529231)) = box18909_9_gram214_run0 := by decide +kernel

private theorem box18909_9_gram214_run : box18909_9_gram212_right.bind (run row18909Orientation.signs 2 0x91529231) = box18909_9_gram214_run0 :=
  box18909_9_gram214_run0_eq

def box18909_9_gram214 : Tree 12 := .close 2 0x91529231
private theorem box18909_9_gram214_checked : box18909_9_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram212_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram214_run (by decide +kernel)

def box18909_9_gram212 : Tree 12 := .split 53 0x21939132925121303210219391329251923121303210219391329251923121303210913221303210219392516390213032106052913292519051923190315021213032102193925391329251905192312130321021939253725391329251923121303210659321939253 3 9 (-47186958922631) box18909_9_gram213 box18909_9_gram214
private theorem box18909_9_gram212_checked : box18909_9_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram200_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram212_run box18909_9_gram212_left_eq box18909_9_gram212_right_eq box18909_9_gram213_checked box18909_9_gram214_checked

def box18909_9_gram200 : Tree 12 := .split 0 0x0 5 9 (96981885010838) box18909_9_gram201 box18909_9_gram212
theorem box18909_9_gram200_checked : box18909_9_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram162_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram200_run box18909_9_gram200_left_eq box18909_9_gram200_right_eq box18909_9_gram201_checked box18909_9_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
