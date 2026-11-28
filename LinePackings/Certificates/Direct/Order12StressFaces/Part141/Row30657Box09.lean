module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30657_9_start : Option (Grid 12) := box30657_9_startRows.map Grid.ofRows
private theorem box30657_9_start_eq : (some (angleStart row30657Pattern row30657Cuts (207112806300908, 207482242207841))) = box30657_9_start := by decide +kernel

private def box30657_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_start.bind (run row30657Orientation.signs 11 0x817484a7a28771a4a4b782b782ba73a9a4b853967685))).map Grid.toRows)
private def box30657_9_gram0_run0 : Option (Grid 12) := box30657_9_gram0_run0Rows.map Grid.ofRows
private theorem box30657_9_gram0_run0_eq : (box30657_9_start.bind (run row30657Orientation.signs 11 0x817484a7a28771a4a4b782b782ba73a9a4b853967685)) = box30657_9_gram0_run0 := by decide +kernel

private theorem box30657_9_gram0_run : box30657_9_start.bind (run row30657Orientation.signs 11 0x817484a7a28771a4a4b782b782ba73a9a4b853967685) = box30657_9_gram0_run0 :=
  box30657_9_gram0_run0_eq

private def box30657_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram0_run0 0 0 6 7 (81127289752140) false).map Grid.toRows)
private def box30657_9_gram0_left : Option (Grid 12) := box30657_9_gram0_leftRows.map Grid.ofRows
private theorem box30657_9_gram0_left_eq : splitChild? row30657Orientation.signs box30657_9_gram0_run0 0 0 6 7 (81127289752140) false = box30657_9_gram0_left := by decide +kernel

private def box30657_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram0_run0 0 0 6 7 (81127289752140) true).map Grid.toRows)
private def box30657_9_gram0_right : Option (Grid 12) := box30657_9_gram0_rightRows.map Grid.ofRows
private theorem box30657_9_gram0_right_eq : splitChild? row30657Orientation.signs box30657_9_gram0_run0 0 0 6 7 (81127289752140) true = box30657_9_gram0_right := by decide +kernel

private def box30657_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram0_left.bind (run row30657Orientation.signs 5 0xb083807373b8b3767386))).map Grid.toRows)
private def box30657_9_gram1_run0 : Option (Grid 12) := box30657_9_gram1_run0Rows.map Grid.ofRows
private theorem box30657_9_gram1_run0_eq : (box30657_9_gram0_left.bind (run row30657Orientation.signs 5 0xb083807373b8b3767386)) = box30657_9_gram1_run0 := by decide +kernel

private theorem box30657_9_gram1_run : box30657_9_gram0_left.bind (run row30657Orientation.signs 5 0xb083807373b8b3767386) = box30657_9_gram1_run0 :=
  box30657_9_gram1_run0_eq

private def box30657_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram1_run0 0 0 6 7 (52222348307027) false).map Grid.toRows)
private def box30657_9_gram1_left : Option (Grid 12) := box30657_9_gram1_leftRows.map Grid.ofRows
private theorem box30657_9_gram1_left_eq : splitChild? row30657Orientation.signs box30657_9_gram1_run0 0 0 6 7 (52222348307027) false = box30657_9_gram1_left := by decide +kernel

private def box30657_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram1_run0 0 0 6 7 (52222348307027) true).map Grid.toRows)
private def box30657_9_gram1_right : Option (Grid 12) := box30657_9_gram1_rightRows.map Grid.ofRows
private theorem box30657_9_gram1_right_eq : splitChild? row30657Orientation.signs box30657_9_gram1_run0 0 0 6 7 (52222348307027) true = box30657_9_gram1_right := by decide +kernel

private def box30657_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram1_left.bind (run row30657Orientation.signs 7 0xb9767693976363b7639797b67386))).map Grid.toRows)
private def box30657_9_gram2_run0 : Option (Grid 12) := box30657_9_gram2_run0Rows.map Grid.ofRows
private theorem box30657_9_gram2_run0_eq : (box30657_9_gram1_left.bind (run row30657Orientation.signs 7 0xb9767693976363b7639797b67386)) = box30657_9_gram2_run0 := by decide +kernel

private theorem box30657_9_gram2_run : box30657_9_gram1_left.bind (run row30657Orientation.signs 7 0xb9767693976363b7639797b67386) = box30657_9_gram2_run0 :=
  box30657_9_gram2_run0_eq

def box30657_9_gram2 : Tree 12 := .close 7 0xb9767693976363b7639797b67386
private theorem box30657_9_gram2_checked : box30657_9_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30657_9_gram2_run (by decide +kernel)

private def box30657_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram1_right.bind (run row30657Orientation.signs 32 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386b376b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b073708263b9a3b882b7b29654867386b376927671a497a385ba75ba63b9a3b8a9b6b5a67386b376a165a6b786b764b7649797b6a673))).map Grid.toRows)
private def box30657_9_gram3_run0 : Option (Grid 12) := box30657_9_gram3_run0Rows.map Grid.ofRows
private theorem box30657_9_gram3_run0_eq : (box30657_9_gram1_right.bind (run row30657Orientation.signs 32 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386b376b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b073708263b9a3b882b7b29654867386b376927671a497a385ba75ba63b9a3b8a9b6b5a67386b376a165a6b786b764b7649797b6a673)) = box30657_9_gram3_run0 := by decide +kernel

private def box30657_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram3_run0.bind (run row30657Orientation.signs 32 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386b376b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b8))).map Grid.toRows)
private def box30657_9_gram3_run32 : Option (Grid 12) := box30657_9_gram3_run32Rows.map Grid.ofRows
private theorem box30657_9_gram3_run32_eq : (box30657_9_gram3_run0.bind (run row30657Orientation.signs 32 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386b376b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b8)) = box30657_9_gram3_run32 := by decide +kernel

private def box30657_9_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram3_run32.bind (run row30657Orientation.signs 32 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386))).map Grid.toRows)
private def box30657_9_gram3_run64 : Option (Grid 12) := box30657_9_gram3_run64Rows.map Grid.ofRows
private theorem box30657_9_gram3_run64_eq : (box30657_9_gram3_run32.bind (run row30657Orientation.signs 32 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386)) = box30657_9_gram3_run64 := by decide +kernel

private def box30657_9_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram3_run64.bind (run row30657Orientation.signs 3 0x63b9a3b873b8))).map Grid.toRows)
private def box30657_9_gram3_run96 : Option (Grid 12) := box30657_9_gram3_run96Rows.map Grid.ofRows
private theorem box30657_9_gram3_run96_eq : (box30657_9_gram3_run64.bind (run row30657Orientation.signs 3 0x63b9a3b873b8)) = box30657_9_gram3_run96 := by decide +kernel

private theorem box30657_9_gram3_run : box30657_9_gram1_right.bind (run row30657Orientation.signs 99 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386b376b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b073708263b9a3b882b7b29654867386b376927671a497a385ba75ba63b9a3b8a9b6b5a67386b376a165a6b786b764b7649797b6a673) = box30657_9_gram3_run96 :=
  run_from_eq row30657Orientation.signs 32 67 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386b376b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b073708263b9a3b882b7b29654867386b376927671a497a385ba75ba63b9a3b8a9b6b5a67386b376a165a6b786b764b7649797b6a673 box30657_9_gram3_run0_eq (run_from_eq row30657Orientation.signs 32 35 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386b376b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b8 box30657_9_gram3_run32_eq (run_from_eq row30657Orientation.signs 32 3 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386 box30657_9_gram3_run64_eq (box30657_9_gram3_run96_eq)))

private def box30657_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram3_run96 0 0 6 7 (66674819029583) false).map Grid.toRows)
private def box30657_9_gram3_left : Option (Grid 12) := box30657_9_gram3_leftRows.map Grid.ofRows
private theorem box30657_9_gram3_left_eq : splitChild? row30657Orientation.signs box30657_9_gram3_run96 0 0 6 7 (66674819029583) false = box30657_9_gram3_left := by decide +kernel

private def box30657_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram3_run96 0 0 6 7 (66674819029583) true).map Grid.toRows)
private def box30657_9_gram3_right : Option (Grid 12) := box30657_9_gram3_rightRows.map Grid.ofRows
private theorem box30657_9_gram3_right_eq : splitChild? row30657Orientation.signs box30657_9_gram3_run96 0 0 6 7 (66674819029583) true = box30657_9_gram3_right := by decide +kernel

private def box30657_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram3_left.bind (run row30657Orientation.signs 32 0xa042a0324051504132a950a9a4b742b732b7a287a9b695b6b5a6b2965486b4769276a06592a390a36083a0738073507370b270625341a3b873b8a6b786b763b782b732b743a76497b397a397639797b67386b2766083b073807370b2a0727062))).map Grid.toRows)
private def box30657_9_gram4_run0 : Option (Grid 12) := box30657_9_gram4_run0Rows.map Grid.ofRows
private theorem box30657_9_gram4_run0_eq : (box30657_9_gram3_left.bind (run row30657Orientation.signs 32 0xa042a0324051504132a950a9a4b742b732b7a287a9b695b6b5a6b2965486b4769276a06592a390a36083a0738073507370b270625341a3b873b8a6b786b763b782b732b743a76497b397a397639797b67386b2766083b073807370b2a0727062)) = box30657_9_gram4_run0 := by decide +kernel

private def box30657_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram4_run0.bind (run row30657Orientation.signs 16 0xa042a0324051504132a950a9a4b742b732b7a287a9b695b6b5a6b2965486b476))).map Grid.toRows)
private def box30657_9_gram4_run32 : Option (Grid 12) := box30657_9_gram4_run32Rows.map Grid.ofRows
private theorem box30657_9_gram4_run32_eq : (box30657_9_gram4_run0.bind (run row30657Orientation.signs 16 0xa042a0324051504132a950a9a4b742b732b7a287a9b695b6b5a6b2965486b476)) = box30657_9_gram4_run32 := by decide +kernel

private theorem box30657_9_gram4_run : box30657_9_gram3_left.bind (run row30657Orientation.signs 48 0xa042a0324051504132a950a9a4b742b732b7a287a9b695b6b5a6b2965486b4769276a06592a390a36083a0738073507370b270625341a3b873b8a6b786b763b782b732b743a76497b397a397639797b67386b2766083b073807370b2a0727062) = box30657_9_gram4_run32 :=
  run_from_eq row30657Orientation.signs 32 16 0xa042a0324051504132a950a9a4b742b732b7a287a9b695b6b5a6b2965486b4769276a06592a390a36083a0738073507370b270625341a3b873b8a6b786b763b782b732b743a76497b397a397639797b67386b2766083b073807370b2a0727062 box30657_9_gram4_run0_eq (box30657_9_gram4_run32_eq)

def box30657_9_gram4 : Tree 12 := .close 48 0xa042a0324051504132a950a9a4b742b732b7a287a9b695b6b5a6b2965486b4769276a06592a390a36083a0738073507370b270625341a3b873b8a6b786b763b782b732b743a76497b397a397639797b67386b2766083b073807370b2a0727062
private theorem box30657_9_gram4_checked : box30657_9_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30657_9_gram4_run (by decide +kernel)

private def box30657_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram3_right.bind (run row30657Orientation.signs 32 0x706370b2706260424051504163b950a9a9b695b6b5a654867386b376a06590a36083b073a0736073507370b240b290a27062534185ba75ba63b953a9a3b873b8a6b786b742b743a76497b39797b695b67386b576b276317597a36083b073807370b2a07270625341))).map Grid.toRows)
private def box30657_9_gram5_run0 : Option (Grid 12) := box30657_9_gram5_run0Rows.map Grid.ofRows
private theorem box30657_9_gram5_run0_eq : (box30657_9_gram3_right.bind (run row30657Orientation.signs 32 0x706370b2706260424051504163b950a9a9b695b6b5a654867386b376a06590a36083b073a0736073507370b240b290a27062534185ba75ba63b953a9a3b873b8a6b786b742b743a76497b39797b695b67386b576b276317597a36083b073807370b2a07270625341)) = box30657_9_gram5_run0 := by decide +kernel

private def box30657_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram5_run0.bind (run row30657Orientation.signs 20 0x706370b2706260424051504163b950a9a9b695b6b5a654867386b376a06590a36083b073a0736073))).map Grid.toRows)
private def box30657_9_gram5_run32 : Option (Grid 12) := box30657_9_gram5_run32Rows.map Grid.ofRows
private theorem box30657_9_gram5_run32_eq : (box30657_9_gram5_run0.bind (run row30657Orientation.signs 20 0x706370b2706260424051504163b950a9a9b695b6b5a654867386b376a06590a36083b073a0736073)) = box30657_9_gram5_run32 := by decide +kernel

private theorem box30657_9_gram5_run : box30657_9_gram3_right.bind (run row30657Orientation.signs 52 0x706370b2706260424051504163b950a9a9b695b6b5a654867386b376a06590a36083b073a0736073507370b240b290a27062534185ba75ba63b953a9a3b873b8a6b786b742b743a76497b39797b695b67386b576b276317597a36083b073807370b2a07270625341) = box30657_9_gram5_run32 :=
  run_from_eq row30657Orientation.signs 32 20 0x706370b2706260424051504163b950a9a9b695b6b5a654867386b376a06590a36083b073a0736073507370b240b290a27062534185ba75ba63b953a9a3b873b8a6b786b742b743a76497b39797b695b67386b576b276317597a36083b073807370b2a07270625341 box30657_9_gram5_run0_eq (box30657_9_gram5_run32_eq)

def box30657_9_gram5 : Tree 12 := .close 52 0x706370b2706260424051504163b950a9a9b695b6b5a654867386b376a06590a36083b073a0736073507370b240b290a27062534185ba75ba63b953a9a3b873b8a6b786b742b743a76497b39797b695b67386b576b276317597a36083b073807370b2a07270625341
private theorem box30657_9_gram5_checked : box30657_9_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box30657_9_gram5_run (by decide +kernel)

def box30657_9_gram3 : Tree 12 := .split 99 0x63b9a3b873b8b37631756083b073807370b2b07370b2534163b973b8b296b3769276317597a3b07370b2534163b9a3b873b843a7b296b3769276317597a3b07370b263b95386b376b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b07370b263b9a3b873b8b296b376927697a3b073708263b9a3b882b7b29654867386b376927671a497a385ba75ba63b9a3b8a9b6b5a67386b376a165a6b786b764b7649797b6a673 6 7 (66674819029583) box30657_9_gram4 box30657_9_gram5
private theorem box30657_9_gram3_checked : box30657_9_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30657_9_gram3_run box30657_9_gram3_left_eq box30657_9_gram3_right_eq box30657_9_gram4_checked box30657_9_gram5_checked

def box30657_9_gram1 : Tree 12 := .split 5 0xb083807373b8b3767386 6 7 (52222348307027) box30657_9_gram2 box30657_9_gram3
private theorem box30657_9_gram1_checked : box30657_9_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30657_9_gram1_run box30657_9_gram1_left_eq box30657_9_gram1_right_eq box30657_9_gram2_checked box30657_9_gram3_checked

private theorem box30657_9_gram6_run : box30657_9_gram0_right.bind (run row30657Orientation.signs 0 0x0) = box30657_9_gram0_right :=
  run_from_zero row30657Orientation.signs 0 box30657_9_gram0_right

private def box30657_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram0_right 0 0 6 7 (110032231197253) false).map Grid.toRows)
private def box30657_9_gram6_left : Option (Grid 12) := box30657_9_gram6_leftRows.map Grid.ofRows
private theorem box30657_9_gram6_left_eq : splitChild? row30657Orientation.signs box30657_9_gram0_right 0 0 6 7 (110032231197253) false = box30657_9_gram6_left := by decide +kernel

private def box30657_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram0_right 0 0 6 7 (110032231197253) true).map Grid.toRows)
private def box30657_9_gram6_right : Option (Grid 12) := box30657_9_gram6_rightRows.map Grid.ofRows
private theorem box30657_9_gram6_right_eq : splitChild? row30657Orientation.signs box30657_9_gram0_right 0 0 6 7 (110032231197253) true = box30657_9_gram6_right := by decide +kernel

private def box30657_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram6_left.bind (run row30657Orientation.signs 10 0xb073b376b0727386708286b782b742b7b397b276))).map Grid.toRows)
private def box30657_9_gram7_run0 : Option (Grid 12) := box30657_9_gram7_run0Rows.map Grid.ofRows
private theorem box30657_9_gram7_run0_eq : (box30657_9_gram6_left.bind (run row30657Orientation.signs 10 0xb073b376b0727386708286b782b742b7b397b276)) = box30657_9_gram7_run0 := by decide +kernel

private theorem box30657_9_gram7_run : box30657_9_gram6_left.bind (run row30657Orientation.signs 10 0xb073b376b0727386708286b782b742b7b397b276) = box30657_9_gram7_run0 :=
  box30657_9_gram7_run0_eq

private def box30657_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram7_run0 0 0 6 7 (95579760474696) false).map Grid.toRows)
private def box30657_9_gram7_left : Option (Grid 12) := box30657_9_gram7_leftRows.map Grid.ofRows
private theorem box30657_9_gram7_left_eq : splitChild? row30657Orientation.signs box30657_9_gram7_run0 0 0 6 7 (95579760474696) false = box30657_9_gram7_left := by decide +kernel

private def box30657_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_9_gram7_run0 0 0 6 7 (95579760474696) true).map Grid.toRows)
private def box30657_9_gram7_right : Option (Grid 12) := box30657_9_gram7_rightRows.map Grid.ofRows
private theorem box30657_9_gram7_right_eq : splitChild? row30657Orientation.signs box30657_9_gram7_run0 0 0 6 7 (95579760474696) true = box30657_9_gram7_right := by decide +kernel

private def box30657_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram7_left.bind (run row30657Orientation.signs 32 0xa042405150415486a065a0736073507370b240b2a072534185ba75ba53a943a7a287a9b695b654b6b5a6548673866083b073807370b263b973b8a6b786b742b76497b397a68797b6b2766472))).map Grid.toRows)
private def box30657_9_gram8_run0 : Option (Grid 12) := box30657_9_gram8_run0Rows.map Grid.ofRows
private theorem box30657_9_gram8_run0_eq : (box30657_9_gram7_left.bind (run row30657Orientation.signs 32 0xa042405150415486a065a0736073507370b240b2a072534185ba75ba53a943a7a287a9b695b654b6b5a6548673866083b073807370b263b973b8a6b786b742b76497b397a68797b6b2766472)) = box30657_9_gram8_run0 := by decide +kernel

private def box30657_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram8_run0.bind (run row30657Orientation.signs 6 0xa042405150415486a065a073))).map Grid.toRows)
private def box30657_9_gram8_run32 : Option (Grid 12) := box30657_9_gram8_run32Rows.map Grid.ofRows
private theorem box30657_9_gram8_run32_eq : (box30657_9_gram8_run0.bind (run row30657Orientation.signs 6 0xa042405150415486a065a073)) = box30657_9_gram8_run32 := by decide +kernel

private theorem box30657_9_gram8_run : box30657_9_gram7_left.bind (run row30657Orientation.signs 38 0xa042405150415486a065a0736073507370b240b2a072534185ba75ba53a943a7a287a9b695b654b6b5a6548673866083b073807370b263b973b8a6b786b742b76497b397a68797b6b2766472) = box30657_9_gram8_run32 :=
  run_from_eq row30657Orientation.signs 32 6 0xa042405150415486a065a0736073507370b240b2a072534185ba75ba53a943a7a287a9b695b654b6b5a6548673866083b073807370b263b973b8a6b786b742b76497b397a68797b6b2766472 box30657_9_gram8_run0_eq (box30657_9_gram8_run32_eq)

def box30657_9_gram8 : Tree 12 := .close 38 0xa042405150415486a065a0736073507370b240b2a072534185ba75ba53a943a7a287a9b695b654b6b5a6548673866083b073807370b263b973b8a6b786b742b76497b397a68797b6b2766472
private theorem box30657_9_gram8_checked : box30657_9_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box30657_9_gram8_run (by decide +kernel)

private def box30657_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram7_right.bind (run row30657Orientation.signs 32 0x719591757194917491b27162213032a9a386b1756175317571947386538691a561a5a175532085ba75ba63a932a9a9b695b6b5a692a652a6a3869276b165a6b786b7a687528797b67586b576))).map Grid.toRows)
private def box30657_9_gram9_run0 : Option (Grid 12) := box30657_9_gram9_run0Rows.map Grid.ofRows
private theorem box30657_9_gram9_run0_eq : (box30657_9_gram7_right.bind (run row30657Orientation.signs 32 0x719591757194917491b27162213032a9a386b1756175317571947386538691a561a5a175532085ba75ba63a932a9a9b695b6b5a692a652a6a3869276b165a6b786b7a687528797b67586b576)) = box30657_9_gram9_run0 := by decide +kernel

private def box30657_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram9_run0.bind (run row30657Orientation.signs 6 0x719591757194917491b27162))).map Grid.toRows)
private def box30657_9_gram9_run32 : Option (Grid 12) := box30657_9_gram9_run32Rows.map Grid.ofRows
private theorem box30657_9_gram9_run32_eq : (box30657_9_gram9_run0.bind (run row30657Orientation.signs 6 0x719591757194917491b27162)) = box30657_9_gram9_run32 := by decide +kernel

private theorem box30657_9_gram9_run : box30657_9_gram7_right.bind (run row30657Orientation.signs 38 0x719591757194917491b27162213032a9a386b1756175317571947386538691a561a5a175532085ba75ba63a932a9a9b695b6b5a692a652a6a3869276b165a6b786b7a687528797b67586b576) = box30657_9_gram9_run32 :=
  run_from_eq row30657Orientation.signs 32 6 0x719591757194917491b27162213032a9a386b1756175317571947386538691a561a5a175532085ba75ba63a932a9a9b695b6b5a692a652a6a3869276b165a6b786b7a687528797b67586b576 box30657_9_gram9_run0_eq (box30657_9_gram9_run32_eq)

def box30657_9_gram9 : Tree 12 := .close 38 0x719591757194917491b27162213032a9a386b1756175317571947386538691a561a5a175532085ba75ba63a932a9a9b695b6b5a692a652a6a3869276b165a6b786b7a687528797b67586b576
private theorem box30657_9_gram9_checked : box30657_9_gram9.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30657_9_gram9_run (by decide +kernel)

def box30657_9_gram7 : Tree 12 := .split 10 0xb073b376b0727386708286b782b742b7b397b276 6 7 (95579760474696) box30657_9_gram8 box30657_9_gram9
private theorem box30657_9_gram7_checked : box30657_9_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30657_9_gram7_run box30657_9_gram7_left_eq box30657_9_gram7_right_eq box30657_9_gram8_checked box30657_9_gram9_checked

private def box30657_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram6_right.bind (run row30657Orientation.signs 32 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a02130538631868176a0956185817571b4b174a17490a37162a0515021213063a932a931a6b1a561858175a17490637162213031a6a3866185a17581757162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b67586b576))).map Grid.toRows)
private def box30657_9_gram10_run0 : Option (Grid 12) := box30657_9_gram10_run0Rows.map Grid.ofRows
private theorem box30657_9_gram10_run0_eq : (box30657_9_gram6_right.bind (run row30657Orientation.signs 32 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a02130538631868176a0956185817571b4b174a17490a37162a0515021213063a932a931a6b1a561858175a17490637162213031a6a3866185a17581757162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b67586b576)) = box30657_9_gram10_run0 := by decide +kernel

private def box30657_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram10_run0.bind (run row30657Orientation.signs 32 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a02130538631868176a0956185817571b4b174a17490a37162a0515021213063a932a931a6b1a561858175a17490637162213031a6a3866185a17581757162213063a932a9))).map Grid.toRows)
private def box30657_9_gram10_run32 : Option (Grid 12) := box30657_9_gram10_run32Rows.map Grid.ofRows
private theorem box30657_9_gram10_run32_eq : (box30657_9_gram10_run0.bind (run row30657Orientation.signs 32 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a02130538631868176a0956185817571b4b174a17490a37162a0515021213063a932a931a6b1a561858175a17490637162213031a6a3866185a17581757162213063a932a9)) = box30657_9_gram10_run32 := by decide +kernel

private def box30657_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram10_run32.bind (run row30657Orientation.signs 32 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a021305386))).map Grid.toRows)
private def box30657_9_gram10_run64 : Option (Grid 12) := box30657_9_gram10_run64Rows.map Grid.ofRows
private theorem box30657_9_gram10_run64_eq : (box30657_9_gram10_run32.bind (run row30657Orientation.signs 32 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a021305386)) = box30657_9_gram10_run64 := by decide +kernel

private def box30657_9_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_9_gram10_run64.bind (run row30657Orientation.signs 17 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875))).map Grid.toRows)
private def box30657_9_gram10_run96 : Option (Grid 12) := box30657_9_gram10_run96Rows.map Grid.ofRows
private theorem box30657_9_gram10_run96_eq : (box30657_9_gram10_run64.bind (run row30657Orientation.signs 17 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875)) = box30657_9_gram10_run96 := by decide +kernel

private theorem box30657_9_gram10_run : box30657_9_gram6_right.bind (run row30657Orientation.signs 113 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a02130538631868176a0956185817571b4b174a17490a37162a0515021213063a932a931a6b1a561858175a17490637162213031a6a3866185a17581757162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b67586b576) = box30657_9_gram10_run96 :=
  run_from_eq row30657Orientation.signs 32 81 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a02130538631868176a0956185817571b4b174a17490a37162a0515021213063a932a931a6b1a561858175a17490637162213031a6a3866185a17581757162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b67586b576 box30657_9_gram10_run0_eq (run_from_eq row30657Orientation.signs 32 49 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a02130538631868176a0956185817571b4b174a17490a37162a0515021213063a932a931a6b1a561858175a17490637162213031a6a3866185a17581757162213063a932a9 box30657_9_gram10_run32_eq (run_from_eq row30657Orientation.signs 32 17 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a021305386 box30657_9_gram10_run64_eq (box30657_9_gram10_run96_eq)))

def box30657_9_gram10 : Tree 12 := .close 113 0x523053a932a950a9a9b8a3b898b792b7b397a2875287b396b2969276978573859875975492a39853a9b2b3a263725481b26132a02130532063a950a982b781b781a6a38631868176a09573856185b17492a390a37162a032b261a05132a02130538631868176a0956185817571b4b174a17490a37162a0515021213063a932a931a6b1a561858175a17490637162213031a6a3866185a17581757162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b67586b576
private theorem box30657_9_gram10_checked : box30657_9_gram10.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box30657_9_gram10_run (by decide +kernel)

def box30657_9_gram6 : Tree 12 := .split 0 0x0 6 7 (110032231197253) box30657_9_gram7 box30657_9_gram10
private theorem box30657_9_gram6_checked : box30657_9_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_9_gram6_run box30657_9_gram6_left_eq box30657_9_gram6_right_eq box30657_9_gram7_checked box30657_9_gram10_checked

def box30657_9_gram0 : Tree 12 := .split 11 0x817484a7a28771a4a4b782b782ba73a9a4b853967685 6 7 (81127289752140) box30657_9_gram1 box30657_9_gram6
private theorem box30657_9_gram0_checked : box30657_9_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_9_start = true :=
  Tree.checkToFrom_split_eq box30657_9_gram0_run box30657_9_gram0_left_eq box30657_9_gram0_right_eq box30657_9_gram1_checked box30657_9_gram6_checked

def box30657_9 : CoherenceTree 12 := .box box30657_9_gram0

theorem box30657_9_checked : box30657_9.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30657_9_gram0)
    box30657_9_start_eq box30657_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
