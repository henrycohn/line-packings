module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box30331_0_start : Option (Grid 12) := box30331_0_startRows.map Grid.ofRows
private theorem box30331_0_start_eq : (some (angleStart row30331Pattern row30331Cuts (203787883138514, 205265626766245))) = box30331_0_start := by decide +kernel

private def box30331_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_0_start.bind (run row30331Orientation.signs 32 0x219731b47193b391312043b8219731b47193b391312043b8219731b47193b391312043b831b42193b3913270312043b831b421937032b3913270312043b831b421937032b3913270312043b821937032b39132703120b6a861a82197a8949184719364a9329792a6a9b481b461a481b9a9b864a8549863984397a276a1b491b474938753))).map Grid.toRows)
private def box30331_0_gram0_run0 : Option (Grid 12) := box30331_0_gram0_run0Rows.map Grid.ofRows
private theorem box30331_0_gram0_run0_eq : (box30331_0_start.bind (run row30331Orientation.signs 32 0x219731b47193b391312043b8219731b47193b391312043b8219731b47193b391312043b831b42193b3913270312043b831b421937032b3913270312043b831b421937032b3913270312043b821937032b39132703120b6a861a82197a8949184719364a9329792a6a9b481b461a481b9a9b864a8549863984397a276a1b491b474938753)) = box30331_0_gram0_run0 := by decide +kernel

private def box30331_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_0_gram0_run0.bind (run row30331Orientation.signs 32 0x219731b47193b391312043b8219731b47193b391312043b8219731b47193b391312043b831b42193b3913270312043b831b421937032b3913270312043b831b421937032))).map Grid.toRows)
private def box30331_0_gram0_run32 : Option (Grid 12) := box30331_0_gram0_run32Rows.map Grid.ofRows
private theorem box30331_0_gram0_run32_eq : (box30331_0_gram0_run0.bind (run row30331Orientation.signs 32 0x219731b47193b391312043b8219731b47193b391312043b8219731b47193b391312043b831b42193b3913270312043b831b421937032b3913270312043b831b421937032)) = box30331_0_gram0_run32 := by decide +kernel

private def box30331_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_0_gram0_run32.bind (run row30331Orientation.signs 2 0x219731b4))).map Grid.toRows)
private def box30331_0_gram0_run64 : Option (Grid 12) := box30331_0_gram0_run64Rows.map Grid.ofRows
private theorem box30331_0_gram0_run64_eq : (box30331_0_gram0_run32.bind (run row30331Orientation.signs 2 0x219731b4)) = box30331_0_gram0_run64 := by decide +kernel

private theorem box30331_0_gram0_run : box30331_0_start.bind (run row30331Orientation.signs 66 0x219731b47193b391312043b8219731b47193b391312043b8219731b47193b391312043b831b42193b3913270312043b831b421937032b3913270312043b831b421937032b3913270312043b821937032b39132703120b6a861a82197a8949184719364a9329792a6a9b481b461a481b9a9b864a8549863984397a276a1b491b474938753) = box30331_0_gram0_run64 :=
  run_from_eq row30331Orientation.signs 32 34 0x219731b47193b391312043b8219731b47193b391312043b8219731b47193b391312043b831b42193b3913270312043b831b421937032b3913270312043b831b421937032b3913270312043b821937032b39132703120b6a861a82197a8949184719364a9329792a6a9b481b461a481b9a9b864a8549863984397a276a1b491b474938753 box30331_0_gram0_run0_eq (run_from_eq row30331Orientation.signs 32 2 0x219731b47193b391312043b8219731b47193b391312043b8219731b47193b391312043b831b42193b3913270312043b831b421937032b3913270312043b831b421937032 box30331_0_gram0_run32_eq (box30331_0_gram0_run64_eq))

private def box30331_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_0_gram0_run64 0 0 4 7 (-83551766265231) false).map Grid.toRows)
private def box30331_0_gram0_left : Option (Grid 12) := box30331_0_gram0_leftRows.map Grid.ofRows
private theorem box30331_0_gram0_left_eq : splitChild? row30331Orientation.signs box30331_0_gram0_run64 0 0 4 7 (-83551766265231) false = box30331_0_gram0_left := by decide +kernel

private def box30331_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_0_gram0_run64 0 0 4 7 (-83551766265231) true).map Grid.toRows)
private def box30331_0_gram0_right : Option (Grid 12) := box30331_0_gram0_rightRows.map Grid.ofRows
private theorem box30331_0_gram0_right_eq : splitChild? row30331Orientation.signs box30331_0_gram0_run64 0 0 4 7 (-83551766265231) true = box30331_0_gram0_right := by decide +kernel

private def box30331_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_0_gram0_left.bind (run row30331Orientation.signs 2 0x43b8b374))).map Grid.toRows)
private def box30331_0_gram1_run0 : Option (Grid 12) := box30331_0_gram1_run0Rows.map Grid.ofRows
private theorem box30331_0_gram1_run0_eq : (box30331_0_gram0_left.bind (run row30331Orientation.signs 2 0x43b8b374)) = box30331_0_gram1_run0 := by decide +kernel

private theorem box30331_0_gram1_run : box30331_0_gram0_left.bind (run row30331Orientation.signs 2 0x43b8b374) = box30331_0_gram1_run0 :=
  box30331_0_gram1_run0_eq

private def box30331_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_0_gram1_run0 0 0 4 7 (-118522710360892) false).map Grid.toRows)
private def box30331_0_gram1_left : Option (Grid 12) := box30331_0_gram1_leftRows.map Grid.ofRows
private theorem box30331_0_gram1_left_eq : splitChild? row30331Orientation.signs box30331_0_gram1_run0 0 0 4 7 (-118522710360892) false = box30331_0_gram1_left := by decide +kernel

private def box30331_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_0_gram1_run0 0 0 4 7 (-118522710360892) true).map Grid.toRows)
private def box30331_0_gram1_right : Option (Grid 12) := box30331_0_gram1_rightRows.map Grid.ofRows
private theorem box30331_0_gram1_right_eq : splitChild? row30331Orientation.signs box30331_0_gram1_run0 0 0 4 7 (-118522710360892) true = box30331_0_gram1_right := by decide +kernel

private def box30331_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_0_gram1_left.bind (run row30331Orientation.signs 29 0x91626132329192319321213031203210639732972197927631b46394719397436152213093b863b843b876a865a8a58787b471b431b476a4b374))).map Grid.toRows)
private def box30331_0_gram2_run0 : Option (Grid 12) := box30331_0_gram2_run0Rows.map Grid.ofRows
private theorem box30331_0_gram2_run0_eq : (box30331_0_gram1_left.bind (run row30331Orientation.signs 29 0x91626132329192319321213031203210639732972197927631b46394719397436152213093b863b843b876a865a8a58787b471b431b476a4b374)) = box30331_0_gram2_run0 := by decide +kernel

private theorem box30331_0_gram2_run : box30331_0_gram1_left.bind (run row30331Orientation.signs 29 0x91626132329192319321213031203210639732972197927631b46394719397436152213093b863b843b876a865a8a58787b471b431b476a4b374) = box30331_0_gram2_run0 :=
  box30331_0_gram2_run0_eq

def box30331_0_gram2 : Tree 12 := .close 29 0x91626132329192319321213031203210639732972197927631b46394719397436152213093b863b843b876a865a8a58787b471b431b476a4b374
private theorem box30331_0_gram2_checked : box30331_0_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_0_gram2_run (by decide +kernel)

private def box30331_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_0_gram1_right.bind (run row30331Orientation.signs 20 0x43212130321042a731972197a29671b471549243435142515431312054b73297219742a697b471a4))).map Grid.toRows)
private def box30331_0_gram3_run0 : Option (Grid 12) := box30331_0_gram3_run0Rows.map Grid.ofRows
private theorem box30331_0_gram3_run0_eq : (box30331_0_gram1_right.bind (run row30331Orientation.signs 20 0x43212130321042a731972197a29671b471549243435142515431312054b73297219742a697b471a4)) = box30331_0_gram3_run0 := by decide +kernel

private theorem box30331_0_gram3_run : box30331_0_gram1_right.bind (run row30331Orientation.signs 20 0x43212130321042a731972197a29671b471549243435142515431312054b73297219742a697b471a4) = box30331_0_gram3_run0 :=
  box30331_0_gram3_run0_eq

def box30331_0_gram3 : Tree 12 := .close 20 0x43212130321042a731972197a29671b471549243435142515431312054b73297219742a697b471a4
private theorem box30331_0_gram3_checked : box30331_0_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box30331_0_gram3_run (by decide +kernel)

def box30331_0_gram1 : Tree 12 := .split 2 0x43b8b374 4 7 (-118522710360892) box30331_0_gram2 box30331_0_gram3
private theorem box30331_0_gram1_checked : box30331_0_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_0_gram1_run box30331_0_gram1_left_eq box30331_0_gram1_right_eq box30331_0_gram2_checked box30331_0_gram3_checked

private def box30331_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_0_gram0_right.bind (run row30331Orientation.signs 13 0x5473435153415431312043b854b73197219771a47193b3913120))).map Grid.toRows)
private def box30331_0_gram4_run0 : Option (Grid 12) := box30331_0_gram4_run0Rows.map Grid.ofRows
private theorem box30331_0_gram4_run0_eq : (box30331_0_gram0_right.bind (run row30331Orientation.signs 13 0x5473435153415431312043b854b73197219771a47193b3913120)) = box30331_0_gram4_run0 := by decide +kernel

private theorem box30331_0_gram4_run : box30331_0_gram0_right.bind (run row30331Orientation.signs 13 0x5473435153415431312043b854b73197219771a47193b3913120) = box30331_0_gram4_run0 :=
  box30331_0_gram4_run0_eq

def box30331_0_gram4 : Tree 12 := .close 13 0x5473435153415431312043b854b73197219771a47193b3913120
private theorem box30331_0_gram4_checked : box30331_0_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box30331_0_gram4_run (by decide +kernel)

def box30331_0_gram0 : Tree 12 := .split 66 0x219731b47193b391312043b8219731b47193b391312043b8219731b47193b391312043b831b42193b3913270312043b831b421937032b3913270312043b831b421937032b3913270312043b821937032b39132703120b6a861a82197a8949184719364a9329792a6a9b481b461a481b9a9b864a8549863984397a276a1b491b474938753 4 7 (-83551766265231) box30331_0_gram1 box30331_0_gram4
private theorem box30331_0_gram0_checked : box30331_0_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_0_start = true :=
  Tree.checkToFrom_split_eq box30331_0_gram0_run box30331_0_gram0_left_eq box30331_0_gram0_right_eq box30331_0_gram1_checked box30331_0_gram4_checked

def box30331_0 : CoherenceTree 12 := .box box30331_0_gram0

theorem box30331_0_checked : box30331_0.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box30331_0_gram0)
    box30331_0_start_eq box30331_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
