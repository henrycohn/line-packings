module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram46_left.bind (run row27658Orientation.signs 9 0x732032107653213032102130321021303270))).map Grid.toRows)
private def box27658_9_gram47_run0 : Option (Grid 12) := box27658_9_gram47_run0Rows.map Grid.ofRows
private theorem box27658_9_gram47_run0_eq : (box27658_9_gram46_left.bind (run row27658Orientation.signs 9 0x732032107653213032102130321021303270)) = box27658_9_gram47_run0 := by decide +kernel

private theorem box27658_9_gram47_run : box27658_9_gram46_left.bind (run row27658Orientation.signs 9 0x732032107653213032102130321021303270) = box27658_9_gram47_run0 :=
  box27658_9_gram47_run0_eq

private def box27658_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram47_run0 0 0 1 7 (-91983619744444) false).map Grid.toRows)
private def box27658_9_gram47_left : Option (Grid 12) := box27658_9_gram47_leftRows.map Grid.ofRows
private theorem box27658_9_gram47_left_eq : splitChild? row27658Orientation.signs box27658_9_gram47_run0 0 0 1 7 (-91983619744444) false = box27658_9_gram47_left := by decide +kernel

private def box27658_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram47_run0 0 0 1 7 (-91983619744444) true).map Grid.toRows)
private def box27658_9_gram47_right : Option (Grid 12) := box27658_9_gram47_rightRows.map Grid.ofRows
private theorem box27658_9_gram47_right_eq : splitChild? row27658Orientation.signs box27658_9_gram47_run0 0 0 1 7 (-91983619744444) true = box27658_9_gram47_right := by decide +kernel

private theorem box27658_9_gram48_run : box27658_9_gram47_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram47_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram47_left

private def box27658_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram47_left 0 0 0 7 (45842348950986) false).map Grid.toRows)
private def box27658_9_gram48_left : Option (Grid 12) := box27658_9_gram48_leftRows.map Grid.ofRows
private theorem box27658_9_gram48_left_eq : splitChild? row27658Orientation.signs box27658_9_gram47_left 0 0 0 7 (45842348950986) false = box27658_9_gram48_left := by decide +kernel

private def box27658_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram47_left 0 0 0 7 (45842348950986) true).map Grid.toRows)
private def box27658_9_gram48_right : Option (Grid 12) := box27658_9_gram48_rightRows.map Grid.ofRows
private theorem box27658_9_gram48_right_eq : splitChild? row27658Orientation.signs box27658_9_gram47_left 0 0 0 7 (45842348950986) true = box27658_9_gram48_right := by decide +kernel

private def box27658_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram48_left.bind (run row27658Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27658_9_gram49_run0 : Option (Grid 12) := box27658_9_gram49_run0Rows.map Grid.ofRows
private theorem box27658_9_gram49_run0_eq : (box27658_9_gram48_left.bind (run row27658Orientation.signs 2 0x73207310)) = box27658_9_gram49_run0 := by decide +kernel

private theorem box27658_9_gram49_run : box27658_9_gram48_left.bind (run row27658Orientation.signs 2 0x73207310) = box27658_9_gram49_run0 :=
  box27658_9_gram49_run0_eq

def box27658_9_gram49 : Tree 12 := .close 2 0x73207310
private theorem box27658_9_gram49_checked : box27658_9_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram49_run (by decide +kernel)

private def box27658_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram48_right.bind (run row27658Orientation.signs 15 0x50713210b384807350736072763253215021213073203210213032707310))).map Grid.toRows)
private def box27658_9_gram50_run0 : Option (Grid 12) := box27658_9_gram50_run0Rows.map Grid.ofRows
private theorem box27658_9_gram50_run0_eq : (box27658_9_gram48_right.bind (run row27658Orientation.signs 15 0x50713210b384807350736072763253215021213073203210213032707310)) = box27658_9_gram50_run0 := by decide +kernel

private theorem box27658_9_gram50_run : box27658_9_gram48_right.bind (run row27658Orientation.signs 15 0x50713210b384807350736072763253215021213073203210213032707310) = box27658_9_gram50_run0 :=
  box27658_9_gram50_run0_eq

private def box27658_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram50_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27658_9_gram50_left : Option (Grid 12) := box27658_9_gram50_leftRows.map Grid.ofRows
private theorem box27658_9_gram50_left_eq : splitChild? row27658Orientation.signs box27658_9_gram50_run0 0 0 1 7 (-103427988558199) false = box27658_9_gram50_left := by decide +kernel

private def box27658_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram50_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27658_9_gram50_right : Option (Grid 12) := box27658_9_gram50_rightRows.map Grid.ofRows
private theorem box27658_9_gram50_right_eq : splitChild? row27658Orientation.signs box27658_9_gram50_run0 0 0 1 7 (-103427988558199) true = box27658_9_gram50_right := by decide +kernel

private def box27658_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram50_left.bind (run row27658Orientation.signs 20 0x649721303210905397409540213090533270954073105310b0838071425170514051547182715071))).map Grid.toRows)
private def box27658_9_gram51_run0 : Option (Grid 12) := box27658_9_gram51_run0Rows.map Grid.ofRows
private theorem box27658_9_gram51_run0_eq : (box27658_9_gram50_left.bind (run row27658Orientation.signs 20 0x649721303210905397409540213090533270954073105310b0838071425170514051547182715071)) = box27658_9_gram51_run0 := by decide +kernel

private theorem box27658_9_gram51_run : box27658_9_gram50_left.bind (run row27658Orientation.signs 20 0x649721303210905397409540213090533270954073105310b0838071425170514051547182715071) = box27658_9_gram51_run0 :=
  box27658_9_gram51_run0_eq

private def box27658_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram51_run0 0 0 0 7 (58616092182558) false).map Grid.toRows)
private def box27658_9_gram51_left : Option (Grid 12) := box27658_9_gram51_leftRows.map Grid.ofRows
private theorem box27658_9_gram51_left_eq : splitChild? row27658Orientation.signs box27658_9_gram51_run0 0 0 0 7 (58616092182558) false = box27658_9_gram51_left := by decide +kernel

private def box27658_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram51_run0 0 0 0 7 (58616092182558) true).map Grid.toRows)
private def box27658_9_gram51_right : Option (Grid 12) := box27658_9_gram51_rightRows.map Grid.ofRows
private theorem box27658_9_gram51_right_eq : splitChild? row27658Orientation.signs box27658_9_gram51_run0 0 0 0 7 (58616092182558) true = box27658_9_gram51_right := by decide +kernel

private def box27658_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram51_left.bind (run row27658Orientation.signs 1 0x5170))).map Grid.toRows)
private def box27658_9_gram52_run0 : Option (Grid 12) := box27658_9_gram52_run0Rows.map Grid.ofRows
private theorem box27658_9_gram52_run0_eq : (box27658_9_gram51_left.bind (run row27658Orientation.signs 1 0x5170)) = box27658_9_gram52_run0 := by decide +kernel

private theorem box27658_9_gram52_run : box27658_9_gram51_left.bind (run row27658Orientation.signs 1 0x5170) = box27658_9_gram52_run0 :=
  box27658_9_gram52_run0_eq

def box27658_9_gram52 : Tree 12 := .close 1 0x5170
private theorem box27658_9_gram52_checked : box27658_9_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram52_run (by decide +kernel)

private def box27658_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram51_right.bind (run row27658Orientation.signs 32 0x659395639562635295326532527121305310321065ba63959265925395625271b6215021954021305310321065bab29690739253b62150219740b5409540213073203210b296b284b184b084819390738073925391526132b281527142515021b690b2909870847092708270b17098409540213073205310321060976094b0848073925390537632527180715021427032709170217097409540732073103210))).map Grid.toRows)
private def box27658_9_gram53_run0 : Option (Grid 12) := box27658_9_gram53_run0Rows.map Grid.ofRows
private theorem box27658_9_gram53_run0_eq : (box27658_9_gram51_right.bind (run row27658Orientation.signs 32 0x659395639562635295326532527121305310321065ba63959265925395625271b6215021954021305310321065bab29690739253b62150219740b5409540213073203210b296b284b184b084819390738073925391526132b281527142515021b690b2909870847092708270b17098409540213073205310321060976094b0848073925390537632527180715021427032709170217097409540732073103210)) = box27658_9_gram53_run0 := by decide +kernel

private def box27658_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram53_run0.bind (run row27658Orientation.signs 32 0x659395639562635295326532527121305310321065ba63959265925395625271b6215021954021305310321065bab29690739253b62150219740b5409540213073203210b296b284b184b084819390738073925391526132b281527142515021))).map Grid.toRows)
private def box27658_9_gram53_run32 : Option (Grid 12) := box27658_9_gram53_run32Rows.map Grid.ofRows
private theorem box27658_9_gram53_run32_eq : (box27658_9_gram53_run0.bind (run row27658Orientation.signs 32 0x659395639562635295326532527121305310321065ba63959265925395625271b6215021954021305310321065bab29690739253b62150219740b5409540213073203210b296b284b184b084819390738073925391526132b281527142515021)) = box27658_9_gram53_run32 := by decide +kernel

private def box27658_9_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram53_run32.bind (run row27658Orientation.signs 16 0x659395639562635295326532527121305310321065ba63959265925395625271))).map Grid.toRows)
private def box27658_9_gram53_run64 : Option (Grid 12) := box27658_9_gram53_run64Rows.map Grid.ofRows
private theorem box27658_9_gram53_run64_eq : (box27658_9_gram53_run32.bind (run row27658Orientation.signs 16 0x659395639562635295326532527121305310321065ba63959265925395625271)) = box27658_9_gram53_run64 := by decide +kernel

private theorem box27658_9_gram53_run : box27658_9_gram51_right.bind (run row27658Orientation.signs 80 0x659395639562635295326532527121305310321065ba63959265925395625271b6215021954021305310321065bab29690739253b62150219740b5409540213073203210b296b284b184b084819390738073925391526132b281527142515021b690b2909870847092708270b17098409540213073205310321060976094b0848073925390537632527180715021427032709170217097409540732073103210) = box27658_9_gram53_run64 :=
  run_from_eq row27658Orientation.signs 32 48 0x659395639562635295326532527121305310321065ba63959265925395625271b6215021954021305310321065bab29690739253b62150219740b5409540213073203210b296b284b184b084819390738073925391526132b281527142515021b690b2909870847092708270b17098409540213073205310321060976094b0848073925390537632527180715021427032709170217097409540732073103210 box27658_9_gram53_run0_eq (run_from_eq row27658Orientation.signs 32 16 0x659395639562635295326532527121305310321065ba63959265925395625271b6215021954021305310321065bab29690739253b62150219740b5409540213073203210b296b284b184b084819390738073925391526132b281527142515021 box27658_9_gram53_run32_eq (box27658_9_gram53_run64_eq))

def box27658_9_gram53 : Tree 12 := .close 80 0x659395639562635295326532527121305310321065ba63959265925395625271b6215021954021305310321065bab29690739253b62150219740b5409540213073203210b296b284b184b084819390738073925391526132b281527142515021b690b2909870847092708270b17098409540213073205310321060976094b0848073925390537632527180715021427032709170217097409540732073103210
private theorem box27658_9_gram53_checked : box27658_9_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram53_run (by decide +kernel)

def box27658_9_gram51 : Tree 12 := .split 20 0x649721303210905397409540213090533270954073105310b0838071425170514051547182715071 0 7 (58616092182558) box27658_9_gram52 box27658_9_gram53
private theorem box27658_9_gram51_checked : box27658_9_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram51_run box27658_9_gram51_left_eq box27658_9_gram51_right_eq box27658_9_gram52_checked box27658_9_gram53_checked

private def box27658_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram50_right.bind (run row27658Orientation.signs 32 0x21b8b296b18481939873827391739253b152b621987095703270917097409540b14021307320731053103210b296b284b084925390536132b28142517051405195415021b690b29084703270b1709170974095402130731053105210b084b083827380736032547150714071705132707310))).map Grid.toRows)
private def box27658_9_gram54_run0 : Option (Grid 12) := box27658_9_gram54_run0Rows.map Grid.ofRows
private theorem box27658_9_gram54_run0_eq : (box27658_9_gram50_right.bind (run row27658Orientation.signs 32 0x21b8b296b18481939873827391739253b152b621987095703270917097409540b14021307320731053103210b296b284b084925390536132b28142517051405195415021b690b29084703270b1709170974095402130731053105210b084b083827380736032547150714071705132707310)) = box27658_9_gram54_run0 := by decide +kernel

private def box27658_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram54_run0.bind (run row27658Orientation.signs 25 0x21b8b296b18481939873827391739253b152b621987095703270917097409540b14021307320731053103210b296b284b084))).map Grid.toRows)
private def box27658_9_gram54_run32 : Option (Grid 12) := box27658_9_gram54_run32Rows.map Grid.ofRows
private theorem box27658_9_gram54_run32_eq : (box27658_9_gram54_run0.bind (run row27658Orientation.signs 25 0x21b8b296b18481939873827391739253b152b621987095703270917097409540b14021307320731053103210b296b284b084)) = box27658_9_gram54_run32 := by decide +kernel

private theorem box27658_9_gram54_run : box27658_9_gram50_right.bind (run row27658Orientation.signs 57 0x21b8b296b18481939873827391739253b152b621987095703270917097409540b14021307320731053103210b296b284b084925390536132b28142517051405195415021b690b29084703270b1709170974095402130731053105210b084b083827380736032547150714071705132707310) = box27658_9_gram54_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x21b8b296b18481939873827391739253b152b621987095703270917097409540b14021307320731053103210b296b284b084925390536132b28142517051405195415021b690b29084703270b1709170974095402130731053105210b084b083827380736032547150714071705132707310 box27658_9_gram54_run0_eq (box27658_9_gram54_run32_eq)

def box27658_9_gram54 : Tree 12 := .close 57 0x21b8b296b18481939873827391739253b152b621987095703270917097409540b14021307320731053103210b296b284b084925390536132b28142517051405195415021b690b29084703270b1709170974095402130731053105210b084b083827380736032547150714071705132707310
private theorem box27658_9_gram54_checked : box27658_9_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram54_run (by decide +kernel)

def box27658_9_gram50 : Tree 12 := .split 15 0x50713210b384807350736072763253215021213073203210213032707310 1 7 (-103427988558199) box27658_9_gram51 box27658_9_gram54
private theorem box27658_9_gram50_checked : box27658_9_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram50_run box27658_9_gram50_left_eq box27658_9_gram50_right_eq box27658_9_gram51_checked box27658_9_gram54_checked

def box27658_9_gram48 : Tree 12 := .split 0 0x0 0 7 (45842348950986) box27658_9_gram49 box27658_9_gram50
private theorem box27658_9_gram48_checked : box27658_9_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram48_run box27658_9_gram48_left_eq box27658_9_gram48_right_eq box27658_9_gram49_checked box27658_9_gram50_checked

private def box27658_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram47_right.bind (run row27658Orientation.signs 14 0x51707130732032105071703150217130213073105073703132707310))).map Grid.toRows)
private def box27658_9_gram55_run0 : Option (Grid 12) := box27658_9_gram55_run0Rows.map Grid.ofRows
private theorem box27658_9_gram55_run0_eq : (box27658_9_gram47_right.bind (run row27658Orientation.signs 14 0x51707130732032105071703150217130213073105073703132707310)) = box27658_9_gram55_run0 := by decide +kernel

private theorem box27658_9_gram55_run : box27658_9_gram47_right.bind (run row27658Orientation.signs 14 0x51707130732032105071703150217130213073105073703132707310) = box27658_9_gram55_run0 :=
  box27658_9_gram55_run0_eq

def box27658_9_gram55 : Tree 12 := .close 14 0x51707130732032105071703150217130213073105073703132707310
private theorem box27658_9_gram55_checked : box27658_9_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram55_run (by decide +kernel)

def box27658_9_gram47 : Tree 12 := .split 9 0x732032107653213032102130321021303270 1 7 (-91983619744444) box27658_9_gram48 box27658_9_gram55
theorem box27658_9_gram47_checked : box27658_9_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram47_run box27658_9_gram47_left_eq box27658_9_gram47_right_eq box27658_9_gram48_checked box27658_9_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
