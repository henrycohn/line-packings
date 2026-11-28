module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds

/-! # Gram checks for row 27970 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram41_right.bind (run row27970Orientation.signs 2 0x98b3b093))).map Grid.toRows)
private def box27970_15_gram59_run0 : Option (Grid 12) := box27970_15_gram59_run0Rows.map Grid.ofRows
private theorem box27970_15_gram59_run0_eq : (box27970_15_gram41_right.bind (run row27970Orientation.signs 2 0x98b3b093)) = box27970_15_gram59_run0 := by decide +kernel

private theorem box27970_15_gram59_run : box27970_15_gram41_right.bind (run row27970Orientation.signs 2 0x98b3b093) = box27970_15_gram59_run0 :=
  box27970_15_gram59_run0_eq

private def box27970_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram59_run0 0 0 1 11 (50899150641365) false).map Grid.toRows)
private def box27970_15_gram59_left : Option (Grid 12) := box27970_15_gram59_leftRows.map Grid.ofRows
private theorem box27970_15_gram59_left_eq : splitChild? row27970Orientation.signs box27970_15_gram59_run0 0 0 1 11 (50899150641365) false = box27970_15_gram59_left := by decide +kernel

private def box27970_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram59_run0 0 0 1 11 (50899150641365) true).map Grid.toRows)
private def box27970_15_gram59_right : Option (Grid 12) := box27970_15_gram59_rightRows.map Grid.ofRows
private theorem box27970_15_gram59_right_eq : splitChild? row27970Orientation.signs box27970_15_gram59_run0 0 0 1 11 (50899150641365) true = box27970_15_gram59_right := by decide +kernel

private def box27970_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram59_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451))).map Grid.toRows)
private def box27970_15_gram60_run0 : Option (Grid 12) := box27970_15_gram60_run0Rows.map Grid.ofRows
private theorem box27970_15_gram60_run0_eq : (box27970_15_gram59_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451)) = box27970_15_gram60_run0 := by decide +kernel

private theorem box27970_15_gram60_run : box27970_15_gram59_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451) = box27970_15_gram60_run0 :=
  box27970_15_gram60_run0_eq

private def box27970_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram60_run0 0 0 3 11 (-86070898733552) false).map Grid.toRows)
private def box27970_15_gram60_left : Option (Grid 12) := box27970_15_gram60_leftRows.map Grid.ofRows
private theorem box27970_15_gram60_left_eq : splitChild? row27970Orientation.signs box27970_15_gram60_run0 0 0 3 11 (-86070898733552) false = box27970_15_gram60_left := by decide +kernel

private def box27970_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram60_run0 0 0 3 11 (-86070898733552) true).map Grid.toRows)
private def box27970_15_gram60_right : Option (Grid 12) := box27970_15_gram60_rightRows.map Grid.ofRows
private theorem box27970_15_gram60_right_eq : splitChild? row27970Orientation.signs box27970_15_gram60_run0 0 0 3 11 (-86070898733552) true = box27970_15_gram60_right := by decide +kernel

private def box27970_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram60_left.bind (run row27970Orientation.signs 8 0xb28121b061b88193b27198b391b3b031))).map Grid.toRows)
private def box27970_15_gram61_run0 : Option (Grid 12) := box27970_15_gram61_run0Rows.map Grid.ofRows
private theorem box27970_15_gram61_run0_eq : (box27970_15_gram60_left.bind (run row27970Orientation.signs 8 0xb28121b061b88193b27198b391b3b031)) = box27970_15_gram61_run0 := by decide +kernel

private theorem box27970_15_gram61_run : box27970_15_gram60_left.bind (run row27970Orientation.signs 8 0xb28121b061b88193b27198b391b3b031) = box27970_15_gram61_run0 :=
  box27970_15_gram61_run0_eq

private def box27970_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram61_run0 0 0 1 11 (40387761297483) false).map Grid.toRows)
private def box27970_15_gram61_left : Option (Grid 12) := box27970_15_gram61_leftRows.map Grid.ofRows
private theorem box27970_15_gram61_left_eq : splitChild? row27970Orientation.signs box27970_15_gram61_run0 0 0 1 11 (40387761297483) false = box27970_15_gram61_left := by decide +kernel

private def box27970_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram61_run0 0 0 1 11 (40387761297483) true).map Grid.toRows)
private def box27970_15_gram61_right : Option (Grid 12) := box27970_15_gram61_rightRows.map Grid.ofRows
private theorem box27970_15_gram61_right_eq : splitChild? row27970Orientation.signs box27970_15_gram61_run0 0 0 1 11 (40387761297483) true = box27970_15_gram61_right := by decide +kernel

private def box27970_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram61_left.bind (run row27970Orientation.signs 32 0x32b992b692b396839283b263637273b132b176818271b261762161b021b0b210321063b971b461b3968360b2637276b173b132b1b7817681b26161b021b0b210321063b973b896b471b494b343b1b781b281b451b03121b0b210))).map Grid.toRows)
private def box27970_15_gram62_run0 : Option (Grid 12) := box27970_15_gram62_run0Rows.map Grid.ofRows
private theorem box27970_15_gram62_run0_eq : (box27970_15_gram61_left.bind (run row27970Orientation.signs 32 0x32b992b692b396839283b263637273b132b176818271b261762161b021b0b210321063b971b461b3968360b2637276b173b132b1b7817681b26161b021b0b210321063b973b896b471b494b343b1b781b281b451b03121b0b210)) = box27970_15_gram62_run0 := by decide +kernel

private def box27970_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram62_run0.bind (run row27970Orientation.signs 13 0x32b992b692b396839283b263637273b132b176818271b2617621))).map Grid.toRows)
private def box27970_15_gram62_run32 : Option (Grid 12) := box27970_15_gram62_run32Rows.map Grid.ofRows
private theorem box27970_15_gram62_run32_eq : (box27970_15_gram62_run0.bind (run row27970Orientation.signs 13 0x32b992b692b396839283b263637273b132b176818271b2617621)) = box27970_15_gram62_run32 := by decide +kernel

private theorem box27970_15_gram62_run : box27970_15_gram61_left.bind (run row27970Orientation.signs 45 0x32b992b692b396839283b263637273b132b176818271b261762161b021b0b210321063b971b461b3968360b2637276b173b132b1b7817681b26161b021b0b210321063b973b896b471b494b343b1b781b281b451b03121b0b210) = box27970_15_gram62_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0x32b992b692b396839283b263637273b132b176818271b261762161b021b0b210321063b971b461b3968360b2637276b173b132b1b7817681b26161b021b0b210321063b973b896b471b494b343b1b781b281b451b03121b0b210 box27970_15_gram62_run0_eq (box27970_15_gram62_run32_eq)

def box27970_15_gram62 : Tree 12 := .close 45 0x32b992b692b396839283b263637273b132b176818271b261762161b021b0b210321063b971b461b3968360b2637276b173b132b1b7817681b26161b021b0b210321063b973b896b471b494b343b1b781b281b451b03121b0b210
private theorem box27970_15_gram62_checked : box27970_15_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram62_run (by decide +kernel)

private def box27970_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram61_right.bind (run row27970Orientation.signs 32 0x63727362763232b17681b261762161b021b0321063b971b4819396836372607276b173b132b170b1b781b26161b021b0b210321063b973b861b896b471b491b3b781b281b451b03121b0))).map Grid.toRows)
private def box27970_15_gram63_run0 : Option (Grid 12) := box27970_15_gram63_run0Rows.map Grid.ofRows
private theorem box27970_15_gram63_run0_eq : (box27970_15_gram61_right.bind (run row27970Orientation.signs 32 0x63727362763232b17681b261762161b021b0321063b971b4819396836372607276b173b132b170b1b781b26161b021b0b210321063b973b861b896b471b491b3b781b281b451b03121b0)) = box27970_15_gram63_run0 := by decide +kernel

private def box27970_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram63_run0.bind (run row27970Orientation.signs 5 0x63727362763232b17681))).map Grid.toRows)
private def box27970_15_gram63_run32 : Option (Grid 12) := box27970_15_gram63_run32Rows.map Grid.ofRows
private theorem box27970_15_gram63_run32_eq : (box27970_15_gram63_run0.bind (run row27970Orientation.signs 5 0x63727362763232b17681)) = box27970_15_gram63_run32 := by decide +kernel

private theorem box27970_15_gram63_run : box27970_15_gram61_right.bind (run row27970Orientation.signs 37 0x63727362763232b17681b261762161b021b0321063b971b4819396836372607276b173b132b170b1b781b26161b021b0b210321063b973b861b896b471b491b3b781b281b451b03121b0) = box27970_15_gram63_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0x63727362763232b17681b261762161b021b0321063b971b4819396836372607276b173b132b170b1b781b26161b021b0b210321063b973b861b896b471b491b3b781b281b451b03121b0 box27970_15_gram63_run0_eq (box27970_15_gram63_run32_eq)

def box27970_15_gram63 : Tree 12 := .close 37 0x63727362763232b17681b261762161b021b0321063b971b4819396836372607276b173b132b170b1b781b26161b021b0b210321063b973b861b896b471b491b3b781b281b451b03121b0
private theorem box27970_15_gram63_checked : box27970_15_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram63_run (by decide +kernel)

def box27970_15_gram61 : Tree 12 := .split 8 0xb28121b061b88193b27198b391b3b031 1 11 (40387761297483) box27970_15_gram62 box27970_15_gram63
private theorem box27970_15_gram61_checked : box27970_15_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram61_run box27970_15_gram61_left_eq box27970_15_gram61_right_eq box27970_15_gram62_checked box27970_15_gram63_checked

private def box27970_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram60_right.bind (run row27970Orientation.signs 19 0xb28121b0b21071b4b781b28121b0b21071b4b45343b1b781b27161b3819321b063b891b3b031))).map Grid.toRows)
private def box27970_15_gram64_run0 : Option (Grid 12) := box27970_15_gram64_run0Rows.map Grid.ofRows
private theorem box27970_15_gram64_run0_eq : (box27970_15_gram60_right.bind (run row27970Orientation.signs 19 0xb28121b0b21071b4b781b28121b0b21071b4b45343b1b781b27161b3819321b063b891b3b031)) = box27970_15_gram64_run0 := by decide +kernel

private theorem box27970_15_gram64_run : box27970_15_gram60_right.bind (run row27970Orientation.signs 19 0xb28121b0b21071b4b781b28121b0b21071b4b45343b1b781b27161b3819321b063b891b3b031) = box27970_15_gram64_run0 :=
  box27970_15_gram64_run0_eq

private def box27970_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram64_run0 0 0 1 11 (40387761297483) false).map Grid.toRows)
private def box27970_15_gram64_left : Option (Grid 12) := box27970_15_gram64_leftRows.map Grid.ofRows
private theorem box27970_15_gram64_left_eq : splitChild? row27970Orientation.signs box27970_15_gram64_run0 0 0 1 11 (40387761297483) false = box27970_15_gram64_left := by decide +kernel

private def box27970_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram64_run0 0 0 1 11 (40387761297483) true).map Grid.toRows)
private def box27970_15_gram64_right : Option (Grid 12) := box27970_15_gram64_rightRows.map Grid.ofRows
private theorem box27970_15_gram64_right_eq : splitChild? row27970Orientation.signs box27970_15_gram64_run0 0 0 1 11 (40387761297483) true = box27970_15_gram64_right := by decide +kernel

private def box27970_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram64_left.bind (run row27970Orientation.signs 32 0x7362763273b132b1b78176818671b2617621632161b021306320b210321063b932b671b48193968360b2637273b132b160b1b7817681b26161b02130b210321071b491b3b45376b153b143b132b1b781b271b451b03161b021b0b210))).map Grid.toRows)
private def box27970_15_gram65_run0 : Option (Grid 12) := box27970_15_gram65_run0Rows.map Grid.ofRows
private theorem box27970_15_gram65_run0_eq : (box27970_15_gram64_left.bind (run row27970Orientation.signs 32 0x7362763273b132b1b78176818671b2617621632161b021306320b210321063b932b671b48193968360b2637273b132b160b1b7817681b26161b02130b210321071b491b3b45376b153b143b132b1b781b271b451b03161b021b0b210)) = box27970_15_gram65_run0 := by decide +kernel

private def box27970_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram65_run0.bind (run row27970Orientation.signs 14 0x7362763273b132b1b78176818671b2617621632161b021306320b210))).map Grid.toRows)
private def box27970_15_gram65_run32 : Option (Grid 12) := box27970_15_gram65_run32Rows.map Grid.ofRows
private theorem box27970_15_gram65_run32_eq : (box27970_15_gram65_run0.bind (run row27970Orientation.signs 14 0x7362763273b132b1b78176818671b2617621632161b021306320b210)) = box27970_15_gram65_run32 := by decide +kernel

private theorem box27970_15_gram65_run : box27970_15_gram64_left.bind (run row27970Orientation.signs 46 0x7362763273b132b1b78176818671b2617621632161b021306320b210321063b932b671b48193968360b2637273b132b160b1b7817681b26161b02130b210321071b491b3b45376b153b143b132b1b781b271b451b03161b021b0b210) = box27970_15_gram65_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x7362763273b132b1b78176818671b2617621632161b021306320b210321063b932b671b48193968360b2637273b132b160b1b7817681b26161b02130b210321071b491b3b45376b153b143b132b1b781b271b451b03161b021b0b210 box27970_15_gram65_run0_eq (box27970_15_gram65_run32_eq)

def box27970_15_gram65 : Tree 12 := .close 46 0x7362763273b132b1b78176818671b2617621632161b021306320b210321063b932b671b48193968360b2637273b132b160b1b7817681b26161b02130b210321071b491b3b45376b153b143b132b1b781b271b451b03161b021b0b210
private theorem box27970_15_gram65_checked : box27970_15_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram65_run (by decide +kernel)

private def box27970_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram64_right.bind (run row27970Orientation.signs 32 0x7162613232b17681b261632161b02130321063b961b832b68193968360b2637273b132b17681b261762161b021b0b210321073b861b871b491b376b1b781b281b451b03121b0))).map Grid.toRows)
private def box27970_15_gram66_run0 : Option (Grid 12) := box27970_15_gram66_run0Rows.map Grid.ofRows
private theorem box27970_15_gram66_run0_eq : (box27970_15_gram64_right.bind (run row27970Orientation.signs 32 0x7162613232b17681b261632161b02130321063b961b832b68193968360b2637273b132b17681b261762161b021b0b210321073b861b871b491b376b1b781b281b451b03121b0)) = box27970_15_gram66_run0 := by decide +kernel

private def box27970_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram66_run0.bind (run row27970Orientation.signs 3 0x7162613232b1))).map Grid.toRows)
private def box27970_15_gram66_run32 : Option (Grid 12) := box27970_15_gram66_run32Rows.map Grid.ofRows
private theorem box27970_15_gram66_run32_eq : (box27970_15_gram66_run0.bind (run row27970Orientation.signs 3 0x7162613232b1)) = box27970_15_gram66_run32 := by decide +kernel

private theorem box27970_15_gram66_run : box27970_15_gram64_right.bind (run row27970Orientation.signs 35 0x7162613232b17681b261632161b02130321063b961b832b68193968360b2637273b132b17681b261762161b021b0b210321073b861b871b491b376b1b781b281b451b03121b0) = box27970_15_gram66_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x7162613232b17681b261632161b02130321063b961b832b68193968360b2637273b132b17681b261762161b021b0b210321073b861b871b491b376b1b781b281b451b03121b0 box27970_15_gram66_run0_eq (box27970_15_gram66_run32_eq)

def box27970_15_gram66 : Tree 12 := .close 35 0x7162613232b17681b261632161b02130321063b961b832b68193968360b2637273b132b17681b261762161b021b0b210321073b861b871b491b376b1b781b281b451b03121b0
private theorem box27970_15_gram66_checked : box27970_15_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram66_run (by decide +kernel)

def box27970_15_gram64 : Tree 12 := .split 19 0xb28121b0b21071b4b781b28121b0b21071b4b45343b1b781b27161b3819321b063b891b3b031 1 11 (40387761297483) box27970_15_gram65 box27970_15_gram66
private theorem box27970_15_gram64_checked : box27970_15_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram64_run box27970_15_gram64_left_eq box27970_15_gram64_right_eq box27970_15_gram65_checked box27970_15_gram66_checked

def box27970_15_gram60 : Tree 12 := .split 5 0x437191b873b1b781b451 3 11 (-86070898733552) box27970_15_gram61 box27970_15_gram64
private theorem box27970_15_gram60_checked : box27970_15_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram60_run box27970_15_gram60_left_eq box27970_15_gram60_right_eq box27970_15_gram61_checked box27970_15_gram64_checked

private def box27970_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram59_right.bind (run row27970Orientation.signs 8 0x321021b091b8b27481b3b781b451b031))).map Grid.toRows)
private def box27970_15_gram67_run0 : Option (Grid 12) := box27970_15_gram67_run0Rows.map Grid.ofRows
private theorem box27970_15_gram67_run0_eq : (box27970_15_gram59_right.bind (run row27970Orientation.signs 8 0x321021b091b8b27481b3b781b451b031)) = box27970_15_gram67_run0 := by decide +kernel

private theorem box27970_15_gram67_run : box27970_15_gram59_right.bind (run row27970Orientation.signs 8 0x321021b091b8b27481b3b781b451b031) = box27970_15_gram67_run0 :=
  box27970_15_gram67_run0_eq

private def box27970_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram67_run0 0 0 3 11 (-86070898733552) false).map Grid.toRows)
private def box27970_15_gram67_left : Option (Grid 12) := box27970_15_gram67_leftRows.map Grid.ofRows
private theorem box27970_15_gram67_left_eq : splitChild? row27970Orientation.signs box27970_15_gram67_run0 0 0 3 11 (-86070898733552) false = box27970_15_gram67_left := by decide +kernel

private def box27970_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram67_run0 0 0 3 11 (-86070898733552) true).map Grid.toRows)
private def box27970_15_gram67_right : Option (Grid 12) := box27970_15_gram67_rightRows.map Grid.ofRows
private theorem box27970_15_gram67_right_eq : splitChild? row27970Orientation.signs box27970_15_gram67_run0 0 0 3 11 (-86070898733552) true = box27970_15_gram67_right := by decide +kernel

private def box27970_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram67_left.bind (run row27970Orientation.signs 6 0x8193928398b382b391b3b031))).map Grid.toRows)
private def box27970_15_gram68_run0 : Option (Grid 12) := box27970_15_gram68_run0Rows.map Grid.ofRows
private theorem box27970_15_gram68_run0_eq : (box27970_15_gram67_left.bind (run row27970Orientation.signs 6 0x8193928398b382b391b3b031)) = box27970_15_gram68_run0 := by decide +kernel

private theorem box27970_15_gram68_run : box27970_15_gram67_left.bind (run row27970Orientation.signs 6 0x8193928398b382b391b3b031) = box27970_15_gram68_run0 :=
  box27970_15_gram68_run0_eq

private def box27970_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram68_run0 0 0 1 11 (61410539985247) false).map Grid.toRows)
private def box27970_15_gram68_left : Option (Grid 12) := box27970_15_gram68_leftRows.map Grid.ofRows
private theorem box27970_15_gram68_left_eq : splitChild? row27970Orientation.signs box27970_15_gram68_run0 0 0 1 11 (61410539985247) false = box27970_15_gram68_left := by decide +kernel

private def box27970_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram68_run0 0 0 1 11 (61410539985247) true).map Grid.toRows)
private def box27970_15_gram68_right : Option (Grid 12) := box27970_15_gram68_rightRows.map Grid.ofRows
private theorem box27970_15_gram68_right_eq : splitChild? row27970Orientation.signs box27970_15_gram68_run0 0 0 1 11 (61410539985247) true = box27970_15_gram68_right := by decide +kernel

private def box27970_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram68_left.bind (run row27970Orientation.signs 31 0x53a252b121b052903210a3b9a2b692b6b2a6a253ba435271903121b0b2105210a39596b475b471b495b394b391b353b143b150b1b781b281b451b03121b0))).map Grid.toRows)
private def box27970_15_gram69_run0 : Option (Grid 12) := box27970_15_gram69_run0Rows.map Grid.ofRows
private theorem box27970_15_gram69_run0_eq : (box27970_15_gram68_left.bind (run row27970Orientation.signs 31 0x53a252b121b052903210a3b9a2b692b6b2a6a253ba435271903121b0b2105210a39596b475b471b495b394b391b353b143b150b1b781b281b451b03121b0)) = box27970_15_gram69_run0 := by decide +kernel

private theorem box27970_15_gram69_run : box27970_15_gram68_left.bind (run row27970Orientation.signs 31 0x53a252b121b052903210a3b9a2b692b6b2a6a253ba435271903121b0b2105210a39596b475b471b495b394b391b353b143b150b1b781b281b451b03121b0) = box27970_15_gram69_run0 :=
  box27970_15_gram69_run0_eq

def box27970_15_gram69 : Tree 12 := .close 31 0x53a252b121b052903210a3b9a2b692b6b2a6a253ba435271903121b0b2105210a39596b475b471b495b394b391b353b143b150b1b781b281b451b03121b0
private theorem box27970_15_gram69_checked : box27970_15_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram69_run (by decide +kernel)

private def box27970_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram68_right.bind (run row27970Orientation.signs 29 0xa2b6a253ba43a54352b1b281827152b021b03210a3b9b2a671b4a253ba4352b021b0b2105210a395b27495b353b143b142b150b1b781b451b031))).map Grid.toRows)
private def box27970_15_gram70_run0 : Option (Grid 12) := box27970_15_gram70_run0Rows.map Grid.ofRows
private theorem box27970_15_gram70_run0_eq : (box27970_15_gram68_right.bind (run row27970Orientation.signs 29 0xa2b6a253ba43a54352b1b281827152b021b03210a3b9b2a671b4a253ba4352b021b0b2105210a395b27495b353b143b142b150b1b781b451b031)) = box27970_15_gram70_run0 := by decide +kernel

private theorem box27970_15_gram70_run : box27970_15_gram68_right.bind (run row27970Orientation.signs 29 0xa2b6a253ba43a54352b1b281827152b021b03210a3b9b2a671b4a253ba4352b021b0b2105210a395b27495b353b143b142b150b1b781b451b031) = box27970_15_gram70_run0 :=
  box27970_15_gram70_run0_eq

def box27970_15_gram70 : Tree 12 := .close 29 0xa2b6a253ba43a54352b1b281827152b021b03210a3b9b2a671b4a253ba4352b021b0b2105210a395b27495b353b143b142b150b1b781b451b031
private theorem box27970_15_gram70_checked : box27970_15_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram70_run (by decide +kernel)

def box27970_15_gram68 : Tree 12 := .split 6 0x8193928398b382b391b3b031 1 11 (61410539985247) box27970_15_gram69 box27970_15_gram70
private theorem box27970_15_gram68_checked : box27970_15_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram68_run box27970_15_gram68_left_eq box27970_15_gram68_right_eq box27970_15_gram69_checked box27970_15_gram70_checked

private def box27970_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram67_right.bind (run row27970Orientation.signs 13 0xb28121b0b281819321b0b21061b8a39595b391b381b353b1b031))).map Grid.toRows)
private def box27970_15_gram71_run0 : Option (Grid 12) := box27970_15_gram71_run0Rows.map Grid.ofRows
private theorem box27970_15_gram71_run0_eq : (box27970_15_gram67_right.bind (run row27970Orientation.signs 13 0xb28121b0b281819321b0b21061b8a39595b391b381b353b1b031)) = box27970_15_gram71_run0 := by decide +kernel

private theorem box27970_15_gram71_run : box27970_15_gram67_right.bind (run row27970Orientation.signs 13 0xb28121b0b281819321b0b21061b8a39595b391b381b353b1b031) = box27970_15_gram71_run0 :=
  box27970_15_gram71_run0_eq

private def box27970_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram71_run0 0 0 1 11 (61410539985247) false).map Grid.toRows)
private def box27970_15_gram71_left : Option (Grid 12) := box27970_15_gram71_leftRows.map Grid.ofRows
private theorem box27970_15_gram71_left_eq : splitChild? row27970Orientation.signs box27970_15_gram71_run0 0 0 1 11 (61410539985247) false = box27970_15_gram71_left := by decide +kernel

private def box27970_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram71_run0 0 0 1 11 (61410539985247) true).map Grid.toRows)
private def box27970_15_gram71_right : Option (Grid 12) := box27970_15_gram71_rightRows.map Grid.ofRows
private theorem box27970_15_gram71_right_eq : splitChild? row27970Orientation.signs box27970_15_gram71_run0 0 0 1 11 (61410539985247) true = box27970_15_gram71_right := by decide +kernel

private def box27970_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram71_left.bind (run row27970Orientation.signs 28 0xa53252b132b1b26161b021b0b2103210a3b9a2b652b3ba4360b2b26152b061b021b0b2103210a39553b143b150b1b281b451b03121b0b210))).map Grid.toRows)
private def box27970_15_gram72_run0 : Option (Grid 12) := box27970_15_gram72_run0Rows.map Grid.ofRows
private theorem box27970_15_gram72_run0_eq : (box27970_15_gram71_left.bind (run row27970Orientation.signs 28 0xa53252b132b1b26161b021b0b2103210a3b9a2b652b3ba4360b2b26152b061b021b0b2103210a39553b143b150b1b281b451b03121b0b210)) = box27970_15_gram72_run0 := by decide +kernel

private theorem box27970_15_gram72_run : box27970_15_gram71_left.bind (run row27970Orientation.signs 28 0xa53252b132b1b26161b021b0b2103210a3b9a2b652b3ba4360b2b26152b061b021b0b2103210a39553b143b150b1b281b451b03121b0b210) = box27970_15_gram72_run0 :=
  box27970_15_gram72_run0_eq

def box27970_15_gram72 : Tree 12 := .close 28 0xa53252b132b1b26161b021b0b2103210a3b9a2b652b3ba4360b2b26152b061b021b0b2103210a39553b143b150b1b281b451b03121b0b210
private theorem box27970_15_gram72_checked : box27970_15_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram72_run (by decide +kernel)

private def box27970_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram71_right.bind (run row27970Orientation.signs 31 0xb2a6a253ba43a543a35252b132b1b26152b061b021b0b2105210321061b8a2b6a395b27495b3ba4353b143b142b160b150b1b781b281b451b03161b021b0))).map Grid.toRows)
private def box27970_15_gram73_run0 : Option (Grid 12) := box27970_15_gram73_run0Rows.map Grid.ofRows
private theorem box27970_15_gram73_run0_eq : (box27970_15_gram71_right.bind (run row27970Orientation.signs 31 0xb2a6a253ba43a543a35252b132b1b26152b061b021b0b2105210321061b8a2b6a395b27495b3ba4353b143b142b160b150b1b781b281b451b03161b021b0)) = box27970_15_gram73_run0 := by decide +kernel

private theorem box27970_15_gram73_run : box27970_15_gram71_right.bind (run row27970Orientation.signs 31 0xb2a6a253ba43a543a35252b132b1b26152b061b021b0b2105210321061b8a2b6a395b27495b3ba4353b143b142b160b150b1b781b281b451b03161b021b0) = box27970_15_gram73_run0 :=
  box27970_15_gram73_run0_eq

def box27970_15_gram73 : Tree 12 := .close 31 0xb2a6a253ba43a543a35252b132b1b26152b061b021b0b2105210321061b8a2b6a395b27495b3ba4353b143b142b160b150b1b781b281b451b03161b021b0
private theorem box27970_15_gram73_checked : box27970_15_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram73_run (by decide +kernel)

def box27970_15_gram71 : Tree 12 := .split 13 0xb28121b0b281819321b0b21061b8a39595b391b381b353b1b031 1 11 (61410539985247) box27970_15_gram72 box27970_15_gram73
private theorem box27970_15_gram71_checked : box27970_15_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram71_run box27970_15_gram71_left_eq box27970_15_gram71_right_eq box27970_15_gram72_checked box27970_15_gram73_checked

def box27970_15_gram67 : Tree 12 := .split 8 0x321021b091b8b27481b3b781b451b031 3 11 (-86070898733552) box27970_15_gram68 box27970_15_gram71
private theorem box27970_15_gram67_checked : box27970_15_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram67_run box27970_15_gram67_left_eq box27970_15_gram67_right_eq box27970_15_gram68_checked box27970_15_gram71_checked

def box27970_15_gram59 : Tree 12 := .split 2 0x98b3b093 1 11 (50899150641365) box27970_15_gram60 box27970_15_gram67
theorem box27970_15_gram59_checked : box27970_15_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram59_run box27970_15_gram59_left_eq box27970_15_gram59_right_eq box27970_15_gram60_checked box27970_15_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
