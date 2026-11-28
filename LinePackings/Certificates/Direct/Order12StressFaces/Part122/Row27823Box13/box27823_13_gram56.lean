module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.Bounds

/-! # Gram checks for row 27823 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram22_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_13_gram56_run0 : Option (Grid 12) := box27823_13_gram56_run0Rows.map Grid.ofRows
private theorem box27823_13_gram56_run0_eq : (box27823_13_gram22_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041)) = box27823_13_gram56_run0 := by decide +kernel

private theorem box27823_13_gram56_run : box27823_13_gram22_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041) = box27823_13_gram56_run0 :=
  box27823_13_gram56_run0_eq

private def box27823_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram56_run0 0 0 3 11 (-62068892848982) false).map Grid.toRows)
private def box27823_13_gram56_left : Option (Grid 12) := box27823_13_gram56_leftRows.map Grid.ofRows
private theorem box27823_13_gram56_left_eq : splitChild? row27823Orientation.signs box27823_13_gram56_run0 0 0 3 11 (-62068892848982) false = box27823_13_gram56_left := by decide +kernel

private def box27823_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram56_run0 0 0 3 11 (-62068892848982) true).map Grid.toRows)
private def box27823_13_gram56_right : Option (Grid 12) := box27823_13_gram56_rightRows.map Grid.ofRows
private theorem box27823_13_gram56_right_eq : splitChild? row27823Orientation.signs box27823_13_gram56_run0 0 0 3 11 (-62068892848982) true = box27823_13_gram56_right := by decide +kernel

private def box27823_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram56_left.bind (run row27823Orientation.signs 7 0xa041403173b8a1848493b25343b1))).map Grid.toRows)
private def box27823_13_gram57_run0 : Option (Grid 12) := box27823_13_gram57_run0Rows.map Grid.ofRows
private theorem box27823_13_gram57_run0_eq : (box27823_13_gram56_left.bind (run row27823Orientation.signs 7 0xa041403173b8a1848493b25343b1)) = box27823_13_gram57_run0 := by decide +kernel

private theorem box27823_13_gram57_run : box27823_13_gram56_left.bind (run row27823Orientation.signs 7 0xa041403173b8a1848493b25343b1) = box27823_13_gram57_run0 :=
  box27823_13_gram57_run0_eq

private def box27823_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram57_run0 0 0 1 11 (129422787481609) false).map Grid.toRows)
private def box27823_13_gram57_left : Option (Grid 12) := box27823_13_gram57_leftRows.map Grid.ofRows
private theorem box27823_13_gram57_left_eq : splitChild? row27823Orientation.signs box27823_13_gram57_run0 0 0 1 11 (129422787481609) false = box27823_13_gram57_left := by decide +kernel

private def box27823_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram57_run0 0 0 1 11 (129422787481609) true).map Grid.toRows)
private def box27823_13_gram57_right : Option (Grid 12) := box27823_13_gram57_rightRows.map Grid.ofRows
private theorem box27823_13_gram57_right_eq : splitChild? row27823Orientation.signs box27823_13_gram57_run0 0 0 1 11 (129422787481609) true = box27823_13_gram57_right := by decide +kernel

private def box27823_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram57_left.bind (run row27823Orientation.signs 3 0x32102150b481))).map Grid.toRows)
private def box27823_13_gram58_run0 : Option (Grid 12) := box27823_13_gram58_run0Rows.map Grid.ofRows
private theorem box27823_13_gram58_run0_eq : (box27823_13_gram57_left.bind (run row27823Orientation.signs 3 0x32102150b481)) = box27823_13_gram58_run0 := by decide +kernel

private theorem box27823_13_gram58_run : box27823_13_gram57_left.bind (run row27823Orientation.signs 3 0x32102150b481) = box27823_13_gram58_run0 :=
  box27823_13_gram58_run0_eq

private def box27823_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram58_run0 0 0 3 11 (-79262193222309) false).map Grid.toRows)
private def box27823_13_gram58_left : Option (Grid 12) := box27823_13_gram58_leftRows.map Grid.ofRows
private theorem box27823_13_gram58_left_eq : splitChild? row27823Orientation.signs box27823_13_gram58_run0 0 0 3 11 (-79262193222309) false = box27823_13_gram58_left := by decide +kernel

private def box27823_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram58_run0 0 0 3 11 (-79262193222309) true).map Grid.toRows)
private def box27823_13_gram58_right : Option (Grid 12) := box27823_13_gram58_rightRows.map Grid.ofRows
private theorem box27823_13_gram58_right_eq : splitChild? row27823Orientation.signs box27823_13_gram58_run0 0 0 3 11 (-79262193222309) true = box27823_13_gram58_right := by decide +kernel

private def box27823_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram58_left.bind (run row27823Orientation.signs 32 0xa094a9b39083a0b280a2a372a06282a1a271213032b992b6a094a9b392b382b3b2a39083a372a9818271a2b09210321021a7a184a2b3a06260b18091ba819681a28121b09250325073b8a3b481b4a0b498b391b380b3b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_13_gram59_run0 : Option (Grid 12) := box27823_13_gram59_run0Rows.map Grid.ofRows
private theorem box27823_13_gram59_run0_eq : (box27823_13_gram58_left.bind (run row27823Orientation.signs 32 0xa094a9b39083a0b280a2a372a06282a1a271213032b992b6a094a9b392b382b3b2a39083a372a9818271a2b09210321021a7a184a2b3a06260b18091ba819681a28121b09250325073b8a3b481b4a0b498b391b380b3b4938493b25343b150b1b031)) = box27823_13_gram59_run0 := by decide +kernel

private def box27823_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram59_run0.bind (run row27823Orientation.signs 17 0xa094a9b39083a0b280a2a372a06282a1a271213032b992b6a094a9b392b382b3b2a3))).map Grid.toRows)
private def box27823_13_gram59_run32 : Option (Grid 12) := box27823_13_gram59_run32Rows.map Grid.ofRows
private theorem box27823_13_gram59_run32_eq : (box27823_13_gram59_run0.bind (run row27823Orientation.signs 17 0xa094a9b39083a0b280a2a372a06282a1a271213032b992b6a094a9b392b382b3b2a3)) = box27823_13_gram59_run32 := by decide +kernel

private theorem box27823_13_gram59_run : box27823_13_gram58_left.bind (run row27823Orientation.signs 49 0xa094a9b39083a0b280a2a372a06282a1a271213032b992b6a094a9b392b382b3b2a39083a372a9818271a2b09210321021a7a184a2b3a06260b18091ba819681a28121b09250325073b8a3b481b4a0b498b391b380b3b4938493b25343b150b1b031) = box27823_13_gram59_run32 :=
  run_from_eq row27823Orientation.signs 32 17 0xa094a9b39083a0b280a2a372a06282a1a271213032b992b6a094a9b392b382b3b2a39083a372a9818271a2b09210321021a7a184a2b3a06260b18091ba819681a28121b09250325073b8a3b481b4a0b498b391b380b3b4938493b25343b150b1b031 box27823_13_gram59_run0_eq (box27823_13_gram59_run32_eq)

def box27823_13_gram59 : Tree 12 := .close 49 0xa094a9b39083a0b280a2a372a06282a1a271213032b992b6a094a9b392b382b3b2a39083a372a9818271a2b09210321021a7a184a2b3a06260b18091ba819681a28121b09250325073b8a3b481b4a0b498b391b380b3b4938493b25343b150b1b031
private theorem box27823_13_gram59_checked : box27823_13_gram59.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram59_run (by decide +kernel)

private def box27823_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram58_right.bind (run row27823Orientation.signs 6 0xa2b3968163b8a3b498b391b3))).map Grid.toRows)
private def box27823_13_gram60_run0 : Option (Grid 12) := box27823_13_gram60_run0Rows.map Grid.ofRows
private theorem box27823_13_gram60_run0_eq : (box27823_13_gram58_right.bind (run row27823Orientation.signs 6 0xa2b3968163b8a3b498b391b3)) = box27823_13_gram60_run0 := by decide +kernel

private theorem box27823_13_gram60_run : box27823_13_gram58_right.bind (run row27823Orientation.signs 6 0xa2b3968163b8a3b498b391b3) = box27823_13_gram60_run0 :=
  box27823_13_gram60_run0_eq

private def box27823_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram60_run0 0 0 1 11 (117396027620003) false).map Grid.toRows)
private def box27823_13_gram60_left : Option (Grid 12) := box27823_13_gram60_leftRows.map Grid.ofRows
private theorem box27823_13_gram60_left_eq : splitChild? row27823Orientation.signs box27823_13_gram60_run0 0 0 1 11 (117396027620003) false = box27823_13_gram60_left := by decide +kernel

private def box27823_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram60_run0 0 0 1 11 (117396027620003) true).map Grid.toRows)
private def box27823_13_gram60_right : Option (Grid 12) := box27823_13_gram60_rightRows.map Grid.ofRows
private theorem box27823_13_gram60_right_eq : splitChild? row27823Orientation.signs box27823_13_gram60_run0 0 0 1 11 (117396027620003) true = box27823_13_gram60_right := by decide +kernel

private def box27823_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram60_left.bind (run row27823Orientation.signs 32 0xa562a5326532a2312190321092b652b621b6a3b4b2a3a3626532ba819681321063a861a852a721a7a182a362a5322190321063a852a792b6a2b382b3b2a3a253a3b2a5322190321092b6a2b3b2a3a3b22190914092b6b2a39083a253a3b2a372a532809182719140321021a7a2b3908392538091321021a7a5b3a2b321b03250a3b480b3b25353b150b1b481b031))).map Grid.toRows)
private def box27823_13_gram61_run0 : Option (Grid 12) := box27823_13_gram61_run0Rows.map Grid.ofRows
private theorem box27823_13_gram61_run0_eq : (box27823_13_gram60_left.bind (run row27823Orientation.signs 32 0xa562a5326532a2312190321092b652b621b6a3b4b2a3a3626532ba819681321063a861a852a721a7a182a362a5322190321063a852a792b6a2b382b3b2a3a253a3b2a5322190321092b6a2b3b2a3a3b22190914092b6b2a39083a253a3b2a372a532809182719140321021a7a2b3908392538091321021a7a5b3a2b321b03250a3b480b3b25353b150b1b481b031)) = box27823_13_gram61_run0 := by decide +kernel

private def box27823_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram61_run0.bind (run row27823Orientation.signs 32 0xa562a5326532a2312190321092b652b621b6a3b4b2a3a3626532ba819681321063a861a852a721a7a182a362a5322190321063a852a792b6a2b382b3b2a3a253a3b2a5322190321092b6a2b3b2a3))).map Grid.toRows)
private def box27823_13_gram61_run32 : Option (Grid 12) := box27823_13_gram61_run32Rows.map Grid.ofRows
private theorem box27823_13_gram61_run32_eq : (box27823_13_gram61_run0.bind (run row27823Orientation.signs 32 0xa562a5326532a2312190321092b652b621b6a3b4b2a3a3626532ba819681321063a861a852a721a7a182a362a5322190321063a852a792b6a2b382b3b2a3a253a3b2a5322190321092b6a2b3b2a3)) = box27823_13_gram61_run32 := by decide +kernel

private def box27823_13_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram61_run32.bind (run row27823Orientation.signs 7 0xa562a5326532a2312190321092b6))).map Grid.toRows)
private def box27823_13_gram61_run64 : Option (Grid 12) := box27823_13_gram61_run64Rows.map Grid.ofRows
private theorem box27823_13_gram61_run64_eq : (box27823_13_gram61_run32.bind (run row27823Orientation.signs 7 0xa562a5326532a2312190321092b6)) = box27823_13_gram61_run64 := by decide +kernel

private theorem box27823_13_gram61_run : box27823_13_gram60_left.bind (run row27823Orientation.signs 71 0xa562a5326532a2312190321092b652b621b6a3b4b2a3a3626532ba819681321063a861a852a721a7a182a362a5322190321063a852a792b6a2b382b3b2a3a253a3b2a5322190321092b6a2b3b2a3a3b22190914092b6b2a39083a253a3b2a372a532809182719140321021a7a2b3908392538091321021a7a5b3a2b321b03250a3b480b3b25353b150b1b481b031) = box27823_13_gram61_run64 :=
  run_from_eq row27823Orientation.signs 32 39 0xa562a5326532a2312190321092b652b621b6a3b4b2a3a3626532ba819681321063a861a852a721a7a182a362a5322190321063a852a792b6a2b382b3b2a3a253a3b2a5322190321092b6a2b3b2a3a3b22190914092b6b2a39083a253a3b2a372a532809182719140321021a7a2b3908392538091321021a7a5b3a2b321b03250a3b480b3b25353b150b1b481b031 box27823_13_gram61_run0_eq (run_from_eq row27823Orientation.signs 32 7 0xa562a5326532a2312190321092b652b621b6a3b4b2a3a3626532ba819681321063a861a852a721a7a182a362a5322190321063a852a792b6a2b382b3b2a3a253a3b2a5322190321092b6a2b3b2a3 box27823_13_gram61_run32_eq (box27823_13_gram61_run64_eq))

def box27823_13_gram61 : Tree 12 := .close 71 0xa562a5326532a2312190321092b652b621b6a3b4b2a3a3626532ba819681321063a861a852a721a7a182a362a5322190321063a852a792b6a2b382b3b2a3a253a3b2a5322190321092b6a2b3b2a3a3b22190914092b6b2a39083a253a3b2a372a532809182719140321021a7a2b3908392538091321021a7a5b3a2b321b03250a3b480b3b25353b150b1b481b031
private theorem box27823_13_gram61_checked : box27823_13_gram61.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram61_run (by decide +kernel)

private def box27823_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram60_right.bind (run row27823Orientation.signs 23 0x80a480b3a06260b18091a271a2b021b061b871b5a0b4a18491b38493a06284b143b160b1ba81b781b481b041b031))).map Grid.toRows)
private def box27823_13_gram62_run0 : Option (Grid 12) := box27823_13_gram62_run0Rows.map Grid.ofRows
private theorem box27823_13_gram62_run0_eq : (box27823_13_gram60_right.bind (run row27823Orientation.signs 23 0x80a480b3a06260b18091a271a2b021b061b871b5a0b4a18491b38493a06284b143b160b1ba81b781b481b041b031)) = box27823_13_gram62_run0 := by decide +kernel

private theorem box27823_13_gram62_run : box27823_13_gram60_right.bind (run row27823Orientation.signs 23 0x80a480b3a06260b18091a271a2b021b061b871b5a0b4a18491b38493a06284b143b160b1ba81b781b481b041b031) = box27823_13_gram62_run0 :=
  box27823_13_gram62_run0_eq

def box27823_13_gram62 : Tree 12 := .close 23 0x80a480b3a06260b18091a271a2b021b061b871b5a0b4a18491b38493a06284b143b160b1ba81b781b481b041b031
private theorem box27823_13_gram62_checked : box27823_13_gram62.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram62_run (by decide +kernel)

def box27823_13_gram60 : Tree 12 := .split 6 0xa2b3968163b8a3b498b391b3 1 11 (117396027620003) box27823_13_gram61 box27823_13_gram62
private theorem box27823_13_gram60_checked : box27823_13_gram60.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram60_run box27823_13_gram60_left_eq box27823_13_gram60_right_eq box27823_13_gram61_checked box27823_13_gram62_checked

def box27823_13_gram58 : Tree 12 := .split 3 0x32102150b481 3 11 (-79262193222309) box27823_13_gram59 box27823_13_gram60
private theorem box27823_13_gram58_checked : box27823_13_gram58.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram58_run box27823_13_gram58_left_eq box27823_13_gram58_right_eq box27823_13_gram59_checked box27823_13_gram60_checked

private def box27823_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram57_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_13_gram63_run0 : Option (Grid 12) := box27823_13_gram63_run0Rows.map Grid.ofRows
private theorem box27823_13_gram63_run0_eq : (box27823_13_gram57_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_13_gram63_run0 := by decide +kernel

private theorem box27823_13_gram63_run : box27823_13_gram57_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_13_gram63_run0 :=
  box27823_13_gram63_run0_eq

def box27823_13_gram63 : Tree 12 := .close 1 0x43b1
private theorem box27823_13_gram63_checked : box27823_13_gram63.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram63_run (by decide +kernel)

def box27823_13_gram57 : Tree 12 := .split 7 0xa041403173b8a1848493b25343b1 1 11 (129422787481609) box27823_13_gram58 box27823_13_gram63
private theorem box27823_13_gram57_checked : box27823_13_gram57.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram57_run box27823_13_gram57_left_eq box27823_13_gram57_right_eq box27823_13_gram58_checked box27823_13_gram63_checked

private def box27823_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram56_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_13_gram64_run0 : Option (Grid 12) := box27823_13_gram64_run0Rows.map Grid.ofRows
private theorem box27823_13_gram64_run0_eq : (box27823_13_gram56_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_13_gram64_run0 := by decide +kernel

private theorem box27823_13_gram64_run : box27823_13_gram56_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_13_gram64_run0 :=
  box27823_13_gram64_run0_eq

def box27823_13_gram64 : Tree 12 := .close 1 0x98b3
private theorem box27823_13_gram64_checked : box27823_13_gram64.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram64_run (by decide +kernel)

def box27823_13_gram56 : Tree 12 := .split 7 0xa1b861b871b584b1ba81b781b041 3 11 (-62068892848982) box27823_13_gram57 box27823_13_gram64
theorem box27823_13_gram56_checked : box27823_13_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram56_run box27823_13_gram56_left_eq box27823_13_gram56_right_eq box27823_13_gram57_checked box27823_13_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
