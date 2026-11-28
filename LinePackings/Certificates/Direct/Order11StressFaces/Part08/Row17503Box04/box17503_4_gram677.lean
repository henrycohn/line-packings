module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram621_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_4_gram677_run0 : Option (Grid 11) := box17503_4_gram677_run0Rows.map Grid.ofRows
private theorem box17503_4_gram677_run0_eq : (box17503_4_gram621_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_4_gram677_run0 := by decide +kernel

private theorem box17503_4_gram677_run : box17503_4_gram621_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_4_gram677_run0 :=
  box17503_4_gram677_run0_eq

private def box17503_4_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram677_run0 0 0 1 10 (170735203596235) false).map Grid.toRows)
private def box17503_4_gram677_left : Option (Grid 11) := box17503_4_gram677_leftRows.map Grid.ofRows
private theorem box17503_4_gram677_left_eq : splitChild? row17503Orientation.signs box17503_4_gram677_run0 0 0 1 10 (170735203596235) false = box17503_4_gram677_left := by decide +kernel

private def box17503_4_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram677_run0 0 0 1 10 (170735203596235) true).map Grid.toRows)
private def box17503_4_gram677_right : Option (Grid 11) := box17503_4_gram677_rightRows.map Grid.ofRows
private theorem box17503_4_gram677_right_eq : splitChild? row17503Orientation.signs box17503_4_gram677_run0 0 0 1 10 (170735203596235) true = box17503_4_gram677_right := by decide +kernel

private def box17503_4_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram677_left.bind (run row17503Orientation.signs 3 0x91a4a371a941))).map Grid.toRows)
private def box17503_4_gram678_run0 : Option (Grid 11) := box17503_4_gram678_run0Rows.map Grid.ofRows
private theorem box17503_4_gram678_run0_eq : (box17503_4_gram677_left.bind (run row17503Orientation.signs 3 0x91a4a371a941)) = box17503_4_gram678_run0 := by decide +kernel

private theorem box17503_4_gram678_run : box17503_4_gram677_left.bind (run row17503Orientation.signs 3 0x91a4a371a941) = box17503_4_gram678_run0 :=
  box17503_4_gram678_run0_eq

private def box17503_4_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram678_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram678_left : Option (Grid 11) := box17503_4_gram678_leftRows.map Grid.ofRows
private theorem box17503_4_gram678_left_eq : splitChild? row17503Orientation.signs box17503_4_gram678_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram678_left := by decide +kernel

private def box17503_4_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram678_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram678_right : Option (Grid 11) := box17503_4_gram678_rightRows.map Grid.ofRows
private theorem box17503_4_gram678_right_eq : splitChild? row17503Orientation.signs box17503_4_gram678_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram678_right := by decide +kernel

private def box17503_4_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram678_left.bind (run row17503Orientation.signs 8 0x321021a932a8928682a591a4a19492a3a293a3919381a94181a991a8a19886a7a28591a487a1a981))).map Grid.toRows)
private def box17503_4_gram679_run0 : Option (Grid 11) := box17503_4_gram679_run0Rows.map Grid.ofRows
private theorem box17503_4_gram679_run0_eq : (box17503_4_gram678_left.bind (run row17503Orientation.signs 8 0x321021a932a8928682a591a4a19492a3a293a3919381a94181a991a8a19886a7a28591a487a1a981)) = box17503_4_gram679_run0 := by decide +kernel

private def box17503_4_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram679_run0.bind (run row17503Orientation.signs 8 0x321021a932a8928682a591a4a19492a3a293a3919381a941))).map Grid.toRows)
private def box17503_4_gram679_run8 : Option (Grid 11) := box17503_4_gram679_run8Rows.map Grid.ofRows
private theorem box17503_4_gram679_run8_eq : (box17503_4_gram679_run0.bind (run row17503Orientation.signs 8 0x321021a932a8928682a591a4a19492a3a293a3919381a941)) = box17503_4_gram679_run8 := by decide +kernel

private def box17503_4_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram679_run8.bind (run row17503Orientation.signs 4 0x321021a932a89286))).map Grid.toRows)
private def box17503_4_gram679_run16 : Option (Grid 11) := box17503_4_gram679_run16Rows.map Grid.ofRows
private theorem box17503_4_gram679_run16_eq : (box17503_4_gram679_run8.bind (run row17503Orientation.signs 4 0x321021a932a89286)) = box17503_4_gram679_run16 := by decide +kernel

private theorem box17503_4_gram679_run : box17503_4_gram678_left.bind (run row17503Orientation.signs 20 0x321021a932a8928682a591a4a19492a3a293a3919381a94181a991a8a19886a7a28591a487a1a981) = box17503_4_gram679_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321021a932a8928682a591a4a19492a3a293a3919381a94181a991a8a19886a7a28591a487a1a981 box17503_4_gram679_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a8928682a591a4a19492a3a293a3919381a941 box17503_4_gram679_run8_eq (box17503_4_gram679_run16_eq))

def box17503_4_gram679 : Tree 11 := .close 20 0x321021a932a8928682a591a4a19492a3a293a3919381a94181a991a8a19886a7a28591a487a1a981
private theorem box17503_4_gram679_checked : box17503_4_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram678_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram679_run (by decide +kernel)

private def box17503_4_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram678_right.bind (run row17503Orientation.signs 3 0xa94153a891a8))).map Grid.toRows)
private def box17503_4_gram680_run0 : Option (Grid 11) := box17503_4_gram680_run0Rows.map Grid.ofRows
private theorem box17503_4_gram680_run0_eq : (box17503_4_gram678_right.bind (run row17503Orientation.signs 3 0xa94153a891a8)) = box17503_4_gram680_run0 := by decide +kernel

private theorem box17503_4_gram680_run : box17503_4_gram678_right.bind (run row17503Orientation.signs 3 0xa94153a891a8) = box17503_4_gram680_run0 :=
  box17503_4_gram680_run0_eq

private def box17503_4_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram680_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram680_left : Option (Grid 11) := box17503_4_gram680_leftRows.map Grid.ofRows
private theorem box17503_4_gram680_left_eq : splitChild? row17503Orientation.signs box17503_4_gram680_run0 0 0 1 8 (171556306646228) false = box17503_4_gram680_left := by decide +kernel

private def box17503_4_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram680_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram680_right : Option (Grid 11) := box17503_4_gram680_rightRows.map Grid.ofRows
private theorem box17503_4_gram680_right_eq : splitChild? row17503Orientation.signs box17503_4_gram680_run0 0 0 1 8 (171556306646228) true = box17503_4_gram680_right := by decide +kernel

private def box17503_4_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram680_left.bind (run row17503Orientation.signs 8 0x9381903195a891a49381a94191a491a8a985503195a851a495a3a3715198718387a193818031))).map Grid.toRows)
private def box17503_4_gram681_run0 : Option (Grid 11) := box17503_4_gram681_run0Rows.map Grid.ofRows
private theorem box17503_4_gram681_run0_eq : (box17503_4_gram680_left.bind (run row17503Orientation.signs 8 0x9381903195a891a49381a94191a491a8a985503195a851a495a3a3715198718387a193818031)) = box17503_4_gram681_run0 := by decide +kernel

private def box17503_4_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram681_run0.bind (run row17503Orientation.signs 8 0x9381903195a891a49381a94191a491a8a985503195a8))).map Grid.toRows)
private def box17503_4_gram681_run8 : Option (Grid 11) := box17503_4_gram681_run8Rows.map Grid.ofRows
private theorem box17503_4_gram681_run8_eq : (box17503_4_gram681_run0.bind (run row17503Orientation.signs 8 0x9381903195a891a49381a94191a491a8a985503195a8)) = box17503_4_gram681_run8 := by decide +kernel

private def box17503_4_gram681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram681_run8.bind (run row17503Orientation.signs 3 0x9381903195a8))).map Grid.toRows)
private def box17503_4_gram681_run16 : Option (Grid 11) := box17503_4_gram681_run16Rows.map Grid.ofRows
private theorem box17503_4_gram681_run16_eq : (box17503_4_gram681_run8.bind (run row17503Orientation.signs 3 0x9381903195a8)) = box17503_4_gram681_run16 := by decide +kernel

private theorem box17503_4_gram681_run : box17503_4_gram680_left.bind (run row17503Orientation.signs 19 0x9381903195a891a49381a94191a491a8a985503195a851a495a3a3715198718387a193818031) = box17503_4_gram681_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9381903195a891a49381a94191a491a8a985503195a851a495a3a3715198718387a193818031 box17503_4_gram681_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9381903195a891a49381a94191a491a8a985503195a8 box17503_4_gram681_run8_eq (box17503_4_gram681_run16_eq))

private def box17503_4_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram681_run16 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram681_left : Option (Grid 11) := box17503_4_gram681_leftRows.map Grid.ofRows
private theorem box17503_4_gram681_left_eq : splitChild? row17503Orientation.signs box17503_4_gram681_run16 0 0 8 10 (-106655564436006) false = box17503_4_gram681_left := by decide +kernel

private def box17503_4_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram681_run16 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram681_right : Option (Grid 11) := box17503_4_gram681_rightRows.map Grid.ofRows
private theorem box17503_4_gram681_right_eq : splitChild? row17503Orientation.signs box17503_4_gram681_run16 0 0 8 10 (-106655564436006) true = box17503_4_gram681_right := by decide +kernel

private def box17503_4_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram681_left.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a891a851a850a8a1985198a098a98591a4a293a391a981a081))).map Grid.toRows)
private def box17503_4_gram682_run0 : Option (Grid 11) := box17503_4_gram682_run0Rows.map Grid.ofRows
private theorem box17503_4_gram682_run0_eq : (box17503_4_gram681_left.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a891a851a850a8a1985198a098a98591a4a293a391a981a081)) = box17503_4_gram682_run0 := by decide +kernel

private def box17503_4_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram682_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a891a851a850a8a198))).map Grid.toRows)
private def box17503_4_gram682_run8 : Option (Grid 11) := box17503_4_gram682_run8Rows.map Grid.ofRows
private theorem box17503_4_gram682_run8_eq : (box17503_4_gram682_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a891a851a850a8a198)) = box17503_4_gram682_run8 := by decide +kernel

private def box17503_4_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram682_run8.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_4_gram682_run16 : Option (Grid 11) := box17503_4_gram682_run16Rows.map Grid.ofRows
private theorem box17503_4_gram682_run16_eq : (box17503_4_gram682_run8.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_4_gram682_run16 := by decide +kernel

private theorem box17503_4_gram682_run : box17503_4_gram681_left.bind (run row17503Orientation.signs 18 0x905292a1a2519031215095a891a851a850a8a1985198a098a98591a4a293a391a981a081) = box17503_4_gram682_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a1a2519031215095a891a851a850a8a1985198a098a98591a4a293a391a981a081 box17503_4_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a2519031215095a891a851a850a8a198 box17503_4_gram682_run8_eq (box17503_4_gram682_run16_eq))

def box17503_4_gram682 : Tree 11 := .close 18 0x905292a1a2519031215095a891a851a850a8a1985198a098a98591a4a293a391a981a081
private theorem box17503_4_gram682_checked : box17503_4_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram682_run (by decide +kernel)

private def box17503_4_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram681_right.bind (run row17503Orientation.signs 8 0x905292a1a25190315031a198519891a495a853a891a8a985))).map Grid.toRows)
private def box17503_4_gram683_run0 : Option (Grid 11) := box17503_4_gram683_run0Rows.map Grid.ofRows
private theorem box17503_4_gram683_run0_eq : (box17503_4_gram681_right.bind (run row17503Orientation.signs 8 0x905292a1a25190315031a198519891a495a853a891a8a985)) = box17503_4_gram683_run0 := by decide +kernel

private def box17503_4_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram683_run0.bind (run row17503Orientation.signs 4 0x905292a1a2519031))).map Grid.toRows)
private def box17503_4_gram683_run8 : Option (Grid 11) := box17503_4_gram683_run8Rows.map Grid.ofRows
private theorem box17503_4_gram683_run8_eq : (box17503_4_gram683_run0.bind (run row17503Orientation.signs 4 0x905292a1a2519031)) = box17503_4_gram683_run8 := by decide +kernel

private theorem box17503_4_gram683_run : box17503_4_gram681_right.bind (run row17503Orientation.signs 12 0x905292a1a25190315031a198519891a495a853a891a8a985) = box17503_4_gram683_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x905292a1a25190315031a198519891a495a853a891a8a985 box17503_4_gram683_run0_eq (box17503_4_gram683_run8_eq)

def box17503_4_gram683 : Tree 11 := .close 12 0x905292a1a25190315031a198519891a495a853a891a8a985
private theorem box17503_4_gram683_checked : box17503_4_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram681_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram683_run (by decide +kernel)

def box17503_4_gram681 : Tree 11 := .split 19 0x9381903195a891a49381a94191a491a8a985503195a851a495a3a3715198718387a193818031 8 10 (-106655564436006) box17503_4_gram682 box17503_4_gram683
private theorem box17503_4_gram681_checked : box17503_4_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram681_run box17503_4_gram681_left_eq box17503_4_gram681_right_eq box17503_4_gram682_checked box17503_4_gram683_checked

private def box17503_4_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram680_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a3819381))).map Grid.toRows)
private def box17503_4_gram684_run0 : Option (Grid 11) := box17503_4_gram684_run0Rows.map Grid.ofRows
private theorem box17503_4_gram684_run0_eq : (box17503_4_gram680_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a3819381)) = box17503_4_gram684_run0 := by decide +kernel

private theorem box17503_4_gram684_run : box17503_4_gram680_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a3819381) = box17503_4_gram684_run0 :=
  box17503_4_gram684_run0_eq

def box17503_4_gram684 : Tree 11 := .close 6 0xa19491a8a98595a3a3819381
private theorem box17503_4_gram684_checked : box17503_4_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram680_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram684_run (by decide +kernel)

def box17503_4_gram680 : Tree 11 := .split 3 0xa94153a891a8 1 8 (171556306646228) box17503_4_gram681 box17503_4_gram684
private theorem box17503_4_gram680_checked : box17503_4_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram678_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram680_run box17503_4_gram680_left_eq box17503_4_gram680_right_eq box17503_4_gram681_checked box17503_4_gram684_checked

def box17503_4_gram678 : Tree 11 := .split 3 0x91a4a371a941 8 10 (-119471492268052) box17503_4_gram679 box17503_4_gram680
private theorem box17503_4_gram678_checked : box17503_4_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram677_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram678_run box17503_4_gram678_left_eq box17503_4_gram678_right_eq box17503_4_gram679_checked box17503_4_gram680_checked

private def box17503_4_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram677_right.bind (run row17503Orientation.signs 2 0xa19491a8))).map Grid.toRows)
private def box17503_4_gram685_run0 : Option (Grid 11) := box17503_4_gram685_run0Rows.map Grid.ofRows
private theorem box17503_4_gram685_run0_eq : (box17503_4_gram677_right.bind (run row17503Orientation.signs 2 0xa19491a8)) = box17503_4_gram685_run0 := by decide +kernel

private theorem box17503_4_gram685_run : box17503_4_gram677_right.bind (run row17503Orientation.signs 2 0xa19491a8) = box17503_4_gram685_run0 :=
  box17503_4_gram685_run0_eq

def box17503_4_gram685 : Tree 11 := .close 2 0xa19491a8
private theorem box17503_4_gram685_checked : box17503_4_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram677_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram685_run (by decide +kernel)

def box17503_4_gram677 : Tree 11 := .split 1 0x91a8 1 10 (170735203596235) box17503_4_gram678 box17503_4_gram685
theorem box17503_4_gram677_checked : box17503_4_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram621_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram677_run box17503_4_gram677_left_eq box17503_4_gram677_right_eq box17503_4_gram678_checked box17503_4_gram685_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
