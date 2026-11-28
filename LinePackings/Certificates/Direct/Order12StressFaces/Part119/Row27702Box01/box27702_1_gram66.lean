module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.Bounds

/-! # Gram checks for row 27702 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram0_right.bind (run row27702Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box27702_1_gram66_run0 : Option (Grid 12) := box27702_1_gram66_run0Rows.map Grid.ofRows
private theorem box27702_1_gram66_run0_eq : (box27702_1_gram0_right.bind (run row27702Orientation.signs 2 0xba81b041)) = box27702_1_gram66_run0 := by decide +kernel

private theorem box27702_1_gram66_run : box27702_1_gram0_right.bind (run row27702Orientation.signs 2 0xba81b041) = box27702_1_gram66_run0 :=
  box27702_1_gram66_run0_eq

private def box27702_1_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram66_run0 0 0 3 11 (-98984273908099) false).map Grid.toRows)
private def box27702_1_gram66_left : Option (Grid 12) := box27702_1_gram66_leftRows.map Grid.ofRows
private theorem box27702_1_gram66_left_eq : splitChild? row27702Orientation.signs box27702_1_gram66_run0 0 0 3 11 (-98984273908099) false = box27702_1_gram66_left := by decide +kernel

private def box27702_1_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram66_run0 0 0 3 11 (-98984273908099) true).map Grid.toRows)
private def box27702_1_gram66_right : Option (Grid 12) := box27702_1_gram66_rightRows.map Grid.ofRows
private theorem box27702_1_gram66_right_eq : splitChild? row27702Orientation.signs box27702_1_gram66_run0 0 0 3 11 (-98984273908099) true = box27702_1_gram66_right := by decide +kernel

private def box27702_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram66_left.bind (run row27702Orientation.signs 32 0xb42042a7b296a291a98192b092b681b4b26498b342a7a291a98164812190216061b9a4b864b391b361b390836083a95398b180b4b031b490914063b9b1848493908398b1b0319140b31080b4b18498b38493908398b1b03142b0b4909140b31080b4b184849390838091b03180b4b18498b3b493849398b19140b310a9b898b3b0314031b310a1b5b193914343b1b031))).map Grid.toRows)
private def box27702_1_gram67_run0 : Option (Grid 12) := box27702_1_gram67_run0Rows.map Grid.ofRows
private theorem box27702_1_gram67_run0_eq : (box27702_1_gram66_left.bind (run row27702Orientation.signs 32 0xb42042a7b296a291a98192b092b681b4b26498b342a7a291a98164812190216061b9a4b864b391b361b390836083a95398b180b4b031b490914063b9b1848493908398b1b0319140b31080b4b18498b38493908398b1b03142b0b4909140b31080b4b184849390838091b03180b4b18498b3b493849398b19140b310a9b898b3b0314031b310a1b5b193914343b1b031)) = box27702_1_gram67_run0 := by decide +kernel

private def box27702_1_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram67_run0.bind (run row27702Orientation.signs 32 0xb42042a7b296a291a98192b092b681b4b26498b342a7a291a98164812190216061b9a4b864b391b361b390836083a95398b180b4b031b490914063b9b1848493908398b1b0319140b31080b4b18498b3))).map Grid.toRows)
private def box27702_1_gram67_run32 : Option (Grid 12) := box27702_1_gram67_run32Rows.map Grid.ofRows
private theorem box27702_1_gram67_run32_eq : (box27702_1_gram67_run0.bind (run row27702Orientation.signs 32 0xb42042a7b296a291a98192b092b681b4b26498b342a7a291a98164812190216061b9a4b864b391b361b390836083a95398b180b4b031b490914063b9b1848493908398b1b0319140b31080b4b18498b3)) = box27702_1_gram67_run32 := by decide +kernel

private def box27702_1_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram67_run32.bind (run row27702Orientation.signs 8 0xb42042a7b296a291a98192b092b681b4))).map Grid.toRows)
private def box27702_1_gram67_run64 : Option (Grid 12) := box27702_1_gram67_run64Rows.map Grid.ofRows
private theorem box27702_1_gram67_run64_eq : (box27702_1_gram67_run32.bind (run row27702Orientation.signs 8 0xb42042a7b296a291a98192b092b681b4)) = box27702_1_gram67_run64 := by decide +kernel

private theorem box27702_1_gram67_run : box27702_1_gram66_left.bind (run row27702Orientation.signs 72 0xb42042a7b296a291a98192b092b681b4b26498b342a7a291a98164812190216061b9a4b864b391b361b390836083a95398b180b4b031b490914063b9b1848493908398b1b0319140b31080b4b18498b38493908398b1b03142b0b4909140b31080b4b184849390838091b03180b4b18498b3b493849398b19140b310a9b898b3b0314031b310a1b5b193914343b1b031) = box27702_1_gram67_run64 :=
  run_from_eq row27702Orientation.signs 32 40 0xb42042a7b296a291a98192b092b681b4b26498b342a7a291a98164812190216061b9a4b864b391b361b390836083a95398b180b4b031b490914063b9b1848493908398b1b0319140b31080b4b18498b38493908398b1b03142b0b4909140b31080b4b184849390838091b03180b4b18498b3b493849398b19140b310a9b898b3b0314031b310a1b5b193914343b1b031 box27702_1_gram67_run0_eq (run_from_eq row27702Orientation.signs 32 8 0xb42042a7b296a291a98192b092b681b4b26498b342a7a291a98164812190216061b9a4b864b391b361b390836083a95398b180b4b031b490914063b9b1848493908398b1b0319140b31080b4b18498b3 box27702_1_gram67_run32_eq (box27702_1_gram67_run64_eq))

def box27702_1_gram67 : Tree 12 := .close 72 0xb42042a7b296a291a98192b092b681b4b26498b342a7a291a98164812190216061b9a4b864b391b361b390836083a95398b180b4b031b490914063b9b1848493908398b1b0319140b31080b4b18498b38493908398b1b03142b0b4909140b31080b4b184849390838091b03180b4b18498b3b493849398b19140b310a9b898b3b0314031b310a1b5b193914343b1b031
private theorem box27702_1_gram67_checked : box27702_1_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram66_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram67_run (by decide +kernel)

private def box27702_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram66_right.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_1_gram68_run0 : Option (Grid 12) := box27702_1_gram68_run0Rows.map Grid.ofRows
private theorem box27702_1_gram68_run0_eq : (box27702_1_gram66_right.bind (run row27702Orientation.signs 1 0xb386)) = box27702_1_gram68_run0 := by decide +kernel

private theorem box27702_1_gram68_run : box27702_1_gram66_right.bind (run row27702Orientation.signs 1 0xb386) = box27702_1_gram68_run0 :=
  box27702_1_gram68_run0_eq

private def box27702_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram68_run0 0 0 1 11 (149945046614763) false).map Grid.toRows)
private def box27702_1_gram68_left : Option (Grid 12) := box27702_1_gram68_leftRows.map Grid.ofRows
private theorem box27702_1_gram68_left_eq : splitChild? row27702Orientation.signs box27702_1_gram68_run0 0 0 1 11 (149945046614763) false = box27702_1_gram68_left := by decide +kernel

private def box27702_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram68_run0 0 0 1 11 (149945046614763) true).map Grid.toRows)
private def box27702_1_gram68_right : Option (Grid 12) := box27702_1_gram68_rightRows.map Grid.ofRows
private theorem box27702_1_gram68_right_eq : splitChild? row27702Orientation.signs box27702_1_gram68_run0 0 0 1 11 (149945046614763) true = box27702_1_gram68_right := by decide +kernel

private def box27702_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram68_left.bind (run row27702Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27702_1_gram69_run0 : Option (Grid 12) := box27702_1_gram69_run0Rows.map Grid.ofRows
private theorem box27702_1_gram69_run0_eq : (box27702_1_gram68_left.bind (run row27702Orientation.signs 1 0xa1b5)) = box27702_1_gram69_run0 := by decide +kernel

private theorem box27702_1_gram69_run : box27702_1_gram68_left.bind (run row27702Orientation.signs 1 0xa1b5) = box27702_1_gram69_run0 :=
  box27702_1_gram69_run0_eq

private def box27702_1_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram69_run0 0 0 3 11 (-70656860402522) false).map Grid.toRows)
private def box27702_1_gram69_left : Option (Grid 12) := box27702_1_gram69_leftRows.map Grid.ofRows
private theorem box27702_1_gram69_left_eq : splitChild? row27702Orientation.signs box27702_1_gram69_run0 0 0 3 11 (-70656860402522) false = box27702_1_gram69_left := by decide +kernel

private def box27702_1_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram69_run0 0 0 3 11 (-70656860402522) true).map Grid.toRows)
private def box27702_1_gram69_right : Option (Grid 12) := box27702_1_gram69_rightRows.map Grid.ofRows
private theorem box27702_1_gram69_right_eq : splitChild? row27702Orientation.signs box27702_1_gram69_run0 0 0 3 11 (-70656860402522) true = box27702_1_gram69_right := by decide +kernel

private def box27702_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram69_left.bind (run row27702Orientation.signs 5 0x549063b998b350b1b031))).map Grid.toRows)
private def box27702_1_gram70_run0 : Option (Grid 12) := box27702_1_gram70_run0Rows.map Grid.ofRows
private theorem box27702_1_gram70_run0_eq : (box27702_1_gram69_left.bind (run row27702Orientation.signs 5 0x549063b998b350b1b031)) = box27702_1_gram70_run0 := by decide +kernel

private theorem box27702_1_gram70_run : box27702_1_gram69_left.bind (run row27702Orientation.signs 5 0x549063b998b350b1b031) = box27702_1_gram70_run0 :=
  box27702_1_gram70_run0_eq

private def box27702_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram70_run0 0 0 1 11 (127400994550576) false).map Grid.toRows)
private def box27702_1_gram70_left : Option (Grid 12) := box27702_1_gram70_leftRows.map Grid.ofRows
private theorem box27702_1_gram70_left_eq : splitChild? row27702Orientation.signs box27702_1_gram70_run0 0 0 1 11 (127400994550576) false = box27702_1_gram70_left := by decide +kernel

private def box27702_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram70_run0 0 0 1 11 (127400994550576) true).map Grid.toRows)
private def box27702_1_gram70_right : Option (Grid 12) := box27702_1_gram70_rightRows.map Grid.ofRows
private theorem box27702_1_gram70_right_eq : splitChild? row27702Orientation.signs box27702_1_gram70_run0 0 0 1 11 (127400994550576) true = box27702_1_gram70_right := by decide +kernel

private def box27702_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram70_left.bind (run row27702Orientation.signs 4 0x534184b154b143b1))).map Grid.toRows)
private def box27702_1_gram71_run0 : Option (Grid 12) := box27702_1_gram71_run0Rows.map Grid.ofRows
private theorem box27702_1_gram71_run0_eq : (box27702_1_gram70_left.bind (run row27702Orientation.signs 4 0x534184b154b143b1)) = box27702_1_gram71_run0 := by decide +kernel

private theorem box27702_1_gram71_run : box27702_1_gram70_left.bind (run row27702Orientation.signs 4 0x534184b154b143b1) = box27702_1_gram71_run0 :=
  box27702_1_gram71_run0_eq

private def box27702_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram71_run0 0 0 3 11 (-84820567155311) false).map Grid.toRows)
private def box27702_1_gram71_left : Option (Grid 12) := box27702_1_gram71_leftRows.map Grid.ofRows
private theorem box27702_1_gram71_left_eq : splitChild? row27702Orientation.signs box27702_1_gram71_run0 0 0 3 11 (-84820567155311) false = box27702_1_gram71_left := by decide +kernel

private def box27702_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram71_run0 0 0 3 11 (-84820567155311) true).map Grid.toRows)
private def box27702_1_gram71_right : Option (Grid 12) := box27702_1_gram71_rightRows.map Grid.ofRows
private theorem box27702_1_gram71_right_eq : splitChild? row27702Orientation.signs box27702_1_gram71_run0 0 0 3 11 (-84820567155311) true = box27702_1_gram71_right := by decide +kernel

private def box27702_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram71_left.bind (run row27702Orientation.signs 32 0xa274a472a2b1ba2142b021b0b240a4b842a7ba53a29121909140a4b892b6ba85849390838563b2638091a98186b963b9a9b8a3b898b365b391b380b343b1b031))).map Grid.toRows)
private def box27702_1_gram72_run0 : Option (Grid 12) := box27702_1_gram72_run0Rows.map Grid.ofRows
private theorem box27702_1_gram72_run0_eq : (box27702_1_gram71_left.bind (run row27702Orientation.signs 32 0xa274a472a2b1ba2142b021b0b240a4b842a7ba53a29121909140a4b892b6ba85849390838563b2638091a98186b963b9a9b8a3b898b365b391b380b343b1b031)) = box27702_1_gram72_run0 := by decide +kernel

private theorem box27702_1_gram72_run : box27702_1_gram71_left.bind (run row27702Orientation.signs 32 0xa274a472a2b1ba2142b021b0b240a4b842a7ba53a29121909140a4b892b6ba85849390838563b2638091a98186b963b9a9b8a3b898b365b391b380b343b1b031) = box27702_1_gram72_run0 :=
  box27702_1_gram72_run0_eq

def box27702_1_gram72 : Tree 12 := .close 32 0xa274a472a2b1ba2142b021b0b240a4b842a7ba53a29121909140a4b892b6ba85849390838563b2638091a98186b963b9a9b8a3b898b365b391b380b343b1b031
private theorem box27702_1_gram72_checked : box27702_1_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram71_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram72_run (by decide +kernel)

private def box27702_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram71_right.bind (run row27702Orientation.signs 10 0x219092b6b26386b365b321b063b998b391b3b263))).map Grid.toRows)
private def box27702_1_gram73_run0 : Option (Grid 12) := box27702_1_gram73_run0Rows.map Grid.ofRows
private theorem box27702_1_gram73_run0_eq : (box27702_1_gram71_right.bind (run row27702Orientation.signs 10 0x219092b6b26386b365b321b063b998b391b3b263)) = box27702_1_gram73_run0 := by decide +kernel

private theorem box27702_1_gram73_run : box27702_1_gram71_right.bind (run row27702Orientation.signs 10 0x219092b6b26386b365b321b063b998b391b3b263) = box27702_1_gram73_run0 :=
  box27702_1_gram73_run0_eq

private def box27702_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram73_run0 0 0 1 11 (116128968518482) false).map Grid.toRows)
private def box27702_1_gram73_left : Option (Grid 12) := box27702_1_gram73_leftRows.map Grid.ofRows
private theorem box27702_1_gram73_left_eq : splitChild? row27702Orientation.signs box27702_1_gram73_run0 0 0 1 11 (116128968518482) false = box27702_1_gram73_left := by decide +kernel

private def box27702_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram73_run0 0 0 1 11 (116128968518482) true).map Grid.toRows)
private def box27702_1_gram73_right : Option (Grid 12) := box27702_1_gram73_rightRows.map Grid.ofRows
private theorem box27702_1_gram73_right_eq : splitChild? row27702Orientation.signs box27702_1_gram73_run0 0 0 1 11 (116128968518482) true = box27702_1_gram73_right := by decide +kernel

private def box27702_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram73_left.bind (run row27702Orientation.signs 31 0xb2a4ba84a274849343b2a472a2b1ba81a481ba2121b0b240321042a781b38163a2b1403142b021b0a4b861b5ba8565b384938563b26353b143b1b0313210))).map Grid.toRows)
private def box27702_1_gram74_run0 : Option (Grid 12) := box27702_1_gram74_run0Rows.map Grid.ofRows
private theorem box27702_1_gram74_run0_eq : (box27702_1_gram73_left.bind (run row27702Orientation.signs 31 0xb2a4ba84a274849343b2a472a2b1ba81a481ba2121b0b240321042a781b38163a2b1403142b021b0a4b861b5ba8565b384938563b26353b143b1b0313210)) = box27702_1_gram74_run0 := by decide +kernel

private theorem box27702_1_gram74_run : box27702_1_gram73_left.bind (run row27702Orientation.signs 31 0xb2a4ba84a274849343b2a472a2b1ba81a481ba2121b0b240321042a781b38163a2b1403142b021b0a4b861b5ba8565b384938563b26353b143b1b0313210) = box27702_1_gram74_run0 :=
  box27702_1_gram74_run0_eq

def box27702_1_gram74 : Tree 12 := .close 31 0xb2a4ba84a274849343b2a472a2b1ba81a481ba2121b0b240321042a781b38163a2b1403142b021b0a4b861b5ba8565b384938563b26353b143b1b0313210
private theorem box27702_1_gram74_checked : box27702_1_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram74_run (by decide +kernel)

private def box27702_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram73_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b892b6a1b591b38493b26343b1ba81b041b0313210))).map Grid.toRows)
private def box27702_1_gram75_run0 : Option (Grid 12) := box27702_1_gram75_run0Rows.map Grid.ofRows
private theorem box27702_1_gram75_run0_eq : (box27702_1_gram73_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b892b6a1b591b38493b26343b1ba81b041b0313210)) = box27702_1_gram75_run0 := by decide +kernel

private theorem box27702_1_gram75_run : box27702_1_gram73_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b892b6a1b591b38493b26343b1ba81b041b0313210) = box27702_1_gram75_run0 :=
  box27702_1_gram75_run0_eq

def box27702_1_gram75 : Tree 12 := .close 17 0xb42042a7a291a98121b0a9b8a4b892b6a1b591b38493b26343b1ba81b041b0313210
private theorem box27702_1_gram75_checked : box27702_1_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram75_run (by decide +kernel)

def box27702_1_gram73 : Tree 12 := .split 10 0x219092b6b26386b365b321b063b998b391b3b263 1 11 (116128968518482) box27702_1_gram74 box27702_1_gram75
private theorem box27702_1_gram73_checked : box27702_1_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram73_run box27702_1_gram73_left_eq box27702_1_gram73_right_eq box27702_1_gram74_checked box27702_1_gram75_checked

def box27702_1_gram71 : Tree 12 := .split 4 0x534184b154b143b1 3 11 (-84820567155311) box27702_1_gram72 box27702_1_gram73
private theorem box27702_1_gram71_checked : box27702_1_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram70_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram71_run box27702_1_gram71_left_eq box27702_1_gram71_right_eq box27702_1_gram72_checked box27702_1_gram73_checked

private def box27702_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram70_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b8a1b581b48493914384b143b1ba81b041b431b031))).map Grid.toRows)
private def box27702_1_gram76_run0 : Option (Grid 12) := box27702_1_gram76_run0Rows.map Grid.ofRows
private theorem box27702_1_gram76_run0_eq : (box27702_1_gram70_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b8a1b581b48493914384b143b1ba81b041b431b031)) = box27702_1_gram76_run0 := by decide +kernel

private theorem box27702_1_gram76_run : box27702_1_gram70_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b8a1b581b48493914384b143b1ba81b041b431b031) = box27702_1_gram76_run0 :=
  box27702_1_gram76_run0_eq

def box27702_1_gram76 : Tree 12 := .close 17 0xb42042a7a291a98121b0a9b8a4b8a1b581b48493914384b143b1ba81b041b431b031
private theorem box27702_1_gram76_checked : box27702_1_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram76_run (by decide +kernel)

def box27702_1_gram70 : Tree 12 := .split 5 0x549063b998b350b1b031 1 11 (127400994550576) box27702_1_gram71 box27702_1_gram76
private theorem box27702_1_gram70_checked : box27702_1_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram69_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram70_run box27702_1_gram70_left_eq box27702_1_gram70_right_eq box27702_1_gram71_checked box27702_1_gram76_checked

private def box27702_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram69_right.bind (run row27702Orientation.signs 13 0x92b682b6b386b26386b998b3b38686b943b963b8a6b598b365b3))).map Grid.toRows)
private def box27702_1_gram77_run0 : Option (Grid 12) := box27702_1_gram77_run0Rows.map Grid.ofRows
private theorem box27702_1_gram77_run0_eq : (box27702_1_gram69_right.bind (run row27702Orientation.signs 13 0x92b682b6b386b26386b998b3b38686b943b963b8a6b598b365b3)) = box27702_1_gram77_run0 := by decide +kernel

private theorem box27702_1_gram77_run : box27702_1_gram69_right.bind (run row27702Orientation.signs 13 0x92b682b6b386b26386b998b3b38686b943b963b8a6b598b365b3) = box27702_1_gram77_run0 :=
  box27702_1_gram77_run0_eq

private def box27702_1_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram77_run0 0 0 1 11 (127400994550576) false).map Grid.toRows)
private def box27702_1_gram77_left : Option (Grid 12) := box27702_1_gram77_leftRows.map Grid.ofRows
private theorem box27702_1_gram77_left_eq : splitChild? row27702Orientation.signs box27702_1_gram77_run0 0 0 1 11 (127400994550576) false = box27702_1_gram77_left := by decide +kernel

private def box27702_1_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram77_run0 0 0 1 11 (127400994550576) true).map Grid.toRows)
private def box27702_1_gram77_right : Option (Grid 12) := box27702_1_gram77_rightRows.map Grid.ofRows
private theorem box27702_1_gram77_right_eq : splitChild? row27702Orientation.signs box27702_1_gram77_run0 0 0 1 11 (127400994550576) true = box27702_1_gram77_right := by decide +kernel

private def box27702_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram77_left.bind (run row27702Orientation.signs 14 0x21b0b263321021b065b3b2635341321054b121b0549061b550b1b031))).map Grid.toRows)
private def box27702_1_gram78_run0 : Option (Grid 12) := box27702_1_gram78_run0Rows.map Grid.ofRows
private theorem box27702_1_gram78_run0_eq : (box27702_1_gram77_left.bind (run row27702Orientation.signs 14 0x21b0b263321021b065b3b2635341321054b121b0549061b550b1b031)) = box27702_1_gram78_run0 := by decide +kernel

private theorem box27702_1_gram78_run : box27702_1_gram77_left.bind (run row27702Orientation.signs 14 0x21b0b263321021b065b3b2635341321054b121b0549061b550b1b031) = box27702_1_gram78_run0 :=
  box27702_1_gram78_run0_eq

private def box27702_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram78_run0 0 0 1 11 (116128968518482) false).map Grid.toRows)
private def box27702_1_gram78_left : Option (Grid 12) := box27702_1_gram78_leftRows.map Grid.ofRows
private theorem box27702_1_gram78_left_eq : splitChild? row27702Orientation.signs box27702_1_gram78_run0 0 0 1 11 (116128968518482) false = box27702_1_gram78_left := by decide +kernel

private def box27702_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram78_run0 0 0 1 11 (116128968518482) true).map Grid.toRows)
private def box27702_1_gram78_right : Option (Grid 12) := box27702_1_gram78_rightRows.map Grid.ofRows
private theorem box27702_1_gram78_right_eq : splitChild? row27702Orientation.signs box27702_1_gram78_run0 0 0 1 11 (116128968518482) true = box27702_1_gram78_right := by decide +kernel

private def box27702_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram78_left.bind (run row27702Orientation.signs 25 0xa62121306120321021a881636053a162a681a281536182613261602121b061b865b381b361b3b26353b1a2b132b150b1b031))).map Grid.toRows)
private def box27702_1_gram79_run0 : Option (Grid 12) := box27702_1_gram79_run0Rows.map Grid.ofRows
private theorem box27702_1_gram79_run0_eq : (box27702_1_gram78_left.bind (run row27702Orientation.signs 25 0xa62121306120321021a881636053a162a681a281536182613261602121b061b865b381b361b3b26353b1a2b132b150b1b031)) = box27702_1_gram79_run0 := by decide +kernel

private theorem box27702_1_gram79_run : box27702_1_gram78_left.bind (run row27702Orientation.signs 25 0xa62121306120321021a881636053a162a681a281536182613261602121b061b865b381b361b3b26353b1a2b132b150b1b031) = box27702_1_gram79_run0 :=
  box27702_1_gram79_run0_eq

def box27702_1_gram79 : Tree 12 := .close 25 0xa62121306120321021a881636053a162a681a281536182613261602121b061b865b381b361b3b26353b1a2b132b150b1b031
private theorem box27702_1_gram79_checked : box27702_1_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram78_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram79_run (by decide +kernel)

private def box27702_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram78_right.bind (run row27702Orientation.signs 32 0x8042803282a1a26182613241a62142909240213042a792b632b442b3b2638163a672a4727642a681a481a28182613261321061b842a781b561b385639053a2b1a481534142b021b0a1b581b561b5ba8565b364b384938563b26354b153b143b150b1ba81b0313210))).map Grid.toRows)
private def box27702_1_gram80_run0 : Option (Grid 12) := box27702_1_gram80_run0Rows.map Grid.ofRows
private theorem box27702_1_gram80_run0_eq : (box27702_1_gram78_right.bind (run row27702Orientation.signs 32 0x8042803282a1a26182613241a62142909240213042a792b632b442b3b2638163a672a4727642a681a481a28182613261321061b842a781b561b385639053a2b1a481534142b021b0a1b581b561b5ba8565b364b384938563b26354b153b143b150b1ba81b0313210)) = box27702_1_gram80_run0 := by decide +kernel

private def box27702_1_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram80_run0.bind (run row27702Orientation.signs 20 0x8042803282a1a26182613241a62142909240213042a792b632b442b3b2638163a672a4727642a681))).map Grid.toRows)
private def box27702_1_gram80_run32 : Option (Grid 12) := box27702_1_gram80_run32Rows.map Grid.ofRows
private theorem box27702_1_gram80_run32_eq : (box27702_1_gram80_run0.bind (run row27702Orientation.signs 20 0x8042803282a1a26182613241a62142909240213042a792b632b442b3b2638163a672a4727642a681)) = box27702_1_gram80_run32 := by decide +kernel

private theorem box27702_1_gram80_run : box27702_1_gram78_right.bind (run row27702Orientation.signs 52 0x8042803282a1a26182613241a62142909240213042a792b632b442b3b2638163a672a4727642a681a481a28182613261321061b842a781b561b385639053a2b1a481534142b021b0a1b581b561b5ba8565b364b384938563b26354b153b143b150b1ba81b0313210) = box27702_1_gram80_run32 :=
  run_from_eq row27702Orientation.signs 32 20 0x8042803282a1a26182613241a62142909240213042a792b632b442b3b2638163a672a4727642a681a481a28182613261321061b842a781b561b385639053a2b1a481534142b021b0a1b581b561b5ba8565b364b384938563b26354b153b143b150b1ba81b0313210 box27702_1_gram80_run0_eq (box27702_1_gram80_run32_eq)

def box27702_1_gram80 : Tree 12 := .close 52 0x8042803282a1a26182613241a62142909240213042a792b632b442b3b2638163a672a4727642a681a481a28182613261321061b842a781b561b385639053a2b1a481534142b021b0a1b581b561b5ba8565b364b384938563b26354b153b143b150b1ba81b0313210
private theorem box27702_1_gram80_checked : box27702_1_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram78_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram80_run (by decide +kernel)

def box27702_1_gram78 : Tree 12 := .split 14 0x21b0b263321021b065b3b2635341321054b121b0549061b550b1b031 1 11 (116128968518482) box27702_1_gram79 box27702_1_gram80
private theorem box27702_1_gram78_checked : box27702_1_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram77_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram78_run box27702_1_gram78_left_eq box27702_1_gram78_right_eq box27702_1_gram79_checked box27702_1_gram80_checked

private def box27702_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram77_right.bind (run row27702Orientation.signs 31 0x4290924042a792b6a281b240824042a79083a2918091a9818261403142b021b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_1_gram81_run0 : Option (Grid 12) := box27702_1_gram81_run0Rows.map Grid.ofRows
private theorem box27702_1_gram81_run0_eq : (box27702_1_gram77_right.bind (run row27702Orientation.signs 31 0x4290924042a792b6a281b240824042a79083a2918091a9818261403142b021b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031)) = box27702_1_gram81_run0 := by decide +kernel

private theorem box27702_1_gram81_run : box27702_1_gram77_right.bind (run row27702Orientation.signs 31 0x4290924042a792b6a281b240824042a79083a2918091a9818261403142b021b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031) = box27702_1_gram81_run0 :=
  box27702_1_gram81_run0_eq

def box27702_1_gram81 : Tree 12 := .close 31 0x4290924042a792b6a281b240824042a79083a2918091a9818261403142b021b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031
private theorem box27702_1_gram81_checked : box27702_1_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram77_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram81_run (by decide +kernel)

def box27702_1_gram77 : Tree 12 := .split 13 0x92b682b6b386b26386b998b3b38686b943b963b8a6b598b365b3 1 11 (127400994550576) box27702_1_gram78 box27702_1_gram81
private theorem box27702_1_gram77_checked : box27702_1_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram69_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram77_run box27702_1_gram77_left_eq box27702_1_gram77_right_eq box27702_1_gram78_checked box27702_1_gram81_checked

def box27702_1_gram69 : Tree 12 := .split 1 0xa1b5 3 11 (-70656860402522) box27702_1_gram70 box27702_1_gram77
private theorem box27702_1_gram69_checked : box27702_1_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram68_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram69_run box27702_1_gram69_left_eq box27702_1_gram69_right_eq box27702_1_gram70_checked box27702_1_gram77_checked

private def box27702_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram68_right.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_1_gram82_run0 : Option (Grid 12) := box27702_1_gram82_run0Rows.map Grid.ofRows
private theorem box27702_1_gram82_run0_eq : (box27702_1_gram68_right.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_1_gram82_run0 := by decide +kernel

private theorem box27702_1_gram82_run : box27702_1_gram68_right.bind (run row27702Orientation.signs 1 0x43b1) = box27702_1_gram82_run0 :=
  box27702_1_gram82_run0_eq

def box27702_1_gram82 : Tree 12 := .close 1 0x43b1
private theorem box27702_1_gram82_checked : box27702_1_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram82_run (by decide +kernel)

def box27702_1_gram68 : Tree 12 := .split 1 0xb386 1 11 (149945046614763) box27702_1_gram69 box27702_1_gram82
private theorem box27702_1_gram68_checked : box27702_1_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram66_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram68_run box27702_1_gram68_left_eq box27702_1_gram68_right_eq box27702_1_gram69_checked box27702_1_gram82_checked

def box27702_1_gram66 : Tree 12 := .split 2 0xba81b041 3 11 (-98984273908099) box27702_1_gram67 box27702_1_gram68
theorem box27702_1_gram66_checked : box27702_1_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram66_run box27702_1_gram66_left_eq box27702_1_gram66_right_eq box27702_1_gram67_checked box27702_1_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
