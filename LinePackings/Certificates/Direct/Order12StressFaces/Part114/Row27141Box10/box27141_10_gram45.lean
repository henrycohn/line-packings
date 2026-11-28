module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds

/-! # Gram checks for row 27141 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27141_10_gram45_run : box27141_10_gram25_right.bind (run row27141Orientation.signs 0 0x0) = box27141_10_gram25_right :=
  run_from_zero row27141Orientation.signs 0 box27141_10_gram25_right

private def box27141_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram25_right 0 0 1 6 (140631616471862) false).map Grid.toRows)
private def box27141_10_gram45_left : Option (Grid 12) := box27141_10_gram45_leftRows.map Grid.ofRows
private theorem box27141_10_gram45_left_eq : splitChild? row27141Orientation.signs box27141_10_gram25_right 0 0 1 6 (140631616471862) false = box27141_10_gram45_left := by decide +kernel

private def box27141_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram25_right 0 0 1 6 (140631616471862) true).map Grid.toRows)
private def box27141_10_gram45_right : Option (Grid 12) := box27141_10_gram45_rightRows.map Grid.ofRows
private theorem box27141_10_gram45_right_eq : splitChild? row27141Orientation.signs box27141_10_gram25_right 0 0 1 6 (140631616471862) true = box27141_10_gram45_right := by decide +kernel

private def box27141_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram45_left.bind (run row27141Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27141_10_gram46_run0 : Option (Grid 12) := box27141_10_gram46_run0Rows.map Grid.ofRows
private theorem box27141_10_gram46_run0_eq : (box27141_10_gram45_left.bind (run row27141Orientation.signs 1 0x5061)) = box27141_10_gram46_run0 := by decide +kernel

private theorem box27141_10_gram46_run : box27141_10_gram45_left.bind (run row27141Orientation.signs 1 0x5061) = box27141_10_gram46_run0 :=
  box27141_10_gram46_run0_eq

private def box27141_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram46_run0 0 0 4 6 (-38374570824841) false).map Grid.toRows)
private def box27141_10_gram46_left : Option (Grid 12) := box27141_10_gram46_leftRows.map Grid.ofRows
private theorem box27141_10_gram46_left_eq : splitChild? row27141Orientation.signs box27141_10_gram46_run0 0 0 4 6 (-38374570824841) false = box27141_10_gram46_left := by decide +kernel

private def box27141_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram46_run0 0 0 4 6 (-38374570824841) true).map Grid.toRows)
private def box27141_10_gram46_right : Option (Grid 12) := box27141_10_gram46_rightRows.map Grid.ofRows
private theorem box27141_10_gram46_right_eq : splitChild? row27141Orientation.signs box27141_10_gram46_run0 0 0 4 6 (-38374570824841) true = box27141_10_gram46_right := by decide +kernel

private def box27141_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram46_left.bind (run row27141Orientation.signs 19 0x21303250526121303250526121303250526121303250526121306394504193a463a4a9645461))).map Grid.toRows)
private def box27141_10_gram47_run0 : Option (Grid 12) := box27141_10_gram47_run0Rows.map Grid.ofRows
private theorem box27141_10_gram47_run0_eq : (box27141_10_gram46_left.bind (run row27141Orientation.signs 19 0x21303250526121303250526121303250526121303250526121306394504193a463a4a9645461)) = box27141_10_gram47_run0 := by decide +kernel

private theorem box27141_10_gram47_run : box27141_10_gram46_left.bind (run row27141Orientation.signs 19 0x21303250526121303250526121303250526121303250526121306394504193a463a4a9645461) = box27141_10_gram47_run0 :=
  box27141_10_gram47_run0_eq

private def box27141_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram47_run0 0 0 1 6 (129428272864710) false).map Grid.toRows)
private def box27141_10_gram47_left : Option (Grid 12) := box27141_10_gram47_leftRows.map Grid.ofRows
private theorem box27141_10_gram47_left_eq : splitChild? row27141Orientation.signs box27141_10_gram47_run0 0 0 1 6 (129428272864710) false = box27141_10_gram47_left := by decide +kernel

private def box27141_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram47_run0 0 0 1 6 (129428272864710) true).map Grid.toRows)
private def box27141_10_gram47_right : Option (Grid 12) := box27141_10_gram47_rightRows.map Grid.ofRows
private theorem box27141_10_gram47_right_eq : splitChild? row27141Orientation.signs box27141_10_gram47_run0 0 0 1 6 (129428272864710) true = box27141_10_gram47_right := by decide +kernel

private def box27141_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram47_left.bind (run row27141Orientation.signs 14 0xb186b16586b1b6818640b16586948064b65484635463865363416041))).map Grid.toRows)
private def box27141_10_gram48_run0 : Option (Grid 12) := box27141_10_gram48_run0Rows.map Grid.ofRows
private theorem box27141_10_gram48_run0_eq : (box27141_10_gram47_left.bind (run row27141Orientation.signs 14 0xb186b16586b1b6818640b16586948064b65484635463865363416041)) = box27141_10_gram48_run0 := by decide +kernel

private theorem box27141_10_gram48_run : box27141_10_gram47_left.bind (run row27141Orientation.signs 14 0xb186b16586b1b6818640b16586948064b65484635463865363416041) = box27141_10_gram48_run0 :=
  box27141_10_gram48_run0_eq

def box27141_10_gram48 : Tree 12 := .close 14 0xb186b16586b1b6818640b16586948064b65484635463865363416041
private theorem box27141_10_gram48_checked : box27141_10_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram48_run (by decide +kernel)

private def box27141_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram47_right.bind (run row27141Orientation.signs 32 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964a864a16452a38463a65398b1b681928186413250a94082a7a287b1658694a094b68491849084a964a864a3648164806484638263a653a253a05398b186b1b4815261b45153415041325086402130b1658694a3648064b6548463526398b1546152616341534150418631216032505410631086b9b165b6915461526150616041))).map Grid.toRows)
private def box27141_10_gram49_run0 : Option (Grid 12) := box27141_10_gram49_run0Rows.map Grid.ofRows
private theorem box27141_10_gram49_run0_eq : (box27141_10_gram47_right.bind (run row27141Orientation.signs 32 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964a864a16452a38463a65398b1b681928186413250a94082a7a287b1658694a094b68491849084a964a864a3648164806484638263a653a253a05398b186b1b4815261b45153415041325086402130b1658694a3648064b6548463526398b1546152616341534150418631216032505410631086b9b165b6915461526150616041)) = box27141_10_gram49_run0 := by decide +kernel

private def box27141_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram49_run0.bind (run row27141Orientation.signs 32 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964a864a16452a38463a65398b1b681928186413250a94082a7a287b1658694a094b68491849084a964a864a3648164806484638263a653a253a05398b186b1b481))).map Grid.toRows)
private def box27141_10_gram49_run32 : Option (Grid 12) := box27141_10_gram49_run32Rows.map Grid.ofRows
private theorem box27141_10_gram49_run32_eq : (box27141_10_gram49_run0.bind (run row27141Orientation.signs 32 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964a864a16452a38463a65398b1b681928186413250a94082a7a287b1658694a094b68491849084a964a864a3648164806484638263a653a253a05398b186b1b481)) = box27141_10_gram49_run32 := by decide +kernel

private def box27141_10_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram49_run32.bind (run row27141Orientation.signs 16 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964))).map Grid.toRows)
private def box27141_10_gram49_run64 : Option (Grid 12) := box27141_10_gram49_run64Rows.map Grid.ofRows
private theorem box27141_10_gram49_run64_eq : (box27141_10_gram49_run32.bind (run row27141Orientation.signs 16 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964)) = box27141_10_gram49_run64 := by decide +kernel

private theorem box27141_10_gram49_run : box27141_10_gram47_right.bind (run row27141Orientation.signs 80 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964a864a16452a38463a65398b1b681928186413250a94082a7a287b1658694a094b68491849084a964a864a3648164806484638263a653a253a05398b186b1b4815261b45153415041325086402130b1658694a3648064b6548463526398b1546152616341534150418631216032505410631086b9b165b6915461526150616041) = box27141_10_gram49_run64 :=
  run_from_eq row27141Orientation.signs 32 48 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964a864a16452a38463a65398b1b681928186413250a94082a7a287b1658694a094b68491849084a964a864a3648164806484638263a653a253a05398b186b1b4815261b45153415041325086402130b1658694a3648064b6548463526398b1546152616341534150418631216032505410631086b9b165b6915461526150616041 box27141_10_gram49_run0_eq (run_from_eq row27141Orientation.signs 32 16 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964a864a16452a38463a65398b1b681928186413250a94082a7a287b1658694a094b68491849084a964a864a3648164806484638263a653a253a05398b186b1b481 box27141_10_gram49_run32_eq (box27141_10_gram49_run64_eq))

def box27141_10_gram49 : Tree 12 := .close 80 0xa251521021b882a7a287b296a296829692862186b16521658694a1949184a964a864a16452a38463a65398b1b681928186413250a94082a7a287b1658694a094b68491849084a964a864a3648164806484638263a653a253a05398b186b1b4815261b45153415041325086402130b1658694a3648064b6548463526398b1546152616341534150418631216032505410631086b9b165b6915461526150616041
private theorem box27141_10_gram49_checked : box27141_10_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram49_run (by decide +kernel)

def box27141_10_gram47 : Tree 12 := .split 19 0x21303250526121303250526121303250526121303250526121306394504193a463a4a9645461 1 6 (129428272864710) box27141_10_gram48 box27141_10_gram49
private theorem box27141_10_gram47_checked : box27141_10_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram47_run box27141_10_gram47_left_eq box27141_10_gram47_right_eq box27141_10_gram48_checked box27141_10_gram49_checked

private def box27141_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram46_right.bind (run row27141Orientation.signs 17 0xb186b6848164846386b18640b16586b4806484638631b640b410b065506163416041))).map Grid.toRows)
private def box27141_10_gram50_run0 : Option (Grid 12) := box27141_10_gram50_run0Rows.map Grid.ofRows
private theorem box27141_10_gram50_run0_eq : (box27141_10_gram46_right.bind (run row27141Orientation.signs 17 0xb186b6848164846386b18640b16586b4806484638631b640b410b065506163416041)) = box27141_10_gram50_run0 := by decide +kernel

private theorem box27141_10_gram50_run : box27141_10_gram46_right.bind (run row27141Orientation.signs 17 0xb186b6848164846386b18640b16586b4806484638631b640b410b065506163416041) = box27141_10_gram50_run0 :=
  box27141_10_gram50_run0_eq

def box27141_10_gram50 : Tree 12 := .close 17 0xb186b6848164846386b18640b16586b4806484638631b640b410b065506163416041
private theorem box27141_10_gram50_checked : box27141_10_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram50_run (by decide +kernel)

def box27141_10_gram46 : Tree 12 := .split 1 0x5061 4 6 (-38374570824841) box27141_10_gram47 box27141_10_gram50
private theorem box27141_10_gram46_checked : box27141_10_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram46_run box27141_10_gram46_left_eq box27141_10_gram46_right_eq box27141_10_gram47_checked box27141_10_gram50_checked

private def box27141_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram45_right.bind (run row27141Orientation.signs 9 0x86b998b185b1a041b165a164b69150616041))).map Grid.toRows)
private def box27141_10_gram51_run0 : Option (Grid 12) := box27141_10_gram51_run0Rows.map Grid.ofRows
private theorem box27141_10_gram51_run0_eq : (box27141_10_gram45_right.bind (run row27141Orientation.signs 9 0x86b998b185b1a041b165a164b69150616041)) = box27141_10_gram51_run0 := by decide +kernel

private theorem box27141_10_gram51_run : box27141_10_gram45_right.bind (run row27141Orientation.signs 9 0x86b998b185b1a041b165a164b69150616041) = box27141_10_gram51_run0 :=
  box27141_10_gram51_run0_eq

private def box27141_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram51_run0 0 0 4 6 (-38374570824841) false).map Grid.toRows)
private def box27141_10_gram51_left : Option (Grid 12) := box27141_10_gram51_leftRows.map Grid.ofRows
private theorem box27141_10_gram51_left_eq : splitChild? row27141Orientation.signs box27141_10_gram51_run0 0 0 4 6 (-38374570824841) false = box27141_10_gram51_left := by decide +kernel

private def box27141_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram51_run0 0 0 4 6 (-38374570824841) true).map Grid.toRows)
private def box27141_10_gram51_right : Option (Grid 12) := box27141_10_gram51_rightRows.map Grid.ofRows
private theorem box27141_10_gram51_right_eq : splitChild? row27141Orientation.signs box27141_10_gram51_run0 0 0 4 6 (-38374570824841) true = box27141_10_gram51_right := by decide +kernel

private def box27141_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram51_left.bind (run row27141Orientation.signs 9 0x869484a376a2a891634063a4a96452616041))).map Grid.toRows)
private def box27141_10_gram52_run0 : Option (Grid 12) := box27141_10_gram52_run0Rows.map Grid.ofRows
private theorem box27141_10_gram52_run0_eq : (box27141_10_gram51_left.bind (run row27141Orientation.signs 9 0x869484a376a2a891634063a4a96452616041)) = box27141_10_gram52_run0 := by decide +kernel

private theorem box27141_10_gram52_run : box27141_10_gram51_left.bind (run row27141Orientation.signs 9 0x869484a376a2a891634063a4a96452616041) = box27141_10_gram52_run0 :=
  box27141_10_gram52_run0_eq

private def box27141_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram52_run0 0 0 1 6 (151834960079014) false).map Grid.toRows)
private def box27141_10_gram52_left : Option (Grid 12) := box27141_10_gram52_leftRows.map Grid.ofRows
private theorem box27141_10_gram52_left_eq : splitChild? row27141Orientation.signs box27141_10_gram52_run0 0 0 1 6 (151834960079014) false = box27141_10_gram52_left := by decide +kernel

private def box27141_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram52_run0 0 0 1 6 (151834960079014) true).map Grid.toRows)
private def box27141_10_gram52_right : Option (Grid 12) := box27141_10_gram52_rightRows.map Grid.ofRows
private theorem box27141_10_gram52_right_eq : splitChild? row27141Orientation.signs box27141_10_gram52_run0 0 0 1 6 (151834960079014) true = box27141_10_gram52_right := by decide +kernel

private def box27141_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram52_left.bind (run row27141Orientation.signs 4 0x5261504154615061))).map Grid.toRows)
private def box27141_10_gram53_run0 : Option (Grid 12) := box27141_10_gram53_run0Rows.map Grid.ofRows
private theorem box27141_10_gram53_run0_eq : (box27141_10_gram52_left.bind (run row27141Orientation.signs 4 0x5261504154615061)) = box27141_10_gram53_run0 := by decide +kernel

private theorem box27141_10_gram53_run : box27141_10_gram52_left.bind (run row27141Orientation.signs 4 0x5261504154615061) = box27141_10_gram53_run0 :=
  box27141_10_gram53_run0_eq

private def box27141_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram53_run0 0 0 4 6 (-45358996805136) false).map Grid.toRows)
private def box27141_10_gram53_left : Option (Grid 12) := box27141_10_gram53_leftRows.map Grid.ofRows
private theorem box27141_10_gram53_left_eq : splitChild? row27141Orientation.signs box27141_10_gram53_run0 0 0 4 6 (-45358996805136) false = box27141_10_gram53_left := by decide +kernel

private def box27141_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram53_run0 0 0 4 6 (-45358996805136) true).map Grid.toRows)
private def box27141_10_gram53_right : Option (Grid 12) := box27141_10_gram53_rightRows.map Grid.ofRows
private theorem box27141_10_gram53_right_eq : splitChild? row27141Orientation.signs box27141_10_gram53_run0 0 0 4 6 (-45358996805136) true = box27141_10_gram53_right := by decide +kernel

private def box27141_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram53_left.bind (run row27141Orientation.signs 32 0xa263a65363a253a2a352526121303210a287216552a3a891826132a0a28721658694918452a38463a263a06298b1a8918261a28786949184a863846398b1826198408640869480949184846398b1984086402130869480949184906484639043325086408694936480648463526398b1504186313250634093a48694a964a364a1649164846354616341604186316340))).map Grid.toRows)
private def box27141_10_gram54_run0 : Option (Grid 12) := box27141_10_gram54_run0Rows.map Grid.ofRows
private theorem box27141_10_gram54_run0_eq : (box27141_10_gram53_left.bind (run row27141Orientation.signs 32 0xa263a65363a253a2a352526121303210a287216552a3a891826132a0a28721658694918452a38463a263a06298b1a8918261a28786949184a863846398b1826198408640869480949184846398b1984086402130869480949184906484639043325086408694936480648463526398b1504186313250634093a48694a964a364a1649164846354616341604186316340)) = box27141_10_gram54_run0 := by decide +kernel

private def box27141_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram54_run0.bind (run row27141Orientation.signs 32 0xa263a65363a253a2a352526121303210a287216552a3a891826132a0a28721658694918452a38463a263a06298b1a8918261a28786949184a863846398b1826198408640869480949184846398b19840))).map Grid.toRows)
private def box27141_10_gram54_run32 : Option (Grid 12) := box27141_10_gram54_run32Rows.map Grid.ofRows
private theorem box27141_10_gram54_run32_eq : (box27141_10_gram54_run0.bind (run row27141Orientation.signs 32 0xa263a65363a253a2a352526121303210a287216552a3a891826132a0a28721658694918452a38463a263a06298b1a8918261a28786949184a863846398b1826198408640869480949184846398b19840)) = box27141_10_gram54_run32 := by decide +kernel

private def box27141_10_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram54_run32.bind (run row27141Orientation.signs 8 0xa263a65363a253a2a352526121303210))).map Grid.toRows)
private def box27141_10_gram54_run64 : Option (Grid 12) := box27141_10_gram54_run64Rows.map Grid.ofRows
private theorem box27141_10_gram54_run64_eq : (box27141_10_gram54_run32.bind (run row27141Orientation.signs 8 0xa263a65363a253a2a352526121303210)) = box27141_10_gram54_run64 := by decide +kernel

private theorem box27141_10_gram54_run : box27141_10_gram53_left.bind (run row27141Orientation.signs 72 0xa263a65363a253a2a352526121303210a287216552a3a891826132a0a28721658694918452a38463a263a06298b1a8918261a28786949184a863846398b1826198408640869480949184846398b1984086402130869480949184906484639043325086408694936480648463526398b1504186313250634093a48694a964a364a1649164846354616341604186316340) = box27141_10_gram54_run64 :=
  run_from_eq row27141Orientation.signs 32 40 0xa263a65363a253a2a352526121303210a287216552a3a891826132a0a28721658694918452a38463a263a06298b1a8918261a28786949184a863846398b1826198408640869480949184846398b1984086402130869480949184906484639043325086408694936480648463526398b1504186313250634093a48694a964a364a1649164846354616341604186316340 box27141_10_gram54_run0_eq (run_from_eq row27141Orientation.signs 32 8 0xa263a65363a253a2a352526121303210a287216552a3a891826132a0a28721658694918452a38463a263a06298b1a8918261a28786949184a863846398b1826198408640869480949184846398b19840 box27141_10_gram54_run32_eq (box27141_10_gram54_run64_eq))

def box27141_10_gram54 : Tree 12 := .close 72 0xa263a65363a253a2a352526121303210a287216552a3a891826132a0a28721658694918452a38463a263a06298b1a8918261a28786949184a863846398b1826198408640869480949184846398b1984086402130869480949184906484639043325086408694936480648463526398b1504186313250634093a48694a964a364a1649164846354616341604186316340
private theorem box27141_10_gram54_checked : box27141_10_gram54.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram54_run (by decide +kernel)

private def box27141_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram53_right.bind (run row27141Orientation.signs 32 0x21862165869452a398b1534182a7a287b1659184a864846354638263a653a25398b1b68153413250864086949184806484635463526398b15341325086408694916480648463546350616341604186316340))).map Grid.toRows)
private def box27141_10_gram55_run0 : Option (Grid 12) := box27141_10_gram55_run0Rows.map Grid.ofRows
private theorem box27141_10_gram55_run0_eq : (box27141_10_gram53_right.bind (run row27141Orientation.signs 32 0x21862165869452a398b1534182a7a287b1659184a864846354638263a653a25398b1b68153413250864086949184806484635463526398b15341325086408694916480648463546350616341604186316340)) = box27141_10_gram55_run0 := by decide +kernel

private def box27141_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram55_run0.bind (run row27141Orientation.signs 9 0x21862165869452a398b1534182a7a287b165))).map Grid.toRows)
private def box27141_10_gram55_run32 : Option (Grid 12) := box27141_10_gram55_run32Rows.map Grid.ofRows
private theorem box27141_10_gram55_run32_eq : (box27141_10_gram55_run0.bind (run row27141Orientation.signs 9 0x21862165869452a398b1534182a7a287b165)) = box27141_10_gram55_run32 := by decide +kernel

private theorem box27141_10_gram55_run : box27141_10_gram53_right.bind (run row27141Orientation.signs 41 0x21862165869452a398b1534182a7a287b1659184a864846354638263a653a25398b1b68153413250864086949184806484635463526398b15341325086408694916480648463546350616341604186316340) = box27141_10_gram55_run32 :=
  run_from_eq row27141Orientation.signs 32 9 0x21862165869452a398b1534182a7a287b1659184a864846354638263a653a25398b1b68153413250864086949184806484635463526398b15341325086408694916480648463546350616341604186316340 box27141_10_gram55_run0_eq (box27141_10_gram55_run32_eq)

def box27141_10_gram55 : Tree 12 := .close 41 0x21862165869452a398b1534182a7a287b1659184a864846354638263a653a25398b1b68153413250864086949184806484635463526398b15341325086408694916480648463546350616341604186316340
private theorem box27141_10_gram55_checked : box27141_10_gram55.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram55_run (by decide +kernel)

def box27141_10_gram53 : Tree 12 := .split 4 0x5261504154615061 4 6 (-45358996805136) box27141_10_gram54 box27141_10_gram55
private theorem box27141_10_gram53_checked : box27141_10_gram53.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram53_run box27141_10_gram53_left_eq box27141_10_gram53_right_eq box27141_10_gram54_checked box27141_10_gram55_checked

private def box27141_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram52_right.bind (run row27141Orientation.signs 32 0xa386a8768694a8638463a6536382867298628632763282b1b28182a7b29673868694a8638463a263a6538632763253418621325086407320541082a78694926480648463a2634263a65398b186b1a8915341504121604250325063405410b1658694a964a364a164916484635263a65350437062b691546150616341604186313250))).map Grid.toRows)
private def box27141_10_gram56_run0 : Option (Grid 12) := box27141_10_gram56_run0Rows.map Grid.ofRows
private theorem box27141_10_gram56_run0_eq : (box27141_10_gram52_right.bind (run row27141Orientation.signs 32 0xa386a8768694a8638463a6536382867298628632763282b1b28182a7b29673868694a8638463a263a6538632763253418621325086407320541082a78694926480648463a2634263a65398b186b1a8915341504121604250325063405410b1658694a964a364a164916484635263a65350437062b691546150616341604186313250)) = box27141_10_gram56_run0 := by decide +kernel

private def box27141_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram56_run0.bind (run row27141Orientation.signs 32 0xa386a8768694a8638463a6536382867298628632763282b1b28182a7b29673868694a8638463a263a6538632763253418621325086407320541082a7869492648064))).map Grid.toRows)
private def box27141_10_gram56_run32 : Option (Grid 12) := box27141_10_gram56_run32Rows.map Grid.ofRows
private theorem box27141_10_gram56_run32_eq : (box27141_10_gram56_run0.bind (run row27141Orientation.signs 32 0xa386a8768694a8638463a6536382867298628632763282b1b28182a7b29673868694a8638463a263a6538632763253418621325086407320541082a7869492648064)) = box27141_10_gram56_run32 := by decide +kernel

private def box27141_10_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram56_run32.bind (run row27141Orientation.signs 1 0xa386))).map Grid.toRows)
private def box27141_10_gram56_run64 : Option (Grid 12) := box27141_10_gram56_run64Rows.map Grid.ofRows
private theorem box27141_10_gram56_run64_eq : (box27141_10_gram56_run32.bind (run row27141Orientation.signs 1 0xa386)) = box27141_10_gram56_run64 := by decide +kernel

private theorem box27141_10_gram56_run : box27141_10_gram52_right.bind (run row27141Orientation.signs 65 0xa386a8768694a8638463a6536382867298628632763282b1b28182a7b29673868694a8638463a263a6538632763253418621325086407320541082a78694926480648463a2634263a65398b186b1a8915341504121604250325063405410b1658694a964a364a164916484635263a65350437062b691546150616341604186313250) = box27141_10_gram56_run64 :=
  run_from_eq row27141Orientation.signs 32 33 0xa386a8768694a8638463a6536382867298628632763282b1b28182a7b29673868694a8638463a263a6538632763253418621325086407320541082a78694926480648463a2634263a65398b186b1a8915341504121604250325063405410b1658694a964a364a164916484635263a65350437062b691546150616341604186313250 box27141_10_gram56_run0_eq (run_from_eq row27141Orientation.signs 32 1 0xa386a8768694a8638463a6536382867298628632763282b1b28182a7b29673868694a8638463a263a6538632763253418621325086407320541082a7869492648064 box27141_10_gram56_run32_eq (box27141_10_gram56_run64_eq))

def box27141_10_gram56 : Tree 12 := .close 65 0xa386a8768694a8638463a6536382867298628632763282b1b28182a7b29673868694a8638463a263a6538632763253418621325086407320541082a78694926480648463a2634263a65398b186b1a8915341504121604250325063405410b1658694a964a364a164916484635263a65350437062b691546150616341604186313250
private theorem box27141_10_gram56_checked : box27141_10_gram56.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram56_run (by decide +kernel)

def box27141_10_gram52 : Tree 12 := .split 9 0x869484a376a2a891634063a4a96452616041 1 6 (151834960079014) box27141_10_gram53 box27141_10_gram56
private theorem box27141_10_gram52_checked : box27141_10_gram52.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram52_run box27141_10_gram52_left_eq box27141_10_gram52_right_eq box27141_10_gram53_checked box27141_10_gram56_checked

private def box27141_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram51_right.bind (run row27141Orientation.signs 1 0x84a3))).map Grid.toRows)
private def box27141_10_gram57_run0 : Option (Grid 12) := box27141_10_gram57_run0Rows.map Grid.ofRows
private theorem box27141_10_gram57_run0_eq : (box27141_10_gram51_right.bind (run row27141Orientation.signs 1 0x84a3)) = box27141_10_gram57_run0 := by decide +kernel

private theorem box27141_10_gram57_run : box27141_10_gram51_right.bind (run row27141Orientation.signs 1 0x84a3) = box27141_10_gram57_run0 :=
  box27141_10_gram57_run0_eq

private def box27141_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram57_run0 0 0 1 6 (151834960079014) false).map Grid.toRows)
private def box27141_10_gram57_left : Option (Grid 12) := box27141_10_gram57_leftRows.map Grid.ofRows
private theorem box27141_10_gram57_left_eq : splitChild? row27141Orientation.signs box27141_10_gram57_run0 0 0 1 6 (151834960079014) false = box27141_10_gram57_left := by decide +kernel

private def box27141_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram57_run0 0 0 1 6 (151834960079014) true).map Grid.toRows)
private def box27141_10_gram57_right : Option (Grid 12) := box27141_10_gram57_rightRows.map Grid.ofRows
private theorem box27141_10_gram57_right_eq : splitChild? row27141Orientation.signs box27141_10_gram57_run0 0 0 1 6 (151834960079014) true = box27141_10_gram57_right := by decide +kernel

private def box27141_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram57_left.bind (run row27141Orientation.signs 32 0x21b882a78296b265b1652165b684a864816452a38463a2635263a65398b186b1b281b451864153413250213082a7a287b2968296b1659184a864a36492648164b6548463a26352634263a65386b154b1b681b48154615341504142604250325086408064846354638653546152615061634160416310))).map Grid.toRows)
private def box27141_10_gram58_run0 : Option (Grid 12) := box27141_10_gram58_run0Rows.map Grid.ofRows
private theorem box27141_10_gram58_run0_eq : (box27141_10_gram57_left.bind (run row27141Orientation.signs 32 0x21b882a78296b265b1652165b684a864816452a38463a2635263a65398b186b1b281b451864153413250213082a7a287b2968296b1659184a864a36492648164b6548463a26352634263a65386b154b1b681b48154615341504142604250325086408064846354638653546152615061634160416310)) = box27141_10_gram58_run0 := by decide +kernel

private def box27141_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram58_run0.bind (run row27141Orientation.signs 27 0x21b882a78296b265b1652165b684a864816452a38463a2635263a65398b186b1b281b451864153413250213082a7a287b2968296b165))).map Grid.toRows)
private def box27141_10_gram58_run32 : Option (Grid 12) := box27141_10_gram58_run32Rows.map Grid.ofRows
private theorem box27141_10_gram58_run32_eq : (box27141_10_gram58_run0.bind (run row27141Orientation.signs 27 0x21b882a78296b265b1652165b684a864816452a38463a2635263a65398b186b1b281b451864153413250213082a7a287b2968296b165)) = box27141_10_gram58_run32 := by decide +kernel

private theorem box27141_10_gram58_run : box27141_10_gram57_left.bind (run row27141Orientation.signs 59 0x21b882a78296b265b1652165b684a864816452a38463a2635263a65398b186b1b281b451864153413250213082a7a287b2968296b1659184a864a36492648164b6548463a26352634263a65386b154b1b681b48154615341504142604250325086408064846354638653546152615061634160416310) = box27141_10_gram58_run32 :=
  run_from_eq row27141Orientation.signs 32 27 0x21b882a78296b265b1652165b684a864816452a38463a2635263a65398b186b1b281b451864153413250213082a7a287b2968296b1659184a864a36492648164b6548463a26352634263a65386b154b1b681b48154615341504142604250325086408064846354638653546152615061634160416310 box27141_10_gram58_run0_eq (box27141_10_gram58_run32_eq)

def box27141_10_gram58 : Tree 12 := .close 59 0x21b882a78296b265b1652165b684a864816452a38463a2635263a65398b186b1b281b451864153413250213082a7a287b2968296b1659184a864a36492648164b6548463a26352634263a65386b154b1b681b48154615341504142604250325086408064846354638653546152615061634160416310
private theorem box27141_10_gram58_checked : box27141_10_gram58.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram58_run (by decide +kernel)

private def box27141_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram57_right.bind (run row27141Orientation.signs 8 0x42503250b165b6915461526150616041))).map Grid.toRows)
private def box27141_10_gram59_run0 : Option (Grid 12) := box27141_10_gram59_run0Rows.map Grid.ofRows
private theorem box27141_10_gram59_run0_eq : (box27141_10_gram57_right.bind (run row27141Orientation.signs 8 0x42503250b165b6915461526150616041)) = box27141_10_gram59_run0 := by decide +kernel

private theorem box27141_10_gram59_run : box27141_10_gram57_right.bind (run row27141Orientation.signs 8 0x42503250b165b6915461526150616041) = box27141_10_gram59_run0 :=
  box27141_10_gram59_run0_eq

private def box27141_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram59_run0 0 0 4 6 (-31390144844546) false).map Grid.toRows)
private def box27141_10_gram59_left : Option (Grid 12) := box27141_10_gram59_leftRows.map Grid.ofRows
private theorem box27141_10_gram59_left_eq : splitChild? row27141Orientation.signs box27141_10_gram59_run0 0 0 4 6 (-31390144844546) false = box27141_10_gram59_left := by decide +kernel

private def box27141_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram59_run0 0 0 4 6 (-31390144844546) true).map Grid.toRows)
private def box27141_10_gram59_right : Option (Grid 12) := box27141_10_gram59_rightRows.map Grid.ofRows
private theorem box27141_10_gram59_right_eq : splitChild? row27141Orientation.signs box27141_10_gram59_run0 0 0 4 6 (-31390144844546) true = box27141_10_gram59_right := by decide +kernel

private def box27141_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram59_left.bind (run row27141Orientation.signs 32 0x82a78694a8638463863282a7a8638632864082a786948064a8638463864086948463804382b1b281213082a786948463a263325084a65263a65398b182b1a891504186316340b296a964a3649264916442635461634160416340))).map Grid.toRows)
private def box27141_10_gram60_run0 : Option (Grid 12) := box27141_10_gram60_run0Rows.map Grid.ofRows
private theorem box27141_10_gram60_run0_eq : (box27141_10_gram59_left.bind (run row27141Orientation.signs 32 0x82a78694a8638463863282a7a8638632864082a786948064a8638463864086948463804382b1b281213082a786948463a263325084a65263a65398b182b1a891504186316340b296a964a3649264916442635461634160416340)) = box27141_10_gram60_run0 := by decide +kernel

private def box27141_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram60_run0.bind (run row27141Orientation.signs 13 0x82a78694a8638463863282a7a8638632864082a786948064a863))).map Grid.toRows)
private def box27141_10_gram60_run32 : Option (Grid 12) := box27141_10_gram60_run32Rows.map Grid.ofRows
private theorem box27141_10_gram60_run32_eq : (box27141_10_gram60_run0.bind (run row27141Orientation.signs 13 0x82a78694a8638463863282a7a8638632864082a786948064a863)) = box27141_10_gram60_run32 := by decide +kernel

private theorem box27141_10_gram60_run : box27141_10_gram59_left.bind (run row27141Orientation.signs 45 0x82a78694a8638463863282a7a8638632864082a786948064a8638463864086948463804382b1b281213082a786948463a263325084a65263a65398b182b1a891504186316340b296a964a3649264916442635461634160416340) = box27141_10_gram60_run32 :=
  run_from_eq row27141Orientation.signs 32 13 0x82a78694a8638463863282a7a8638632864082a786948064a8638463864086948463804382b1b281213082a786948463a263325084a65263a65398b182b1a891504186316340b296a964a3649264916442635461634160416340 box27141_10_gram60_run0_eq (box27141_10_gram60_run32_eq)

private def box27141_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram60_run32 0 0 1 6 (157436631882590) false).map Grid.toRows)
private def box27141_10_gram60_left : Option (Grid 12) := box27141_10_gram60_leftRows.map Grid.ofRows
private theorem box27141_10_gram60_left_eq : splitChild? row27141Orientation.signs box27141_10_gram60_run32 0 0 1 6 (157436631882590) false = box27141_10_gram60_left := by decide +kernel

private def box27141_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram60_run32 0 0 1 6 (157436631882590) true).map Grid.toRows)
private def box27141_10_gram60_right : Option (Grid 12) := box27141_10_gram60_rightRows.map Grid.ofRows
private theorem box27141_10_gram60_right_eq : splitChild? row27141Orientation.signs box27141_10_gram60_run32 0 0 1 6 (157436631882590) true = box27141_10_gram60_right := by decide +kernel

private def box27141_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram60_left.bind (run row27141Orientation.signs 18 0xa872a862863282b12160219882a7a287b1658694a8648463a263a6538632536163416041))).map Grid.toRows)
private def box27141_10_gram61_run0 : Option (Grid 12) := box27141_10_gram61_run0Rows.map Grid.ofRows
private theorem box27141_10_gram61_run0_eq : (box27141_10_gram60_left.bind (run row27141Orientation.signs 18 0xa872a862863282b12160219882a7a287b1658694a8648463a263a6538632536163416041)) = box27141_10_gram61_run0 := by decide +kernel

private theorem box27141_10_gram61_run : box27141_10_gram60_left.bind (run row27141Orientation.signs 18 0xa872a862863282b12160219882a7a287b1658694a8648463a263a6538632536163416041) = box27141_10_gram61_run0 :=
  box27141_10_gram61_run0_eq

def box27141_10_gram61 : Tree 12 := .close 18 0xa872a862863282b12160219882a7a287b1658694a8648463a263a6538632536163416041
private theorem box27141_10_gram61_checked : box27141_10_gram61.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram61_run (by decide +kernel)

private def box27141_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram60_right.bind (run row27141Orientation.signs 24 0xa28782968694a8638463a263a653863298b1534132506340541082a79164a863a263a653863254615361506163416041))).map Grid.toRows)
private def box27141_10_gram62_run0 : Option (Grid 12) := box27141_10_gram62_run0Rows.map Grid.ofRows
private theorem box27141_10_gram62_run0_eq : (box27141_10_gram60_right.bind (run row27141Orientation.signs 24 0xa28782968694a8638463a263a653863298b1534132506340541082a79164a863a263a653863254615361506163416041)) = box27141_10_gram62_run0 := by decide +kernel

private theorem box27141_10_gram62_run : box27141_10_gram60_right.bind (run row27141Orientation.signs 24 0xa28782968694a8638463a263a653863298b1534132506340541082a79164a863a263a653863254615361506163416041) = box27141_10_gram62_run0 :=
  box27141_10_gram62_run0_eq

def box27141_10_gram62 : Tree 12 := .close 24 0xa28782968694a8638463a263a653863298b1534132506340541082a79164a863a263a653863254615361506163416041
private theorem box27141_10_gram62_checked : box27141_10_gram62.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram62_run (by decide +kernel)

def box27141_10_gram60 : Tree 12 := .split 45 0x82a78694a8638463863282a7a8638632864082a786948064a8638463864086948463804382b1b281213082a786948463a263325084a65263a65398b182b1a891504186316340b296a964a3649264916442635461634160416340 1 6 (157436631882590) box27141_10_gram61 box27141_10_gram62
private theorem box27141_10_gram60_checked : box27141_10_gram60.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram60_run box27141_10_gram60_left_eq box27141_10_gram60_right_eq box27141_10_gram61_checked box27141_10_gram62_checked

private def box27141_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram59_right.bind (run row27141Orientation.signs 32 0x21b882a7a8648463a263a653863286b182b1b2815341213082a7b296b695a8649564a3649264a2634263a6535461534132508640a364846354635263806150616341604186316340))).map Grid.toRows)
private def box27141_10_gram63_run0 : Option (Grid 12) := box27141_10_gram63_run0Rows.map Grid.ofRows
private theorem box27141_10_gram63_run0_eq : (box27141_10_gram59_right.bind (run row27141Orientation.signs 32 0x21b882a7a8648463a263a653863286b182b1b2815341213082a7b296b695a8649564a3649264a2634263a6535461534132508640a364846354635263806150616341604186316340)) = box27141_10_gram63_run0 := by decide +kernel

private def box27141_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram63_run0.bind (run row27141Orientation.signs 4 0x21b882a7a8648463))).map Grid.toRows)
private def box27141_10_gram63_run32 : Option (Grid 12) := box27141_10_gram63_run32Rows.map Grid.ofRows
private theorem box27141_10_gram63_run32_eq : (box27141_10_gram63_run0.bind (run row27141Orientation.signs 4 0x21b882a7a8648463)) = box27141_10_gram63_run32 := by decide +kernel

private theorem box27141_10_gram63_run : box27141_10_gram59_right.bind (run row27141Orientation.signs 36 0x21b882a7a8648463a263a653863286b182b1b2815341213082a7b296b695a8649564a3649264a2634263a6535461534132508640a364846354635263806150616341604186316340) = box27141_10_gram63_run32 :=
  run_from_eq row27141Orientation.signs 32 4 0x21b882a7a8648463a263a653863286b182b1b2815341213082a7b296b695a8649564a3649264a2634263a6535461534132508640a364846354635263806150616341604186316340 box27141_10_gram63_run0_eq (box27141_10_gram63_run32_eq)

def box27141_10_gram63 : Tree 12 := .close 36 0x21b882a7a8648463a263a653863286b182b1b2815341213082a7b296b695a8649564a3649264a2634263a6535461534132508640a364846354635263806150616341604186316340
private theorem box27141_10_gram63_checked : box27141_10_gram63.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram63_run (by decide +kernel)

def box27141_10_gram59 : Tree 12 := .split 8 0x42503250b165b6915461526150616041 4 6 (-31390144844546) box27141_10_gram60 box27141_10_gram63
private theorem box27141_10_gram59_checked : box27141_10_gram59.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram59_run box27141_10_gram59_left_eq box27141_10_gram59_right_eq box27141_10_gram60_checked box27141_10_gram63_checked

def box27141_10_gram57 : Tree 12 := .split 1 0x84a3 1 6 (151834960079014) box27141_10_gram58 box27141_10_gram59
private theorem box27141_10_gram57_checked : box27141_10_gram57.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram57_run box27141_10_gram57_left_eq box27141_10_gram57_right_eq box27141_10_gram58_checked box27141_10_gram59_checked

def box27141_10_gram51 : Tree 12 := .split 9 0x86b998b185b1a041b165a164b69150616041 4 6 (-38374570824841) box27141_10_gram52 box27141_10_gram57
private theorem box27141_10_gram51_checked : box27141_10_gram51.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram51_run box27141_10_gram51_left_eq box27141_10_gram51_right_eq box27141_10_gram52_checked box27141_10_gram57_checked

def box27141_10_gram45 : Tree 12 := .split 0 0x0 1 6 (140631616471862) box27141_10_gram46 box27141_10_gram51
theorem box27141_10_gram45_checked : box27141_10_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram45_run box27141_10_gram45_left_eq box27141_10_gram45_right_eq box27141_10_gram46_checked box27141_10_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
