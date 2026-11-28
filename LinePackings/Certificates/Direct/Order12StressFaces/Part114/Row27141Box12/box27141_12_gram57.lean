module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

/-! # Gram checks for row 27141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram49_right.bind (run row27141Orientation.signs 6 0xa041b165a164b69150616041))).map Grid.toRows)
private def box27141_12_gram57_run0 : Option (Grid 12) := box27141_12_gram57_run0Rows.map Grid.ofRows
private theorem box27141_12_gram57_run0_eq : (box27141_12_gram49_right.bind (run row27141Orientation.signs 6 0xa041b165a164b69150616041)) = box27141_12_gram57_run0 := by decide +kernel

private theorem box27141_12_gram57_run : box27141_12_gram49_right.bind (run row27141Orientation.signs 6 0xa041b165a164b69150616041) = box27141_12_gram57_run0 :=
  box27141_12_gram57_run0_eq

private def box27141_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram57_run0 0 0 4 6 (-40220147551615) false).map Grid.toRows)
private def box27141_12_gram57_left : Option (Grid 12) := box27141_12_gram57_leftRows.map Grid.ofRows
private theorem box27141_12_gram57_left_eq : splitChild? row27141Orientation.signs box27141_12_gram57_run0 0 0 4 6 (-40220147551615) false = box27141_12_gram57_left := by decide +kernel

private def box27141_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram57_run0 0 0 4 6 (-40220147551615) true).map Grid.toRows)
private def box27141_12_gram57_right : Option (Grid 12) := box27141_12_gram57_rightRows.map Grid.ofRows
private theorem box27141_12_gram57_right_eq : splitChild? row27141Orientation.signs box27141_12_gram57_run0 0 0 4 6 (-40220147551615) true = box27141_12_gram57_right := by decide +kernel

private def box27141_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram57_left.bind (run row27141Orientation.signs 13 0x84a3a8915261213086b998b15041634074a663a4a96454616041))).map Grid.toRows)
private def box27141_12_gram58_run0 : Option (Grid 12) := box27141_12_gram58_run0Rows.map Grid.ofRows
private theorem box27141_12_gram58_run0_eq : (box27141_12_gram57_left.bind (run row27141Orientation.signs 13 0x84a3a8915261213086b998b15041634074a663a4a96454616041)) = box27141_12_gram58_run0 := by decide +kernel

private theorem box27141_12_gram58_run : box27141_12_gram57_left.bind (run row27141Orientation.signs 13 0x84a3a8915261213086b998b15041634074a663a4a96454616041) = box27141_12_gram58_run0 :=
  box27141_12_gram58_run0_eq

private def box27141_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram58_run0 0 0 1 6 (152984946046492) false).map Grid.toRows)
private def box27141_12_gram58_left : Option (Grid 12) := box27141_12_gram58_leftRows.map Grid.ofRows
private theorem box27141_12_gram58_left_eq : splitChild? row27141Orientation.signs box27141_12_gram58_run0 0 0 1 6 (152984946046492) false = box27141_12_gram58_left := by decide +kernel

private def box27141_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram58_run0 0 0 1 6 (152984946046492) true).map Grid.toRows)
private def box27141_12_gram58_right : Option (Grid 12) := box27141_12_gram58_rightRows.map Grid.ofRows
private theorem box27141_12_gram58_right_eq : splitChild? row27141Orientation.signs box27141_12_gram58_run0 0 0 1 6 (152984946046492) true = box27141_12_gram58_right := by decide +kernel

private def box27141_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram58_left.bind (run row27141Orientation.signs 5 0x84a3b165a36463413250))).map Grid.toRows)
private def box27141_12_gram59_run0 : Option (Grid 12) := box27141_12_gram59_run0Rows.map Grid.ofRows
private theorem box27141_12_gram59_run0_eq : (box27141_12_gram58_left.bind (run row27141Orientation.signs 5 0x84a3b165a36463413250)) = box27141_12_gram59_run0 := by decide +kernel

private theorem box27141_12_gram59_run : box27141_12_gram58_left.bind (run row27141Orientation.signs 5 0x84a3b165a36463413250) = box27141_12_gram59_run0 :=
  box27141_12_gram59_run0_eq

private def box27141_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram59_run0 0 0 4 6 (-47036140585194) false).map Grid.toRows)
private def box27141_12_gram59_left : Option (Grid 12) := box27141_12_gram59_leftRows.map Grid.ofRows
private theorem box27141_12_gram59_left_eq : splitChild? row27141Orientation.signs box27141_12_gram59_run0 0 0 4 6 (-47036140585194) false = box27141_12_gram59_left := by decide +kernel

private def box27141_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram59_run0 0 0 4 6 (-47036140585194) true).map Grid.toRows)
private def box27141_12_gram59_right : Option (Grid 12) := box27141_12_gram59_rightRows.map Grid.ofRows
private theorem box27141_12_gram59_right_eq : splitChild? row27141Orientation.signs box27141_12_gram59_run0 0 0 4 6 (-47036140585194) true = box27141_12_gram59_right := by decide +kernel

private def box27141_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram59_left.bind (run row27141Orientation.signs 32 0x8640869484638640869480948463864086948094846386408694809490648463904332508694936498b150417340634074a693a4a964a36491645263706254615061634160418631))).map Grid.toRows)
private def box27141_12_gram60_run0 : Option (Grid 12) := box27141_12_gram60_run0Rows.map Grid.ofRows
private theorem box27141_12_gram60_run0_eq : (box27141_12_gram59_left.bind (run row27141Orientation.signs 32 0x8640869484638640869480948463864086948094846386408694809490648463904332508694936498b150417340634074a693a4a964a36491645263706254615061634160418631)) = box27141_12_gram60_run0 := by decide +kernel

private def box27141_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram60_run0.bind (run row27141Orientation.signs 4 0x8640869484638640))).map Grid.toRows)
private def box27141_12_gram60_run32 : Option (Grid 12) := box27141_12_gram60_run32Rows.map Grid.ofRows
private theorem box27141_12_gram60_run32_eq : (box27141_12_gram60_run0.bind (run row27141Orientation.signs 4 0x8640869484638640)) = box27141_12_gram60_run32 := by decide +kernel

private theorem box27141_12_gram60_run : box27141_12_gram59_left.bind (run row27141Orientation.signs 36 0x8640869484638640869480948463864086948094846386408694809490648463904332508694936498b150417340634074a693a4a964a36491645263706254615061634160418631) = box27141_12_gram60_run32 :=
  run_from_eq row27141Orientation.signs 32 4 0x8640869484638640869480948463864086948094846386408694809490648463904332508694936498b150417340634074a693a4a964a36491645263706254615061634160418631 box27141_12_gram60_run0_eq (box27141_12_gram60_run32_eq)

private def box27141_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram60_run32 0 0 1 6 (147424385658277) false).map Grid.toRows)
private def box27141_12_gram60_left : Option (Grid 12) := box27141_12_gram60_leftRows.map Grid.ofRows
private theorem box27141_12_gram60_left_eq : splitChild? row27141Orientation.signs box27141_12_gram60_run32 0 0 1 6 (147424385658277) false = box27141_12_gram60_left := by decide +kernel

private def box27141_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram60_run32 0 0 1 6 (147424385658277) true).map Grid.toRows)
private def box27141_12_gram60_right : Option (Grid 12) := box27141_12_gram60_rightRows.map Grid.ofRows
private theorem box27141_12_gram60_right_eq : splitChild? row27141Orientation.signs box27141_12_gram60_run32 0 0 1 6 (147424385658277) true = box27141_12_gram60_right := by decide +kernel

private def box27141_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram60_left.bind (run row27141Orientation.signs 32 0x7186716571a48694986475a37563846374637632862132a082a7a28773a6738621868694a8638463a263a6538672a0627632826153413250541082a7a2877386869452a3a8638463a263a65376a25341504186213250541082a7a287a863a263a653546153618261506163412160))).map Grid.toRows)
private def box27141_12_gram61_run0 : Option (Grid 12) := box27141_12_gram61_run0Rows.map Grid.ofRows
private theorem box27141_12_gram61_run0_eq : (box27141_12_gram60_left.bind (run row27141Orientation.signs 32 0x7186716571a48694986475a37563846374637632862132a082a7a28773a6738621868694a8638463a263a6538672a0627632826153413250541082a7a2877386869452a3a8638463a263a65376a25341504186213250541082a7a287a863a263a653546153618261506163412160)) = box27141_12_gram61_run0 := by decide +kernel

private def box27141_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram61_run0.bind (run row27141Orientation.signs 23 0x7186716571a48694986475a37563846374637632862132a082a7a28773a6738621868694a8638463a263a6538672))).map Grid.toRows)
private def box27141_12_gram61_run32 : Option (Grid 12) := box27141_12_gram61_run32Rows.map Grid.ofRows
private theorem box27141_12_gram61_run32_eq : (box27141_12_gram61_run0.bind (run row27141Orientation.signs 23 0x7186716571a48694986475a37563846374637632862132a082a7a28773a6738621868694a8638463a263a6538672)) = box27141_12_gram61_run32 := by decide +kernel

private theorem box27141_12_gram61_run : box27141_12_gram60_left.bind (run row27141Orientation.signs 55 0x7186716571a48694986475a37563846374637632862132a082a7a28773a6738621868694a8638463a263a6538672a0627632826153413250541082a7a2877386869452a3a8638463a263a65376a25341504186213250541082a7a287a863a263a653546153618261506163412160) = box27141_12_gram61_run32 :=
  run_from_eq row27141Orientation.signs 32 23 0x7186716571a48694986475a37563846374637632862132a082a7a28773a6738621868694a8638463a263a6538672a0627632826153413250541082a7a2877386869452a3a8638463a263a65376a25341504186213250541082a7a287a863a263a653546153618261506163412160 box27141_12_gram61_run0_eq (box27141_12_gram61_run32_eq)

def box27141_12_gram61 : Tree 12 := .close 55 0x7186716571a48694986475a37563846374637632862132a082a7a28773a6738621868694a8638463a263a6538672a0627632826153413250541082a7a2877386869452a3a8638463a263a65376a25341504186213250541082a7a287a863a263a653546153618261506163412160
private theorem box27141_12_gram61_checked : box27141_12_gram61.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram61_run (by decide +kernel)

private def box27141_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram60_right.bind (run row27141Orientation.signs 20 0xa862863282613250634082a7a2878694a864a8638463a263a6535043546153618261506163416041))).map Grid.toRows)
private def box27141_12_gram62_run0 : Option (Grid 12) := box27141_12_gram62_run0Rows.map Grid.ofRows
private theorem box27141_12_gram62_run0_eq : (box27141_12_gram60_right.bind (run row27141Orientation.signs 20 0xa862863282613250634082a7a2878694a864a8638463a263a6535043546153618261506163416041)) = box27141_12_gram62_run0 := by decide +kernel

private theorem box27141_12_gram62_run : box27141_12_gram60_right.bind (run row27141Orientation.signs 20 0xa862863282613250634082a7a2878694a864a8638463a263a6535043546153618261506163416041) = box27141_12_gram62_run0 :=
  box27141_12_gram62_run0_eq

def box27141_12_gram62 : Tree 12 := .close 20 0xa862863282613250634082a7a2878694a864a8638463a263a6535043546153618261506163416041
private theorem box27141_12_gram62_checked : box27141_12_gram62.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram62_run (by decide +kernel)

def box27141_12_gram60 : Tree 12 := .split 36 0x8640869484638640869480948463864086948094846386408694809490648463904332508694936498b150417340634074a693a4a964a36491645263706254615061634160418631 1 6 (147424385658277) box27141_12_gram61 box27141_12_gram62
private theorem box27141_12_gram60_checked : box27141_12_gram60.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram60_run box27141_12_gram60_left_eq box27141_12_gram60_right_eq box27141_12_gram61_checked box27141_12_gram62_checked

private def box27141_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram59_right.bind (run row27141Orientation.signs 10 0x8043846386948463869498b19164634186316340))).map Grid.toRows)
private def box27141_12_gram63_run0 : Option (Grid 12) := box27141_12_gram63_run0Rows.map Grid.ofRows
private theorem box27141_12_gram63_run0_eq : (box27141_12_gram59_right.bind (run row27141Orientation.signs 10 0x8043846386948463869498b19164634186316340)) = box27141_12_gram63_run0 := by decide +kernel

private theorem box27141_12_gram63_run : box27141_12_gram59_right.bind (run row27141Orientation.signs 10 0x8043846386948463869498b19164634186316340) = box27141_12_gram63_run0 :=
  box27141_12_gram63_run0_eq

private def box27141_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram63_run0 0 0 1 6 (147424385658277) false).map Grid.toRows)
private def box27141_12_gram63_left : Option (Grid 12) := box27141_12_gram63_leftRows.map Grid.ofRows
private theorem box27141_12_gram63_left_eq : splitChild? row27141Orientation.signs box27141_12_gram63_run0 0 0 1 6 (147424385658277) false = box27141_12_gram63_left := by decide +kernel

private def box27141_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram63_run0 0 0 1 6 (147424385658277) true).map Grid.toRows)
private def box27141_12_gram63_right : Option (Grid 12) := box27141_12_gram63_rightRows.map Grid.ofRows
private theorem box27141_12_gram63_right_eq : splitChild? row27141Orientation.signs box27141_12_gram63_run0 0 0 1 6 (147424385658277) true = box27141_12_gram63_right := by decide +kernel

private def box27141_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram63_left.bind (run row27141Orientation.signs 20 0xa287a863a2638263a6535341325086408694a364846354635263a653546153615061634160418640))).map Grid.toRows)
private def box27141_12_gram64_run0 : Option (Grid 12) := box27141_12_gram64_run0Rows.map Grid.ofRows
private theorem box27141_12_gram64_run0_eq : (box27141_12_gram63_left.bind (run row27141Orientation.signs 20 0xa287a863a2638263a6535341325086408694a364846354635263a653546153615061634160418640)) = box27141_12_gram64_run0 := by decide +kernel

private theorem box27141_12_gram64_run : box27141_12_gram63_left.bind (run row27141Orientation.signs 20 0xa287a863a2638263a6535341325086408694a364846354635263a653546153615061634160418640) = box27141_12_gram64_run0 :=
  box27141_12_gram64_run0_eq

def box27141_12_gram64 : Tree 12 := .close 20 0xa287a863a2638263a6535341325086408694a364846354635263a653546153615061634160418640
private theorem box27141_12_gram64_checked : box27141_12_gram64.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram64_run (by decide +kernel)

private def box27141_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram63_right.bind (run row27141Orientation.signs 32 0x63a886a763a7a687a3867386a87686949864a86384638672763282a773868672763273868694a8638463a263a6538632763282615341862132507320541082a78694a8638463a263a653706298b15341504121603250864063405410b1658694a364916484635263b6915461506163416041))).map Grid.toRows)
private def box27141_12_gram65_run0 : Option (Grid 12) := box27141_12_gram65_run0Rows.map Grid.ofRows
private theorem box27141_12_gram65_run0_eq : (box27141_12_gram63_right.bind (run row27141Orientation.signs 32 0x63a886a763a7a687a3867386a87686949864a86384638672763282a773868672763273868694a8638463a263a6538632763282615341862132507320541082a78694a8638463a263a653706298b15341504121603250864063405410b1658694a364916484635263b6915461506163416041)) = box27141_12_gram65_run0 := by decide +kernel

private def box27141_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram65_run0.bind (run row27141Orientation.signs 25 0x63a886a763a7a687a3867386a87686949864a86384638672763282a773868672763273868694a8638463a263a65386327632))).map Grid.toRows)
private def box27141_12_gram65_run32 : Option (Grid 12) := box27141_12_gram65_run32Rows.map Grid.ofRows
private theorem box27141_12_gram65_run32_eq : (box27141_12_gram65_run0.bind (run row27141Orientation.signs 25 0x63a886a763a7a687a3867386a87686949864a86384638672763282a773868672763273868694a8638463a263a65386327632)) = box27141_12_gram65_run32 := by decide +kernel

private theorem box27141_12_gram65_run : box27141_12_gram63_right.bind (run row27141Orientation.signs 57 0x63a886a763a7a687a3867386a87686949864a86384638672763282a773868672763273868694a8638463a263a6538632763282615341862132507320541082a78694a8638463a263a653706298b15341504121603250864063405410b1658694a364916484635263b6915461506163416041) = box27141_12_gram65_run32 :=
  run_from_eq row27141Orientation.signs 32 25 0x63a886a763a7a687a3867386a87686949864a86384638672763282a773868672763273868694a8638463a263a6538632763282615341862132507320541082a78694a8638463a263a653706298b15341504121603250864063405410b1658694a364916484635263b6915461506163416041 box27141_12_gram65_run0_eq (box27141_12_gram65_run32_eq)

def box27141_12_gram65 : Tree 12 := .close 57 0x63a886a763a7a687a3867386a87686949864a86384638672763282a773868672763273868694a8638463a263a6538632763282615341862132507320541082a78694a8638463a263a653706298b15341504121603250864063405410b1658694a364916484635263b6915461506163416041
private theorem box27141_12_gram65_checked : box27141_12_gram65.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram65_run (by decide +kernel)

def box27141_12_gram63 : Tree 12 := .split 10 0x8043846386948463869498b19164634186316340 1 6 (147424385658277) box27141_12_gram64 box27141_12_gram65
private theorem box27141_12_gram63_checked : box27141_12_gram63.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram63_run box27141_12_gram63_left_eq box27141_12_gram63_right_eq box27141_12_gram64_checked box27141_12_gram65_checked

def box27141_12_gram59 : Tree 12 := .split 5 0x84a3b165a36463413250 4 6 (-47036140585194) box27141_12_gram60 box27141_12_gram63
private theorem box27141_12_gram59_checked : box27141_12_gram59.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram59_run box27141_12_gram59_left_eq box27141_12_gram59_right_eq box27141_12_gram60_checked box27141_12_gram63_checked

private def box27141_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram58_right.bind (run row27141Orientation.signs 32 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a670a67386a8768694a96480647064a8638463a263a6538072976270628632763282b1b2819281534132507320541082a774a6b29690a486949264a8638463a263a6537062763298b186b15341504186314231216042503250734063405410b1658694a3649164a06490648463526350437062b691546150616341604186313250))).map Grid.toRows)
private def box27141_12_gram66_run0 : Option (Grid 12) := box27141_12_gram66_run0Rows.map Grid.ofRows
private theorem box27141_12_gram66_run0_eq : (box27141_12_gram58_right.bind (run row27141Orientation.signs 32 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a670a67386a8768694a96480647064a8638463a263a6538072976270628632763282b1b2819281534132507320541082a774a6b29690a486949264a8638463a263a6537062763298b186b15341504186314231216042503250734063405410b1658694a3649164a06490648463526350437062b691546150616341604186313250)) = box27141_12_gram66_run0 := by decide +kernel

private def box27141_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram66_run0.bind (run row27141Orientation.signs 32 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a670a67386a8768694a96480647064a8638463a263a6538072976270628632763282b1b2819281534132507320541082a774a6b29690a486949264a8638463a263))).map Grid.toRows)
private def box27141_12_gram66_run32 : Option (Grid 12) := box27141_12_gram66_run32Rows.map Grid.ofRows
private theorem box27141_12_gram66_run32_eq : (box27141_12_gram66_run0.bind (run row27141Orientation.signs 32 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a670a67386a8768694a96480647064a8638463a263a6538072976270628632763282b1b2819281534132507320541082a774a6b29690a486949264a8638463a263)) = box27141_12_gram66_run32 := by decide +kernel

private def box27141_12_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram66_run32.bind (run row27141Orientation.signs 26 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a6))).map Grid.toRows)
private def box27141_12_gram66_run64 : Option (Grid 12) := box27141_12_gram66_run64Rows.map Grid.ofRows
private theorem box27141_12_gram66_run64_eq : (box27141_12_gram66_run32.bind (run row27141Orientation.signs 26 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a6)) = box27141_12_gram66_run64 := by decide +kernel

private theorem box27141_12_gram66_run : box27141_12_gram58_right.bind (run row27141Orientation.signs 90 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a670a67386a8768694a96480647064a8638463a263a6538072976270628632763282b1b2819281534132507320541082a774a6b29690a486949264a8638463a263a6537062763298b186b15341504186314231216042503250734063405410b1658694a3649164a06490648463526350437062b691546150616341604186313250) = box27141_12_gram66_run64 :=
  run_from_eq row27141Orientation.signs 32 58 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a670a67386a8768694a96480647064a8638463a263a6538072976270628632763282b1b2819281534132507320541082a774a6b29690a486949264a8638463a263a6537062763298b186b15341504186314231216042503250734063405410b1658694a3649164a06490648463526350437062b691546150616341604186313250 box27141_12_gram66_run0_eq (run_from_eq row27141Orientation.signs 32 26 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a670a67386a8768694a96480647064a8638463a263a6538072976270628632763282b1b2819281534132507320541082a774a6b29690a486949264a8638463a263 box27141_12_gram66_run32_eq (box27141_12_gram66_run64_eq))

def box27141_12_gram66 : Tree 12 := .close 90 0x20767694709460949074906497a2a982a8729762746290627062763282b192814231982174a070a921b882a7a287a08797a674a670a67386a8768694a96480647064a8638463a263a6538072976270628632763282b1b2819281534132507320541082a774a6b29690a486949264a8638463a263a6537062763298b186b15341504186314231216042503250734063405410b1658694a3649164a06490648463526350437062b691546150616341604186313250
private theorem box27141_12_gram66_checked : box27141_12_gram66.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram66_run (by decide +kernel)

def box27141_12_gram58 : Tree 12 := .split 13 0x84a3a8915261213086b998b15041634074a663a4a96454616041 1 6 (152984946046492) box27141_12_gram59 box27141_12_gram66
private theorem box27141_12_gram58_checked : box27141_12_gram58.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram58_run box27141_12_gram58_left_eq box27141_12_gram58_right_eq box27141_12_gram59_checked box27141_12_gram66_checked

private def box27141_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram57_right.bind (run row27141Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27141_12_gram67_run0 : Option (Grid 12) := box27141_12_gram67_run0Rows.map Grid.ofRows
private theorem box27141_12_gram67_run0_eq : (box27141_12_gram57_right.bind (run row27141Orientation.signs 1 0x2130)) = box27141_12_gram67_run0 := by decide +kernel

private theorem box27141_12_gram67_run : box27141_12_gram57_right.bind (run row27141Orientation.signs 1 0x2130) = box27141_12_gram67_run0 :=
  box27141_12_gram67_run0_eq

private def box27141_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram67_run0 0 0 1 6 (152984946046492) false).map Grid.toRows)
private def box27141_12_gram67_left : Option (Grid 12) := box27141_12_gram67_leftRows.map Grid.ofRows
private theorem box27141_12_gram67_left_eq : splitChild? row27141Orientation.signs box27141_12_gram67_run0 0 0 1 6 (152984946046492) false = box27141_12_gram67_left := by decide +kernel

private def box27141_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram67_run0 0 0 1 6 (152984946046492) true).map Grid.toRows)
private def box27141_12_gram67_right : Option (Grid 12) := box27141_12_gram67_rightRows.map Grid.ofRows
private theorem box27141_12_gram67_right_eq : splitChild? row27141Orientation.signs box27141_12_gram67_run0 0 0 1 6 (152984946046492) true = box27141_12_gram67_right := by decide +kernel

private def box27141_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram67_left.bind (run row27141Orientation.signs 26 0x8043b48152612130846354635341325086b95463526398b195b15341504186313250b16554635461526150616341604163406310))).map Grid.toRows)
private def box27141_12_gram68_run0 : Option (Grid 12) := box27141_12_gram68_run0Rows.map Grid.ofRows
private theorem box27141_12_gram68_run0_eq : (box27141_12_gram67_left.bind (run row27141Orientation.signs 26 0x8043b48152612130846354635341325086b95463526398b195b15341504186313250b16554635461526150616341604163406310)) = box27141_12_gram68_run0 := by decide +kernel

private theorem box27141_12_gram68_run : box27141_12_gram67_left.bind (run row27141Orientation.signs 26 0x8043b48152612130846354635341325086b95463526398b195b15341504186313250b16554635461526150616341604163406310) = box27141_12_gram68_run0 :=
  box27141_12_gram68_run0_eq

private def box27141_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram68_run0 0 0 4 6 (-33404154518037) false).map Grid.toRows)
private def box27141_12_gram68_left : Option (Grid 12) := box27141_12_gram68_leftRows.map Grid.ofRows
private theorem box27141_12_gram68_left_eq : splitChild? row27141Orientation.signs box27141_12_gram68_run0 0 0 4 6 (-33404154518037) false = box27141_12_gram68_left := by decide +kernel

private def box27141_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram68_run0 0 0 4 6 (-33404154518037) true).map Grid.toRows)
private def box27141_12_gram68_right : Option (Grid 12) := box27141_12_gram68_rightRows.map Grid.ofRows
private theorem box27141_12_gram68_right_eq : splitChild? row27141Orientation.signs box27141_12_gram68_run0 0 0 4 6 (-33404154518037) true = box27141_12_gram68_right := by decide +kernel

private def box27141_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram68_left.bind (run row27141Orientation.signs 32 0x428774a642a6428682b5b26552a3856384635263a65376a26382863286b1b2818541325082a7a287b165a864a3648463a2635263a65386b182b153415041325086402130b296b695b1659564a3649264b654846352634263a6535461634153413250))).map Grid.toRows)
private def box27141_12_gram69_run0 : Option (Grid 12) := box27141_12_gram69_run0Rows.map Grid.ofRows
private theorem box27141_12_gram69_run0_eq : (box27141_12_gram68_left.bind (run row27141Orientation.signs 32 0x428774a642a6428682b5b26552a3856384635263a65376a26382863286b1b2818541325082a7a287b165a864a3648463a2635263a65386b182b153415041325086402130b296b695b1659564a3649264b654846352634263a6535461634153413250)) = box27141_12_gram69_run0 := by decide +kernel

private def box27141_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram69_run0.bind (run row27141Orientation.signs 17 0x428774a642a6428682b5b26552a3856384635263a65376a26382863286b1b2818541))).map Grid.toRows)
private def box27141_12_gram69_run32 : Option (Grid 12) := box27141_12_gram69_run32Rows.map Grid.ofRows
private theorem box27141_12_gram69_run32_eq : (box27141_12_gram69_run0.bind (run row27141Orientation.signs 17 0x428774a642a6428682b5b26552a3856384635263a65376a26382863286b1b2818541)) = box27141_12_gram69_run32 := by decide +kernel

private theorem box27141_12_gram69_run : box27141_12_gram68_left.bind (run row27141Orientation.signs 49 0x428774a642a6428682b5b26552a3856384635263a65376a26382863286b1b2818541325082a7a287b165a864a3648463a2635263a65386b182b153415041325086402130b296b695b1659564a3649264b654846352634263a6535461634153413250) = box27141_12_gram69_run32 :=
  run_from_eq row27141Orientation.signs 32 17 0x428774a642a6428682b5b26552a3856384635263a65376a26382863286b1b2818541325082a7a287b165a864a3648463a2635263a65386b182b153415041325086402130b296b695b1659564a3649264b654846352634263a6535461634153413250 box27141_12_gram69_run0_eq (box27141_12_gram69_run32_eq)

def box27141_12_gram69 : Tree 12 := .close 49 0x428774a642a6428682b5b26552a3856384635263a65376a26382863286b1b2818541325082a7a287b165a864a3648463a2635263a65386b182b153415041325086402130b296b695b1659564a3649264b654846352634263a6535461634153413250
private theorem box27141_12_gram69_checked : box27141_12_gram69.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram69_run (by decide +kernel)

private def box27141_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram68_right.bind (run row27141Orientation.signs 24 0xa287829686b4a86492648463a2634263a65398b186b1b4518641534132508640b165a3649164b6545461506163416041))).map Grid.toRows)
private def box27141_12_gram70_run0 : Option (Grid 12) := box27141_12_gram70_run0Rows.map Grid.ofRows
private theorem box27141_12_gram70_run0_eq : (box27141_12_gram68_right.bind (run row27141Orientation.signs 24 0xa287829686b4a86492648463a2634263a65398b186b1b4518641534132508640b165a3649164b6545461506163416041)) = box27141_12_gram70_run0 := by decide +kernel

private theorem box27141_12_gram70_run : box27141_12_gram68_right.bind (run row27141Orientation.signs 24 0xa287829686b4a86492648463a2634263a65398b186b1b4518641534132508640b165a3649164b6545461506163416041) = box27141_12_gram70_run0 :=
  box27141_12_gram70_run0_eq

def box27141_12_gram70 : Tree 12 := .close 24 0xa287829686b4a86492648463a2634263a65398b186b1b4518641534132508640b165a3649164b6545461506163416041
private theorem box27141_12_gram70_checked : box27141_12_gram70.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram70_run (by decide +kernel)

def box27141_12_gram68 : Tree 12 := .split 26 0x8043b48152612130846354635341325086b95463526398b195b15341504186313250b16554635461526150616341604163406310 4 6 (-33404154518037) box27141_12_gram69 box27141_12_gram70
private theorem box27141_12_gram68_checked : box27141_12_gram68.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram68_run box27141_12_gram68_left_eq box27141_12_gram68_right_eq box27141_12_gram69_checked box27141_12_gram70_checked

private def box27141_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram67_right.bind (run row27141Orientation.signs 12 0x325086b9526398b150413250634054615261506163416041))).map Grid.toRows)
private def box27141_12_gram71_run0 : Option (Grid 12) := box27141_12_gram71_run0Rows.map Grid.ofRows
private theorem box27141_12_gram71_run0_eq : (box27141_12_gram67_right.bind (run row27141Orientation.signs 12 0x325086b9526398b150413250634054615261506163416041)) = box27141_12_gram71_run0 := by decide +kernel

private theorem box27141_12_gram71_run : box27141_12_gram67_right.bind (run row27141Orientation.signs 12 0x325086b9526398b150413250634054615261506163416041) = box27141_12_gram71_run0 :=
  box27141_12_gram71_run0_eq

private def box27141_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram71_run0 0 0 4 6 (-33404154518037) false).map Grid.toRows)
private def box27141_12_gram71_left : Option (Grid 12) := box27141_12_gram71_leftRows.map Grid.ofRows
private theorem box27141_12_gram71_left_eq : splitChild? row27141Orientation.signs box27141_12_gram71_run0 0 0 4 6 (-33404154518037) false = box27141_12_gram71_left := by decide +kernel

private def box27141_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram71_run0 0 0 4 6 (-33404154518037) true).map Grid.toRows)
private def box27141_12_gram71_right : Option (Grid 12) := box27141_12_gram71_rightRows.map Grid.ofRows
private theorem box27141_12_gram71_right_eq : splitChild? row27141Orientation.signs box27141_12_gram71_run0 0 0 4 6 (-33404154518037) true = box27141_12_gram71_right := by decide +kernel

private def box27141_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram71_left.bind (run row27141Orientation.signs 32 0xa2767064a0726072706274a0764074a6a2767064a0727062764074a6a27670647062764074a67062764074a6764074a67062764074a6a65370625341764074a65463a263a6535341764074a65463a653706276325341732054637062763253413250732054107062763270325041325063407320a36450437062546163416041))).map Grid.toRows)
private def box27141_12_gram72_run0 : Option (Grid 12) := box27141_12_gram72_run0Rows.map Grid.ofRows
private theorem box27141_12_gram72_run0_eq : (box27141_12_gram71_left.bind (run row27141Orientation.signs 32 0xa2767064a0726072706274a0764074a6a2767064a0727062764074a6a27670647062764074a67062764074a6764074a67062764074a6a65370625341764074a65463a263a6535341764074a65463a653706276325341732054637062763253413250732054107062763270325041325063407320a36450437062546163416041)) = box27141_12_gram72_run0 := by decide +kernel

private def box27141_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram72_run0.bind (run row27141Orientation.signs 32 0xa2767064a0726072706274a0764074a6a2767064a0727062764074a6a27670647062764074a67062764074a6764074a67062764074a6a65370625341764074a6))).map Grid.toRows)
private def box27141_12_gram72_run32 : Option (Grid 12) := box27141_12_gram72_run32Rows.map Grid.ofRows
private theorem box27141_12_gram72_run32_eq : (box27141_12_gram72_run0.bind (run row27141Orientation.signs 32 0xa2767064a0726072706274a0764074a6a2767064a0727062764074a6a27670647062764074a67062764074a6764074a67062764074a6a65370625341764074a6)) = box27141_12_gram72_run32 := by decide +kernel

private theorem box27141_12_gram72_run : box27141_12_gram71_left.bind (run row27141Orientation.signs 64 0xa2767064a0726072706274a0764074a6a2767064a0727062764074a6a27670647062764074a67062764074a6764074a67062764074a6a65370625341764074a65463a263a6535341764074a65463a653706276325341732054637062763253413250732054107062763270325041325063407320a36450437062546163416041) = box27141_12_gram72_run32 :=
  run_from_eq row27141Orientation.signs 32 32 0xa2767064a0726072706274a0764074a6a2767064a0727062764074a6a27670647062764074a67062764074a6764074a67062764074a6a65370625341764074a65463a263a6535341764074a65463a653706276325341732054637062763253413250732054107062763270325041325063407320a36450437062546163416041 box27141_12_gram72_run0_eq (box27141_12_gram72_run32_eq)

private def box27141_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram72_run32 0 0 1 6 (158545506434707) false).map Grid.toRows)
private def box27141_12_gram72_left : Option (Grid 12) := box27141_12_gram72_leftRows.map Grid.ofRows
private theorem box27141_12_gram72_left_eq : splitChild? row27141Orientation.signs box27141_12_gram72_run32 0 0 1 6 (158545506434707) false = box27141_12_gram72_left := by decide +kernel

private def box27141_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram72_run32 0 0 1 6 (158545506434707) true).map Grid.toRows)
private def box27141_12_gram72_right : Option (Grid 12) := box27141_12_gram72_rightRows.map Grid.ofRows
private theorem box27141_12_gram72_right_eq : splitChild? row27141Orientation.signs box27141_12_gram72_run32 0 0 1 6 (158545506434707) true = box27141_12_gram72_right := by decide +kernel

private def box27141_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram72_left.bind (run row27141Orientation.signs 30 0x506450a3a0726072706260515341504176a054a0a670a6407640a3405410a276a0647064a263a653a0726072706250616341534174a054a076406340))).map Grid.toRows)
private def box27141_12_gram73_run0 : Option (Grid 12) := box27141_12_gram73_run0Rows.map Grid.ofRows
private theorem box27141_12_gram73_run0_eq : (box27141_12_gram72_left.bind (run row27141Orientation.signs 30 0x506450a3a0726072706260515341504176a054a0a670a6407640a3405410a276a0647064a263a653a0726072706250616341534174a054a076406340)) = box27141_12_gram73_run0 := by decide +kernel

private theorem box27141_12_gram73_run : box27141_12_gram72_left.bind (run row27141Orientation.signs 30 0x506450a3a0726072706260515341504176a054a0a670a6407640a3405410a276a0647064a263a653a0726072706250616341534174a054a076406340) = box27141_12_gram73_run0 :=
  box27141_12_gram73_run0_eq

def box27141_12_gram73 : Tree 12 := .close 30 0x506450a3a0726072706260515341504176a054a0a670a6407640a3405410a276a0647064a263a653a0726072706250616341534174a054a076406340
private theorem box27141_12_gram73_checked : box27141_12_gram73.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram73_run (by decide +kernel)

private def box27141_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram72_right.bind (run row27141Orientation.signs 12 0x20a7a276a0647064a263a6536072706253616341604174a0))).map Grid.toRows)
private def box27141_12_gram74_run0 : Option (Grid 12) := box27141_12_gram74_run0Rows.map Grid.ofRows
private theorem box27141_12_gram74_run0_eq : (box27141_12_gram72_right.bind (run row27141Orientation.signs 12 0x20a7a276a0647064a263a6536072706253616341604174a0)) = box27141_12_gram74_run0 := by decide +kernel

private theorem box27141_12_gram74_run : box27141_12_gram72_right.bind (run row27141Orientation.signs 12 0x20a7a276a0647064a263a6536072706253616341604174a0) = box27141_12_gram74_run0 :=
  box27141_12_gram74_run0_eq

def box27141_12_gram74 : Tree 12 := .close 12 0x20a7a276a0647064a263a6536072706253616341604174a0
private theorem box27141_12_gram74_checked : box27141_12_gram74.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram74_run (by decide +kernel)

def box27141_12_gram72 : Tree 12 := .split 64 0xa2767064a0726072706274a0764074a6a2767064a0727062764074a6a27670647062764074a67062764074a6764074a67062764074a6a65370625341764074a65463a263a6535341764074a65463a653706276325341732054637062763253413250732054107062763270325041325063407320a36450437062546163416041 1 6 (158545506434707) box27141_12_gram73 box27141_12_gram74
private theorem box27141_12_gram72_checked : box27141_12_gram72.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram72_run box27141_12_gram72_left_eq box27141_12_gram72_right_eq box27141_12_gram73_checked box27141_12_gram74_checked

private theorem box27141_12_gram75_run : box27141_12_gram71_right.bind (run row27141Orientation.signs 0 0x0) = box27141_12_gram71_right :=
  run_from_zero row27141Orientation.signs 0 box27141_12_gram71_right

private def box27141_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram71_right 0 0 1 6 (158545506434707) false).map Grid.toRows)
private def box27141_12_gram75_left : Option (Grid 12) := box27141_12_gram75_leftRows.map Grid.ofRows
private theorem box27141_12_gram75_left_eq : splitChild? row27141Orientation.signs box27141_12_gram71_right 0 0 1 6 (158545506434707) false = box27141_12_gram75_left := by decide +kernel

private def box27141_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram71_right 0 0 1 6 (158545506434707) true).map Grid.toRows)
private def box27141_12_gram75_right : Option (Grid 12) := box27141_12_gram75_rightRows.map Grid.ofRows
private theorem box27141_12_gram75_right_eq : splitChild? row27141Orientation.signs box27141_12_gram71_right 0 0 1 6 (158545506434707) true = box27141_12_gram75_right := by decide +kernel

private def box27141_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram75_left.bind (run row27141Orientation.signs 27 0xa287a863a263a65386b182b15341216032508640b296b695b1659564a364926480648463546352634263a65386b15361506163416041))).map Grid.toRows)
private def box27141_12_gram76_run0 : Option (Grid 12) := box27141_12_gram76_run0Rows.map Grid.ofRows
private theorem box27141_12_gram76_run0_eq : (box27141_12_gram75_left.bind (run row27141Orientation.signs 27 0xa287a863a263a65386b182b15341216032508640b296b695b1659564a364926480648463546352634263a65386b15361506163416041)) = box27141_12_gram76_run0 := by decide +kernel

private theorem box27141_12_gram76_run : box27141_12_gram75_left.bind (run row27141Orientation.signs 27 0xa287a863a263a65386b182b15341216032508640b296b695b1659564a364926480648463546352634263a65386b15361506163416041) = box27141_12_gram76_run0 :=
  box27141_12_gram76_run0_eq

def box27141_12_gram76 : Tree 12 := .close 27 0xa287a863a263a65386b182b15341216032508640b296b695b1659564a364926480648463546352634263a65386b15361506163416041
private theorem box27141_12_gram76_checked : box27141_12_gram76.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram76_run (by decide +kernel)

private def box27141_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram75_right.bind (run row27141Orientation.signs 29 0x648774a68463a6536372764074a673a670623250764074a6a65370627632534150413250634073205410a364706286b1b6915461506163416041))).map Grid.toRows)
private def box27141_12_gram77_run0 : Option (Grid 12) := box27141_12_gram77_run0Rows.map Grid.ofRows
private theorem box27141_12_gram77_run0_eq : (box27141_12_gram75_right.bind (run row27141Orientation.signs 29 0x648774a68463a6536372764074a673a670623250764074a6a65370627632534150413250634073205410a364706286b1b6915461506163416041)) = box27141_12_gram77_run0 := by decide +kernel

private theorem box27141_12_gram77_run : box27141_12_gram75_right.bind (run row27141Orientation.signs 29 0x648774a68463a6536372764074a673a670623250764074a6a65370627632534150413250634073205410a364706286b1b6915461506163416041) = box27141_12_gram77_run0 :=
  box27141_12_gram77_run0_eq

def box27141_12_gram77 : Tree 12 := .close 29 0x648774a68463a6536372764074a673a670623250764074a6a65370627632534150413250634073205410a364706286b1b6915461506163416041
private theorem box27141_12_gram77_checked : box27141_12_gram77.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram77_run (by decide +kernel)

def box27141_12_gram75 : Tree 12 := .split 0 0x0 1 6 (158545506434707) box27141_12_gram76 box27141_12_gram77
private theorem box27141_12_gram75_checked : box27141_12_gram75.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram75_run box27141_12_gram75_left_eq box27141_12_gram75_right_eq box27141_12_gram76_checked box27141_12_gram77_checked

def box27141_12_gram71 : Tree 12 := .split 12 0x325086b9526398b150413250634054615261506163416041 4 6 (-33404154518037) box27141_12_gram72 box27141_12_gram75
private theorem box27141_12_gram71_checked : box27141_12_gram71.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram71_run box27141_12_gram71_left_eq box27141_12_gram71_right_eq box27141_12_gram72_checked box27141_12_gram75_checked

def box27141_12_gram67 : Tree 12 := .split 1 0x2130 1 6 (152984946046492) box27141_12_gram68 box27141_12_gram71
private theorem box27141_12_gram67_checked : box27141_12_gram67.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram67_run box27141_12_gram67_left_eq box27141_12_gram67_right_eq box27141_12_gram68_checked box27141_12_gram71_checked

def box27141_12_gram57 : Tree 12 := .split 6 0xa041b165a164b69150616041 4 6 (-40220147551615) box27141_12_gram58 box27141_12_gram67
theorem box27141_12_gram57_checked : box27141_12_gram57.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram57_run box27141_12_gram57_left_eq box27141_12_gram57_right_eq box27141_12_gram58_checked box27141_12_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
