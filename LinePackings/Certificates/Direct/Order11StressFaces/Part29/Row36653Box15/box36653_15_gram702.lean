module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram674_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram702_run0 : Option (Grid 11) := box36653_15_gram702_run0Rows.map Grid.ofRows
private theorem box36653_15_gram702_run0_eq : (box36653_15_gram674_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram702_run0 := by decide +kernel

private theorem box36653_15_gram702_run : box36653_15_gram674_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram702_run0 :=
  box36653_15_gram702_run0_eq

private def box36653_15_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram702_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram702_left : Option (Grid 11) := box36653_15_gram702_leftRows.map Grid.ofRows
private theorem box36653_15_gram702_left_eq : splitChild? row36653Orientation.signs box36653_15_gram702_run0 0 0 0 8 (127423732327198) false = box36653_15_gram702_left := by decide +kernel

private def box36653_15_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram702_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram702_right : Option (Grid 11) := box36653_15_gram702_rightRows.map Grid.ofRows
private theorem box36653_15_gram702_right_eq : splitChild? row36653Orientation.signs box36653_15_gram702_run0 0 0 0 8 (127423732327198) true = box36653_15_gram702_right := by decide +kernel

private theorem box36653_15_gram703_run : box36653_15_gram702_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram702_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram702_left

private def box36653_15_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram702_left 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram703_left : Option (Grid 11) := box36653_15_gram703_leftRows.map Grid.ofRows
private theorem box36653_15_gram703_left_eq : splitChild? row36653Orientation.signs box36653_15_gram702_left 0 0 5 8 (-78309170554478) false = box36653_15_gram703_left := by decide +kernel

private def box36653_15_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram702_left 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram703_right : Option (Grid 11) := box36653_15_gram703_rightRows.map Grid.ofRows
private theorem box36653_15_gram703_right_eq : splitChild? row36653Orientation.signs box36653_15_gram702_left 0 0 5 8 (-78309170554478) true = box36653_15_gram703_right := by decide +kernel

private def box36653_15_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram703_left.bind (run row36653Orientation.signs 8 0x605243803260652060526520408560526580))).map Grid.toRows)
private def box36653_15_gram704_run0 : Option (Grid 11) := box36653_15_gram704_run0Rows.map Grid.ofRows
private theorem box36653_15_gram704_run0_eq : (box36653_15_gram703_left.bind (run row36653Orientation.signs 8 0x605243803260652060526520408560526580)) = box36653_15_gram704_run0 := by decide +kernel

private def box36653_15_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram704_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_15_gram704_run8 : Option (Grid 11) := box36653_15_gram704_run8Rows.map Grid.ofRows
private theorem box36653_15_gram704_run8_eq : (box36653_15_gram704_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_15_gram704_run8 := by decide +kernel

private theorem box36653_15_gram704_run : box36653_15_gram703_left.bind (run row36653Orientation.signs 9 0x605243803260652060526520408560526580) = box36653_15_gram704_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605243803260652060526520408560526580 box36653_15_gram704_run0_eq (box36653_15_gram704_run8_eq)

private def box36653_15_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram704_run8 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram704_left : Option (Grid 11) := box36653_15_gram704_leftRows.map Grid.ofRows
private theorem box36653_15_gram704_left_eq : splitChild? row36653Orientation.signs box36653_15_gram704_run8 0 0 0 5 (188816934543098) false = box36653_15_gram704_left := by decide +kernel

private def box36653_15_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram704_run8 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram704_right : Option (Grid 11) := box36653_15_gram704_rightRows.map Grid.ofRows
private theorem box36653_15_gram704_right_eq : splitChild? row36653Orientation.signs box36653_15_gram704_run8 0 0 0 5 (188816934543098) true = box36653_15_gram704_right := by decide +kernel

private def box36653_15_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram704_left.bind (run row36653Orientation.signs 8 0x61206184645360525480438081306520532031203210605240515480318081502150))).map Grid.toRows)
private def box36653_15_gram705_run0 : Option (Grid 11) := box36653_15_gram705_run0Rows.map Grid.ofRows
private theorem box36653_15_gram705_run0_eq : (box36653_15_gram704_left.bind (run row36653Orientation.signs 8 0x61206184645360525480438081306520532031203210605240515480318081502150)) = box36653_15_gram705_run0 := by decide +kernel

private def box36653_15_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram705_run0.bind (run row36653Orientation.signs 8 0x612061846453605254804380813065205320))).map Grid.toRows)
private def box36653_15_gram705_run8 : Option (Grid 11) := box36653_15_gram705_run8Rows.map Grid.ofRows
private theorem box36653_15_gram705_run8_eq : (box36653_15_gram705_run0.bind (run row36653Orientation.signs 8 0x612061846453605254804380813065205320)) = box36653_15_gram705_run8 := by decide +kernel

private def box36653_15_gram705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram705_run8.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_15_gram705_run16 : Option (Grid 11) := box36653_15_gram705_run16Rows.map Grid.ofRows
private theorem box36653_15_gram705_run16_eq : (box36653_15_gram705_run8.bind (run row36653Orientation.signs 1 0x6120)) = box36653_15_gram705_run16 := by decide +kernel

private theorem box36653_15_gram705_run : box36653_15_gram704_left.bind (run row36653Orientation.signs 17 0x61206184645360525480438081306520532031203210605240515480318081502150) = box36653_15_gram705_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x61206184645360525480438081306520532031203210605240515480318081502150 box36653_15_gram705_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x612061846453605254804380813065205320 box36653_15_gram705_run8_eq (box36653_15_gram705_run16_eq))

private def box36653_15_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram705_run16 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram705_left : Option (Grid 11) := box36653_15_gram705_leftRows.map Grid.ofRows
private theorem box36653_15_gram705_left_eq : splitChild? row36653Orientation.signs box36653_15_gram705_run16 0 0 0 8 (115145091884018) false = box36653_15_gram705_left := by decide +kernel

private def box36653_15_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram705_run16 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram705_right : Option (Grid 11) := box36653_15_gram705_rightRows.map Grid.ofRows
private theorem box36653_15_gram705_right_eq : splitChild? row36653Orientation.signs box36653_15_gram705_run16 0 0 0 8 (115145091884018) true = box36653_15_gram705_right := by decide +kernel

private def box36653_15_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram705_left.bind (run row36653Orientation.signs 8 0x40864063605240516531543153a86184a354643154315380438031808150))).map Grid.toRows)
private def box36653_15_gram706_run0 : Option (Grid 11) := box36653_15_gram706_run0Rows.map Grid.ofRows
private theorem box36653_15_gram706_run0_eq : (box36653_15_gram705_left.bind (run row36653Orientation.signs 8 0x40864063605240516531543153a86184a354643154315380438031808150)) = box36653_15_gram706_run0 := by decide +kernel

private def box36653_15_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram706_run0.bind (run row36653Orientation.signs 7 0x40864063605240516531543153a8))).map Grid.toRows)
private def box36653_15_gram706_run8 : Option (Grid 11) := box36653_15_gram706_run8Rows.map Grid.ofRows
private theorem box36653_15_gram706_run8_eq : (box36653_15_gram706_run0.bind (run row36653Orientation.signs 7 0x40864063605240516531543153a8)) = box36653_15_gram706_run8 := by decide +kernel

private theorem box36653_15_gram706_run : box36653_15_gram705_left.bind (run row36653Orientation.signs 15 0x40864063605240516531543153a86184a354643154315380438031808150) = box36653_15_gram706_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x40864063605240516531543153a86184a354643154315380438031808150 box36653_15_gram706_run0_eq (box36653_15_gram706_run8_eq)

def box36653_15_gram706 : Tree 11 := .close 15 0x40864063605240516531543153a86184a354643154315380438031808150
private theorem box36653_15_gram706_checked : box36653_15_gram706.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram705_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram706_run (by decide +kernel)

private def box36653_15_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram705_right.bind (run row36653Orientation.signs 8 0x408660526520651061436052643165804380318081508130))).map Grid.toRows)
private def box36653_15_gram707_run0 : Option (Grid 11) := box36653_15_gram707_run0Rows.map Grid.ofRows
private theorem box36653_15_gram707_run0_eq : (box36653_15_gram705_right.bind (run row36653Orientation.signs 8 0x408660526520651061436052643165804380318081508130)) = box36653_15_gram707_run0 := by decide +kernel

private def box36653_15_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram707_run0.bind (run row36653Orientation.signs 4 0x4086605265206510))).map Grid.toRows)
private def box36653_15_gram707_run8 : Option (Grid 11) := box36653_15_gram707_run8Rows.map Grid.ofRows
private theorem box36653_15_gram707_run8_eq : (box36653_15_gram707_run0.bind (run row36653Orientation.signs 4 0x4086605265206510)) = box36653_15_gram707_run8 := by decide +kernel

private theorem box36653_15_gram707_run : box36653_15_gram705_right.bind (run row36653Orientation.signs 12 0x408660526520651061436052643165804380318081508130) = box36653_15_gram707_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x408660526520651061436052643165804380318081508130 box36653_15_gram707_run0_eq (box36653_15_gram707_run8_eq)

def box36653_15_gram707 : Tree 11 := .close 12 0x408660526520651061436052643165804380318081508130
private theorem box36653_15_gram707_checked : box36653_15_gram707.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram705_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram707_run (by decide +kernel)

def box36653_15_gram705 : Tree 11 := .split 17 0x61206184645360525480438081306520532031203210605240515480318081502150 0 8 (115145091884018) box36653_15_gram706 box36653_15_gram707
private theorem box36653_15_gram705_checked : box36653_15_gram705.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram704_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram705_run box36653_15_gram705_left_eq box36653_15_gram705_right_eq box36653_15_gram706_checked box36653_15_gram707_checked

private def box36653_15_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram704_right.bind (run row36653Orientation.signs 8 0x5041408660526431652065106184605264314380318064308130652061203120408561846052405165805480815021506520))).map Grid.toRows)
private def box36653_15_gram708_run0 : Option (Grid 11) := box36653_15_gram708_run0Rows.map Grid.ofRows
private theorem box36653_15_gram708_run0_eq : (box36653_15_gram704_right.bind (run row36653Orientation.signs 8 0x5041408660526431652065106184605264314380318064308130652061203120408561846052405165805480815021506520)) = box36653_15_gram708_run0 := by decide +kernel

private def box36653_15_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram708_run0.bind (run row36653Orientation.signs 8 0x50414086605264316520651061846052643143803180643081306520612031204085))).map Grid.toRows)
private def box36653_15_gram708_run8 : Option (Grid 11) := box36653_15_gram708_run8Rows.map Grid.ofRows
private theorem box36653_15_gram708_run8_eq : (box36653_15_gram708_run0.bind (run row36653Orientation.signs 8 0x50414086605264316520651061846052643143803180643081306520612031204085)) = box36653_15_gram708_run8 := by decide +kernel

private def box36653_15_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram708_run8.bind (run row36653Orientation.signs 8 0x504140866052643165206510618460526431))).map Grid.toRows)
private def box36653_15_gram708_run16 : Option (Grid 11) := box36653_15_gram708_run16Rows.map Grid.ofRows
private theorem box36653_15_gram708_run16_eq : (box36653_15_gram708_run8.bind (run row36653Orientation.signs 8 0x504140866052643165206510618460526431)) = box36653_15_gram708_run16 := by decide +kernel

private def box36653_15_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram708_run16.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_15_gram708_run24 : Option (Grid 11) := box36653_15_gram708_run24Rows.map Grid.ofRows
private theorem box36653_15_gram708_run24_eq : (box36653_15_gram708_run16.bind (run row36653Orientation.signs 1 0x5041)) = box36653_15_gram708_run24 := by decide +kernel

private theorem box36653_15_gram708_run : box36653_15_gram704_right.bind (run row36653Orientation.signs 25 0x5041408660526431652065106184605264314380318064308130652061203120408561846052405165805480815021506520) = box36653_15_gram708_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x5041408660526431652065106184605264314380318064308130652061203120408561846052405165805480815021506520 box36653_15_gram708_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x50414086605264316520651061846052643143803180643081306520612031204085 box36653_15_gram708_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504140866052643165206510618460526431 box36653_15_gram708_run16_eq (box36653_15_gram708_run24_eq)))

def box36653_15_gram708 : Tree 11 := .close 25 0x5041408660526431652065106184605264314380318064308130652061203120408561846052405165805480815021506520
private theorem box36653_15_gram708_checked : box36653_15_gram708.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram704_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram708_run (by decide +kernel)

def box36653_15_gram704 : Tree 11 := .split 9 0x605243803260652060526520408560526580 0 5 (188816934543098) box36653_15_gram705 box36653_15_gram708
private theorem box36653_15_gram704_checked : box36653_15_gram704.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram703_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram704_run box36653_15_gram704_left_eq box36653_15_gram704_right_eq box36653_15_gram705_checked box36653_15_gram708_checked

private theorem box36653_15_gram709_run : box36653_15_gram703_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram703_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram703_right

private def box36653_15_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram703_right 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram709_left : Option (Grid 11) := box36653_15_gram709_leftRows.map Grid.ofRows
private theorem box36653_15_gram709_left_eq : splitChild? row36653Orientation.signs box36653_15_gram703_right 0 0 0 5 (188816934543098) false = box36653_15_gram709_left := by decide +kernel

private def box36653_15_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram703_right 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram709_right : Option (Grid 11) := box36653_15_gram709_rightRows.map Grid.ofRows
private theorem box36653_15_gram709_right_eq : splitChild? row36653Orientation.signs box36653_15_gram703_right 0 0 0 5 (188816934543098) true = box36653_15_gram709_right := by decide +kernel

private def box36653_15_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram709_left.bind (run row36653Orientation.signs 8 0x61206032532032104251318081502150))).map Grid.toRows)
private def box36653_15_gram710_run0 : Option (Grid 11) := box36653_15_gram710_run0Rows.map Grid.ofRows
private theorem box36653_15_gram710_run0_eq : (box36653_15_gram709_left.bind (run row36653Orientation.signs 8 0x61206032532032104251318081502150)) = box36653_15_gram710_run0 := by decide +kernel

private theorem box36653_15_gram710_run : box36653_15_gram709_left.bind (run row36653Orientation.signs 8 0x61206032532032104251318081502150) = box36653_15_gram710_run0 :=
  box36653_15_gram710_run0_eq

private def box36653_15_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram710_run0 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram710_left : Option (Grid 11) := box36653_15_gram710_leftRows.map Grid.ofRows
private theorem box36653_15_gram710_left_eq : splitChild? row36653Orientation.signs box36653_15_gram710_run0 0 0 0 8 (115145091884018) false = box36653_15_gram710_left := by decide +kernel

private def box36653_15_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram710_run0 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram710_right : Option (Grid 11) := box36653_15_gram710_rightRows.map Grid.ofRows
private theorem box36653_15_gram710_right_eq : splitChild? row36653Orientation.signs box36653_15_gram710_run0 0 0 0 8 (115145091884018) true = box36653_15_gram710_right := by decide +kernel

private def box36653_15_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram710_left.bind (run row36653Orientation.signs 8 0x504254a140514286546364536582a142824142866431a285a18561846483423153804380318082508150))).map Grid.toRows)
private def box36653_15_gram711_run0 : Option (Grid 11) := box36653_15_gram711_run0Rows.map Grid.ofRows
private theorem box36653_15_gram711_run0_eq : (box36653_15_gram710_left.bind (run row36653Orientation.signs 8 0x504254a140514286546364536582a142824142866431a285a18561846483423153804380318082508150)) = box36653_15_gram711_run0 := by decide +kernel

private def box36653_15_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram711_run0.bind (run row36653Orientation.signs 8 0x504254a140514286546364536582a142824142866431a285a185))).map Grid.toRows)
private def box36653_15_gram711_run8 : Option (Grid 11) := box36653_15_gram711_run8Rows.map Grid.ofRows
private theorem box36653_15_gram711_run8_eq : (box36653_15_gram711_run0.bind (run row36653Orientation.signs 8 0x504254a140514286546364536582a142824142866431a285a185)) = box36653_15_gram711_run8 := by decide +kernel

private def box36653_15_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram711_run8.bind (run row36653Orientation.signs 5 0x504254a1405142865463))).map Grid.toRows)
private def box36653_15_gram711_run16 : Option (Grid 11) := box36653_15_gram711_run16Rows.map Grid.ofRows
private theorem box36653_15_gram711_run16_eq : (box36653_15_gram711_run8.bind (run row36653Orientation.signs 5 0x504254a1405142865463)) = box36653_15_gram711_run16 := by decide +kernel

private theorem box36653_15_gram711_run : box36653_15_gram710_left.bind (run row36653Orientation.signs 21 0x504254a140514286546364536582a142824142866431a285a18561846483423153804380318082508150) = box36653_15_gram711_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x504254a140514286546364536582a142824142866431a285a18561846483423153804380318082508150 box36653_15_gram711_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x504254a140514286546364536582a142824142866431a285a185 box36653_15_gram711_run8_eq (box36653_15_gram711_run16_eq))

def box36653_15_gram711 : Tree 11 := .close 21 0x504254a140514286546364536582a142824142866431a285a18561846483423153804380318082508150
private theorem box36653_15_gram711_checked : box36653_15_gram711.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram710_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram711_run (by decide +kernel)

private def box36653_15_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram710_right.bind (run row36653Orientation.signs 8 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a35460326431543143803210a3846184648365824051543153804380318082508150))).map Grid.toRows)
private def box36653_15_gram712_run0 : Option (Grid 11) := box36653_15_gram712_run0Rows.map Grid.ofRows
private theorem box36653_15_gram712_run0_eq : (box36653_15_gram710_right.bind (run row36653Orientation.signs 8 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a35460326431543143803210a3846184648365824051543153804380318082508150)) = box36653_15_gram712_run0 := by decide +kernel

private def box36653_15_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram712_run0.bind (run row36653Orientation.signs 8 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a35460326431543143803210a38461846483))).map Grid.toRows)
private def box36653_15_gram712_run8 : Option (Grid 11) := box36653_15_gram712_run8Rows.map Grid.ofRows
private theorem box36653_15_gram712_run8_eq : (box36653_15_gram712_run0.bind (run row36653Orientation.signs 8 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a35460326431543143803210a38461846483)) = box36653_15_gram712_run8 := by decide +kernel

private def box36653_15_gram712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram712_run8.bind (run row36653Orientation.signs 8 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a354))).map Grid.toRows)
private def box36653_15_gram712_run16 : Option (Grid 11) := box36653_15_gram712_run16Rows.map Grid.ofRows
private theorem box36653_15_gram712_run16_eq : (box36653_15_gram712_run8.bind (run row36653Orientation.signs 8 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a354)) = box36653_15_gram712_run16 := by decide +kernel

private def box36653_15_gram712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram712_run16.bind (run row36653Orientation.signs 8 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531))).map Grid.toRows)
private def box36653_15_gram712_run24 : Option (Grid 11) := box36653_15_gram712_run24Rows.map Grid.ofRows
private theorem box36653_15_gram712_run24_eq : (box36653_15_gram712_run16.bind (run row36653Orientation.signs 8 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531)) = box36653_15_gram712_run24 := by decide +kernel

private def box36653_15_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram712_run24.bind (run row36653Orientation.signs 8 0x612060844063645361436052314240515431423143214380326065206510))).map Grid.toRows)
private def box36653_15_gram712_run32 : Option (Grid 11) := box36653_15_gram712_run32Rows.map Grid.ofRows
private theorem box36653_15_gram712_run32_eq : (box36653_15_gram712_run24.bind (run row36653Orientation.signs 8 0x612060844063645361436052314240515431423143214380326065206510)) = box36653_15_gram712_run32 := by decide +kernel

private def box36653_15_gram712_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram712_run32.bind (run row36653Orientation.signs 7 0x6120608440636453614360523142))).map Grid.toRows)
private def box36653_15_gram712_run40 : Option (Grid 11) := box36653_15_gram712_run40Rows.map Grid.ofRows
private theorem box36653_15_gram712_run40_eq : (box36653_15_gram712_run32.bind (run row36653Orientation.signs 7 0x6120608440636453614360523142)) = box36653_15_gram712_run40 := by decide +kernel

private theorem box36653_15_gram712_run : box36653_15_gram710_right.bind (run row36653Orientation.signs 47 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a35460326431543143803210a3846184648365824051543153804380318082508150) = box36653_15_gram712_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a35460326431543143803210a3846184648365824051543153804380318082508150 box36653_15_gram712_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a35460326431543143803210a38461846483 box36653_15_gram712_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a354 box36653_15_gram712_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531 box36653_15_gram712_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x612060844063645361436052314240515431423143214380326065206510 box36653_15_gram712_run32_eq (box36653_15_gram712_run40_eq)))))

def box36653_15_gram712 : Tree 11 := .close 47 0x61206084406364536143605231424051543142314321438032606520651053a842866184a3544083605240516531643154314321612053a842866184a35460326431543143803210a3846184648365824051543153804380318082508150
private theorem box36653_15_gram712_checked : box36653_15_gram712.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram710_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram712_run (by decide +kernel)

def box36653_15_gram710 : Tree 11 := .split 8 0x61206032532032104251318081502150 0 8 (115145091884018) box36653_15_gram711 box36653_15_gram712
private theorem box36653_15_gram710_checked : box36653_15_gram710.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram709_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram710_run box36653_15_gram710_left_eq box36653_15_gram710_right_eq box36653_15_gram711_checked box36653_15_gram712_checked

private def box36653_15_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram709_right.bind (run row36653Orientation.signs 8 0x6520532061203120603232104251318081502150))).map Grid.toRows)
private def box36653_15_gram713_run0 : Option (Grid 11) := box36653_15_gram713_run0Rows.map Grid.ofRows
private theorem box36653_15_gram713_run0_eq : (box36653_15_gram709_right.bind (run row36653Orientation.signs 8 0x6520532061203120603232104251318081502150)) = box36653_15_gram713_run0 := by decide +kernel

private def box36653_15_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram713_run0.bind (run row36653Orientation.signs 2 0x65205320))).map Grid.toRows)
private def box36653_15_gram713_run8 : Option (Grid 11) := box36653_15_gram713_run8Rows.map Grid.ofRows
private theorem box36653_15_gram713_run8_eq : (box36653_15_gram713_run0.bind (run row36653Orientation.signs 2 0x65205320)) = box36653_15_gram713_run8 := by decide +kernel

private theorem box36653_15_gram713_run : box36653_15_gram709_right.bind (run row36653Orientation.signs 10 0x6520532061203120603232104251318081502150) = box36653_15_gram713_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6520532061203120603232104251318081502150 box36653_15_gram713_run0_eq (box36653_15_gram713_run8_eq)

private def box36653_15_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram713_run8 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram713_left : Option (Grid 11) := box36653_15_gram713_leftRows.map Grid.ofRows
private theorem box36653_15_gram713_left_eq : splitChild? row36653Orientation.signs box36653_15_gram713_run8 0 0 0 8 (115145091884018) false = box36653_15_gram713_left := by decide +kernel

private def box36653_15_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram713_run8 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram713_right : Option (Grid 11) := box36653_15_gram713_rightRows.map Grid.ofRows
private theorem box36653_15_gram713_right_eq : splitChild? row36653Orientation.signs box36653_15_gram713_run8 0 0 0 8 (115145091884018) true = box36653_15_gram713_right := by decide +kernel

private def box36653_15_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram713_left.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a354408365436052326140516431543143214380326061204286618465436032405164315431423143803210618464534051543153804380318082508150))).map Grid.toRows)
private def box36653_15_gram714_run0 : Option (Grid 11) := box36653_15_gram714_run0Rows.map Grid.ofRows
private theorem box36653_15_gram714_run0_eq : (box36653_15_gram713_left.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a354408365436052326140516431543143214380326061204286618465436032405164315431423143803210618464534051543153804380318082508150)) = box36653_15_gram714_run0 := by decide +kernel

private def box36653_15_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram714_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a3544083654360523261405164315431432143803260612042866184654360324051643154314231438032106184))).map Grid.toRows)
private def box36653_15_gram714_run8 : Option (Grid 11) := box36653_15_gram714_run8Rows.map Grid.ofRows
private theorem box36653_15_gram714_run8_eq : (box36653_15_gram714_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a3544083654360523261405164315431432143803260612042866184654360324051643154314231438032106184)) = box36653_15_gram714_run8 := by decide +kernel

private def box36653_15_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram714_run8.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a35440836543605232614051643154314321438032606120428661846543))).map Grid.toRows)
private def box36653_15_gram714_run16 : Option (Grid 11) := box36653_15_gram714_run16Rows.map Grid.ofRows
private theorem box36653_15_gram714_run16_eq : (box36653_15_gram714_run8.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a35440836543605232614051643154314321438032606120428661846543)) = box36653_15_gram714_run16 := by decide +kernel

private def box36653_15_gram714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram714_run16.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a354408365436052326140516431))).map Grid.toRows)
private def box36653_15_gram714_run24 : Option (Grid 11) := box36653_15_gram714_run24Rows.map Grid.ofRows
private theorem box36653_15_gram714_run24_eq : (box36653_15_gram714_run16.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a354408365436052326140516431)) = box36653_15_gram714_run24 := by decide +kernel

private def box36653_15_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram714_run24.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a84286))).map Grid.toRows)
private def box36653_15_gram714_run32 : Option (Grid 11) := box36653_15_gram714_run32Rows.map Grid.ofRows
private theorem box36653_15_gram714_run32_eq : (box36653_15_gram714_run24.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a84286)) = box36653_15_gram714_run32 := by decide +kernel

private def box36653_15_gram714_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram714_run32.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a35440836052326140516431))).map Grid.toRows)
private def box36653_15_gram714_run40 : Option (Grid 11) := box36653_15_gram714_run40Rows.map Grid.ofRows
private theorem box36653_15_gram714_run40_eq : (box36653_15_gram714_run32.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a35440836052326140516431)) = box36653_15_gram714_run40 := by decide +kernel

private def box36653_15_gram714_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram714_run40.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a8))).map Grid.toRows)
private def box36653_15_gram714_run48 : Option (Grid 11) := box36653_15_gram714_run48Rows.map Grid.ofRows
private theorem box36653_15_gram714_run48_eq : (box36653_15_gram714_run40.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510605265315431432143803260652053a8)) = box36653_15_gram714_run48 := by decide +kernel

private def box36653_15_gram714_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram714_run48.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510))).map Grid.toRows)
private def box36653_15_gram714_run56 : Option (Grid 11) := box36653_15_gram714_run56Rows.map Grid.ofRows
private theorem box36653_15_gram714_run56_eq : (box36653_15_gram714_run48.bind (run row36653Orientation.signs 8 0x408660844063605240516431652061206510)) = box36653_15_gram714_run56 := by decide +kernel

private def box36653_15_gram714_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram714_run56.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_15_gram714_run64 : Option (Grid 11) := box36653_15_gram714_run64Rows.map Grid.ofRows
private theorem box36653_15_gram714_run64_eq : (box36653_15_gram714_run56.bind (run row36653Orientation.signs 1 0x4086)) = box36653_15_gram714_run64 := by decide +kernel

private theorem box36653_15_gram714_run : box36653_15_gram713_left.bind (run row36653Orientation.signs 65 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a354408365436052326140516431543143214380326061204286618465436032405164315431423143803210618464534051543153804380318082508150) = box36653_15_gram714_run64 :=
  run_from_eq row36653Orientation.signs 8 57 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a354408365436052326140516431543143214380326061204286618465436032405164315431423143803210618464534051543153804380318082508150 box36653_15_gram714_run0_eq (run_from_eq row36653Orientation.signs 8 49 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a3544083654360523261405164315431432143803260612042866184654360324051643154314231438032106184 box36653_15_gram714_run8_eq (run_from_eq row36653Orientation.signs 8 41 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a35440836543605232614051643154314321438032606120428661846543 box36653_15_gram714_run16_eq (run_from_eq row36653Orientation.signs 8 33 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a354408365436052326140516431 box36653_15_gram714_run24_eq (run_from_eq row36653Orientation.signs 8 25 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a84286 box36653_15_gram714_run32_eq (run_from_eq row36653Orientation.signs 8 17 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a35440836052326140516431 box36653_15_gram714_run40_eq (run_from_eq row36653Orientation.signs 8 9 0x408660844063605240516431652061206510605265315431432143803260652053a8 box36653_15_gram714_run48_eq (run_from_eq row36653Orientation.signs 8 1 0x408660844063605240516431652061206510 box36653_15_gram714_run56_eq (box36653_15_gram714_run64_eq))))))))

def box36653_15_gram714 : Tree 11 := .close 65 0x408660844063605240516431652061206510605265315431432143803260652053a842866184a3544083605232614051643154314321438032606520612053a842866184a354408365436052326140516431543143214380326061204286618465436032405164315431423143803210618464534051543153804380318082508150
private theorem box36653_15_gram714_checked : box36653_15_gram714.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram713_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram714_run (by decide +kernel)

private def box36653_15_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram713_right.bind (run row36653Orientation.signs 8 0x643143803180814061406120408664854063605240515431652053a86584a35465436143605264315431538043806520612053104085618464536543605240515431658053804380318081508130))).map Grid.toRows)
private def box36653_15_gram715_run0 : Option (Grid 11) := box36653_15_gram715_run0Rows.map Grid.ofRows
private theorem box36653_15_gram715_run0_eq : (box36653_15_gram713_right.bind (run row36653Orientation.signs 8 0x643143803180814061406120408664854063605240515431652053a86584a35465436143605264315431538043806520612053104085618464536543605240515431658053804380318081508130)) = box36653_15_gram715_run0 := by decide +kernel

private def box36653_15_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram715_run0.bind (run row36653Orientation.signs 8 0x643143803180814061406120408664854063605240515431652053a86584a354654361436052643154315380438065206120531040856184645365436052))).map Grid.toRows)
private def box36653_15_gram715_run8 : Option (Grid 11) := box36653_15_gram715_run8Rows.map Grid.ofRows
private theorem box36653_15_gram715_run8_eq : (box36653_15_gram715_run0.bind (run row36653Orientation.signs 8 0x643143803180814061406120408664854063605240515431652053a86584a354654361436052643154315380438065206120531040856184645365436052)) = box36653_15_gram715_run8 := by decide +kernel

private def box36653_15_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram715_run8.bind (run row36653Orientation.signs 8 0x643143803180814061406120408664854063605240515431652053a86584a3546543614360526431543153804380))).map Grid.toRows)
private def box36653_15_gram715_run16 : Option (Grid 11) := box36653_15_gram715_run16Rows.map Grid.ofRows
private theorem box36653_15_gram715_run16_eq : (box36653_15_gram715_run8.bind (run row36653Orientation.signs 8 0x643143803180814061406120408664854063605240515431652053a86584a3546543614360526431543153804380)) = box36653_15_gram715_run16 := by decide +kernel

private def box36653_15_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram715_run16.bind (run row36653Orientation.signs 8 0x643143803180814061406120408664854063605240515431652053a86584))).map Grid.toRows)
private def box36653_15_gram715_run24 : Option (Grid 11) := box36653_15_gram715_run24Rows.map Grid.ofRows
private theorem box36653_15_gram715_run24_eq : (box36653_15_gram715_run16.bind (run row36653Orientation.signs 8 0x643143803180814061406120408664854063605240515431652053a86584)) = box36653_15_gram715_run24 := by decide +kernel

private def box36653_15_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram715_run24.bind (run row36653Orientation.signs 7 0x6431438031808140614061204086))).map Grid.toRows)
private def box36653_15_gram715_run32 : Option (Grid 11) := box36653_15_gram715_run32Rows.map Grid.ofRows
private theorem box36653_15_gram715_run32_eq : (box36653_15_gram715_run24.bind (run row36653Orientation.signs 7 0x6431438031808140614061204086)) = box36653_15_gram715_run32 := by decide +kernel

private theorem box36653_15_gram715_run : box36653_15_gram713_right.bind (run row36653Orientation.signs 39 0x643143803180814061406120408664854063605240515431652053a86584a35465436143605264315431538043806520612053104085618464536543605240515431658053804380318081508130) = box36653_15_gram715_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x643143803180814061406120408664854063605240515431652053a86584a35465436143605264315431538043806520612053104085618464536543605240515431658053804380318081508130 box36653_15_gram715_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x643143803180814061406120408664854063605240515431652053a86584a354654361436052643154315380438065206120531040856184645365436052 box36653_15_gram715_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x643143803180814061406120408664854063605240515431652053a86584a3546543614360526431543153804380 box36653_15_gram715_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x643143803180814061406120408664854063605240515431652053a86584 box36653_15_gram715_run24_eq (box36653_15_gram715_run32_eq))))

def box36653_15_gram715 : Tree 11 := .close 39 0x643143803180814061406120408664854063605240515431652053a86584a35465436143605264315431538043806520612053104085618464536543605240515431658053804380318081508130
private theorem box36653_15_gram715_checked : box36653_15_gram715.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram713_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram715_run (by decide +kernel)

def box36653_15_gram713 : Tree 11 := .split 10 0x6520532061203120603232104251318081502150 0 8 (115145091884018) box36653_15_gram714 box36653_15_gram715
private theorem box36653_15_gram713_checked : box36653_15_gram713.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram709_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram713_run box36653_15_gram713_left_eq box36653_15_gram713_right_eq box36653_15_gram714_checked box36653_15_gram715_checked

def box36653_15_gram709 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram710 box36653_15_gram713
private theorem box36653_15_gram709_checked : box36653_15_gram709.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram703_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram709_run box36653_15_gram709_left_eq box36653_15_gram709_right_eq box36653_15_gram710_checked box36653_15_gram713_checked

def box36653_15_gram703 : Tree 11 := .split 0 0x0 5 8 (-78309170554478) box36653_15_gram704 box36653_15_gram709
private theorem box36653_15_gram703_checked : box36653_15_gram703.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram702_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram703_run box36653_15_gram703_left_eq box36653_15_gram703_right_eq box36653_15_gram704_checked box36653_15_gram709_checked

private def box36653_15_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram702_right.bind (run row36653Orientation.signs 8 0x6052326081306520312060523260652042104085605265803180))).map Grid.toRows)
private def box36653_15_gram716_run0 : Option (Grid 11) := box36653_15_gram716_run0Rows.map Grid.ofRows
private theorem box36653_15_gram716_run0_eq : (box36653_15_gram702_right.bind (run row36653Orientation.signs 8 0x6052326081306520312060523260652042104085605265803180)) = box36653_15_gram716_run0 := by decide +kernel

private def box36653_15_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram716_run0.bind (run row36653Orientation.signs 5 0x60523260813065203120))).map Grid.toRows)
private def box36653_15_gram716_run8 : Option (Grid 11) := box36653_15_gram716_run8Rows.map Grid.ofRows
private theorem box36653_15_gram716_run8_eq : (box36653_15_gram716_run0.bind (run row36653Orientation.signs 5 0x60523260813065203120)) = box36653_15_gram716_run8 := by decide +kernel

private theorem box36653_15_gram716_run : box36653_15_gram702_right.bind (run row36653Orientation.signs 13 0x6052326081306520312060523260652042104085605265803180) = box36653_15_gram716_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6052326081306520312060523260652042104085605265803180 box36653_15_gram716_run0_eq (box36653_15_gram716_run8_eq)

private def box36653_15_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram716_run8 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram716_left : Option (Grid 11) := box36653_15_gram716_leftRows.map Grid.ofRows
private theorem box36653_15_gram716_left_eq : splitChild? row36653Orientation.signs box36653_15_gram716_run8 0 0 5 8 (-78309170554478) false = box36653_15_gram716_left := by decide +kernel

private def box36653_15_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram716_run8 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram716_right : Option (Grid 11) := box36653_15_gram716_rightRows.map Grid.ofRows
private theorem box36653_15_gram716_right_eq : splitChild? row36653Orientation.signs box36653_15_gram716_run8 0 0 5 8 (-78309170554478) true = box36653_15_gram716_right := by decide +kernel

private def box36653_15_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram716_left.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a360536082606520532061205410a086a685a085408561846052405165805480318081506520))).map Grid.toRows)
private def box36653_15_gram717_run0 : Option (Grid 11) := box36653_15_gram717_run0Rows.map Grid.ofRows
private theorem box36653_15_gram717_run0_eq : (box36653_15_gram716_left.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a360536082606520532061205410a086a685a085408561846052405165805480318081506520)) = box36653_15_gram717_run0 := by decide +kernel

private def box36653_15_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram717_run0.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a360536082606520532061205410a086a685a0854085))).map Grid.toRows)
private def box36653_15_gram717_run8 : Option (Grid 11) := box36653_15_gram717_run8Rows.map Grid.ofRows
private theorem box36653_15_gram717_run8_eq : (box36653_15_gram717_run0.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a360536082606520532061205410a086a685a0854085)) = box36653_15_gram717_run8 := by decide +kernel

private def box36653_15_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram717_run8.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a36053608260))).map Grid.toRows)
private def box36653_15_gram717_run16 : Option (Grid 11) := box36653_15_gram717_run16Rows.map Grid.ofRows
private theorem box36653_15_gram717_run16_eq : (box36653_15_gram717_run8.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a36053608260)) = box36653_15_gram717_run16 := by decide +kernel

private def box36653_15_gram717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram717_run16.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083))).map Grid.toRows)
private def box36653_15_gram717_run24 : Option (Grid 11) := box36653_15_gram717_run24Rows.map Grid.ofRows
private theorem box36653_15_gram717_run24_eq : (box36653_15_gram717_run16.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083)) = box36653_15_gram717_run24 := by decide +kernel

private def box36653_15_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram717_run24.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a8))).map Grid.toRows)
private def box36653_15_gram717_run32 : Option (Grid 11) := box36653_15_gram717_run32Rows.map Grid.ofRows
private theorem box36653_15_gram717_run32_eq : (box36653_15_gram717_run24.bind (run row36653Orientation.signs 8 0x50424061605140516041653164315431423131606520612053a8)) = box36653_15_gram717_run32 := by decide +kernel

private def box36653_15_gram717_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram717_run32.bind (run row36653Orientation.signs 5 0x50424061605140516041))).map Grid.toRows)
private def box36653_15_gram717_run40 : Option (Grid 11) := box36653_15_gram717_run40Rows.map Grid.ofRows
private theorem box36653_15_gram717_run40_eq : (box36653_15_gram717_run32.bind (run row36653Orientation.signs 5 0x50424061605140516041)) = box36653_15_gram717_run40 := by decide +kernel

private theorem box36653_15_gram717_run : box36653_15_gram716_left.bind (run row36653Orientation.signs 45 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a360536082606520532061205410a086a685a085408561846052405165805480318081506520) = box36653_15_gram717_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a360536082606520532061205410a086a685a085408561846052405165805480318081506520 box36653_15_gram717_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a360536082606520532061205410a086a685a0854085 box36653_15_gram717_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a36053608260 box36653_15_gram717_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083 box36653_15_gram717_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x50424061605140516041653164315431423131606520612053a8 box36653_15_gram717_run32_eq (box36653_15_gram717_run40_eq)))))

def box36653_15_gram717 : Tree 11 := .close 45 0x50424061605140516041653164315431423131606520612053a842a640a64286a086a685a285a354a083a6436143605264314380a360536082606520532061205410a086a685a085408561846052405165805480318081506520
private theorem box36653_15_gram717_checked : box36653_15_gram717.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram716_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram717_run (by decide +kernel)

private def box36653_15_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram716_right.bind (run row36653Orientation.signs 8 0x53a8a384438040516052652060526520))).map Grid.toRows)
private def box36653_15_gram718_run0 : Option (Grid 11) := box36653_15_gram718_run0Rows.map Grid.ofRows
private theorem box36653_15_gram718_run0_eq : (box36653_15_gram716_right.bind (run row36653Orientation.signs 8 0x53a8a384438040516052652060526520)) = box36653_15_gram718_run0 := by decide +kernel

private theorem box36653_15_gram718_run : box36653_15_gram716_right.bind (run row36653Orientation.signs 8 0x53a8a384438040516052652060526520) = box36653_15_gram718_run0 :=
  box36653_15_gram718_run0_eq

private def box36653_15_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram718_run0 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram718_left : Option (Grid 11) := box36653_15_gram718_leftRows.map Grid.ofRows
private theorem box36653_15_gram718_left_eq : splitChild? row36653Orientation.signs box36653_15_gram718_run0 0 0 0 5 (188816934543098) false = box36653_15_gram718_left := by decide +kernel

private def box36653_15_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram718_run0 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram718_right : Option (Grid 11) := box36653_15_gram718_rightRows.map Grid.ofRows
private theorem box36653_15_gram718_right_eq : splitChild? row36653Orientation.signs box36653_15_gram718_run0 0 0 0 5 (188816934543098) true = box36653_15_gram718_right := by decide +kernel

private def box36653_15_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram718_left.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a38461846052405164315431438032608130652061203120321061846453605240515431318053608150215065205310))).map Grid.toRows)
private def box36653_15_gram719_run0 : Option (Grid 11) := box36653_15_gram719_run0Rows.map Grid.ofRows
private theorem box36653_15_gram719_run0_eq : (box36653_15_gram718_left.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a38461846052405164315431438032608130652061203120321061846453605240515431318053608150215065205310)) = box36653_15_gram719_run0 := by decide +kernel

private def box36653_15_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram719_run0.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a384618460524051643154314380326081306520612031203210618464536052))).map Grid.toRows)
private def box36653_15_gram719_run8 : Option (Grid 11) := box36653_15_gram719_run8Rows.map Grid.ofRows
private theorem box36653_15_gram719_run8_eq : (box36653_15_gram719_run0.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a384618460524051643154314380326081306520612031203210618464536052)) = box36653_15_gram719_run8 := by decide +kernel

private def box36653_15_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram719_run8.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a3846184605240516431543143803260))).map Grid.toRows)
private def box36653_15_gram719_run16 : Option (Grid 11) := box36653_15_gram719_run16Rows.map Grid.ofRows
private theorem box36653_15_gram719_run16_eq : (box36653_15_gram719_run8.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a3846184605240516431543143803260)) = box36653_15_gram719_run16 := by decide +kernel

private def box36653_15_gram719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram719_run16.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8))).map Grid.toRows)
private def box36653_15_gram719_run24 : Option (Grid 11) := box36653_15_gram719_run24Rows.map Grid.ofRows
private theorem box36653_15_gram719_run24_eq : (box36653_15_gram719_run16.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8)) = box36653_15_gram719_run24 := by decide +kernel

private def box36653_15_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram719_run24.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380))).map Grid.toRows)
private def box36653_15_gram719_run32 : Option (Grid 11) := box36653_15_gram719_run32Rows.map Grid.ofRows
private theorem box36653_15_gram719_run32_eq : (box36653_15_gram719_run24.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380)) = box36653_15_gram719_run32 := by decide +kernel

private def box36653_15_gram719_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram719_run32.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a8))).map Grid.toRows)
private def box36653_15_gram719_run40 : Option (Grid 11) := box36653_15_gram719_run40Rows.map Grid.ofRows
private theorem box36653_15_gram719_run40_eq : (box36653_15_gram719_run32.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a8)) = box36653_15_gram719_run40 := by decide +kernel

private def box36653_15_gram719_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram719_run40.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380))).map Grid.toRows)
private def box36653_15_gram719_run48 : Option (Grid 11) := box36653_15_gram719_run48Rows.map Grid.ofRows
private theorem box36653_15_gram719_run48_eq : (box36653_15_gram719_run40.bind (run row36653Orientation.signs 8 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380)) = box36653_15_gram719_run48 := by decide +kernel

private def box36653_15_gram719_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram719_run48.bind (run row36653Orientation.signs 8 0x104331624361406140516341643154314380326031606120))).map Grid.toRows)
private def box36653_15_gram719_run56 : Option (Grid 11) := box36653_15_gram719_run56Rows.map Grid.ofRows
private theorem box36653_15_gram719_run56_eq : (box36653_15_gram719_run48.bind (run row36653Orientation.signs 8 0x104331624361406140516341643154314380326031606120)) = box36653_15_gram719_run56 := by decide +kernel

private def box36653_15_gram719_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram719_run56.bind (run row36653Orientation.signs 4 0x1043316243614061))).map Grid.toRows)
private def box36653_15_gram719_run64 : Option (Grid 11) := box36653_15_gram719_run64Rows.map Grid.ofRows
private theorem box36653_15_gram719_run64_eq : (box36653_15_gram719_run56.bind (run row36653Orientation.signs 4 0x1043316243614061)) = box36653_15_gram719_run64 := by decide +kernel

private theorem box36653_15_gram719_run : box36653_15_gram718_left.bind (run row36653Orientation.signs 68 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a38461846052405164315431438032608130652061203120321061846453605240515431318053608150215065205310) = box36653_15_gram719_run64 :=
  run_from_eq row36653Orientation.signs 8 60 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a38461846052405164315431438032608130652061203120321061846453605240515431318053608150215065205310 box36653_15_gram719_run0_eq (run_from_eq row36653Orientation.signs 8 52 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a384618460524051643154314380326081306520612031203210618464536052 box36653_15_gram719_run8_eq (run_from_eq row36653Orientation.signs 8 44 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a3846184605240516431543143803260 box36653_15_gram719_run16_eq (run_from_eq row36653Orientation.signs 8 36 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8 box36653_15_gram719_run24_eq (run_from_eq row36653Orientation.signs 8 28 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380 box36653_15_gram719_run32_eq (run_from_eq row36653Orientation.signs 8 20 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a8 box36653_15_gram719_run40_eq (run_from_eq row36653Orientation.signs 8 12 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380 box36653_15_gram719_run48_eq (run_from_eq row36653Orientation.signs 8 4 0x104331624361406140516341643154314380326031606120 box36653_15_gram719_run56_eq (box36653_15_gram719_run64_eq))))))))

def box36653_15_gram719 : Tree 11 := .close 68 0x10433162436140614051634164315431438032603160612031206184406360524051643154314380326031608130652061203120651053a86184a354406360524051643154314380326081306520532061203120651053a8a38461846052405164315431438032608130652061203120321061846453605240515431318053608150215065205310
private theorem box36653_15_gram719_checked : box36653_15_gram719.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram718_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram719_run (by decide +kernel)

private def box36653_15_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram718_right.bind (run row36653Orientation.signs 8 0x5041548664856584543164a043806520532031203210a685a0854085a084605240515431658031808150215065205310))).map Grid.toRows)
private def box36653_15_gram720_run0 : Option (Grid 11) := box36653_15_gram720_run0Rows.map Grid.ofRows
private theorem box36653_15_gram720_run0_eq : (box36653_15_gram718_right.bind (run row36653Orientation.signs 8 0x5041548664856584543164a043806520532031203210a685a0854085a084605240515431658031808150215065205310)) = box36653_15_gram720_run0 := by decide +kernel

private def box36653_15_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram720_run0.bind (run row36653Orientation.signs 8 0x5041548664856584543164a043806520532031203210a685a0854085a0846052))).map Grid.toRows)
private def box36653_15_gram720_run8 : Option (Grid 11) := box36653_15_gram720_run8Rows.map Grid.ofRows
private theorem box36653_15_gram720_run8_eq : (box36653_15_gram720_run0.bind (run row36653Orientation.signs 8 0x5041548664856584543164a043806520532031203210a685a0854085a0846052)) = box36653_15_gram720_run8 := by decide +kernel

private def box36653_15_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram720_run8.bind (run row36653Orientation.signs 8 0x5041548664856584543164a043806520))).map Grid.toRows)
private def box36653_15_gram720_run16 : Option (Grid 11) := box36653_15_gram720_run16Rows.map Grid.ofRows
private theorem box36653_15_gram720_run16_eq : (box36653_15_gram720_run8.bind (run row36653Orientation.signs 8 0x5041548664856584543164a043806520)) = box36653_15_gram720_run16 := by decide +kernel

private theorem box36653_15_gram720_run : box36653_15_gram718_right.bind (run row36653Orientation.signs 24 0x5041548664856584543164a043806520532031203210a685a0854085a084605240515431658031808150215065205310) = box36653_15_gram720_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5041548664856584543164a043806520532031203210a685a0854085a084605240515431658031808150215065205310 box36653_15_gram720_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5041548664856584543164a043806520532031203210a685a0854085a0846052 box36653_15_gram720_run8_eq (box36653_15_gram720_run16_eq))

def box36653_15_gram720 : Tree 11 := .close 24 0x5041548664856584543164a043806520532031203210a685a0854085a084605240515431658031808150215065205310
private theorem box36653_15_gram720_checked : box36653_15_gram720.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram718_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram720_run (by decide +kernel)

def box36653_15_gram718 : Tree 11 := .split 8 0x53a8a384438040516052652060526520 0 5 (188816934543098) box36653_15_gram719 box36653_15_gram720
private theorem box36653_15_gram718_checked : box36653_15_gram718.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram716_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram718_run box36653_15_gram718_left_eq box36653_15_gram718_right_eq box36653_15_gram719_checked box36653_15_gram720_checked

def box36653_15_gram716 : Tree 11 := .split 13 0x6052326081306520312060523260652042104085605265803180 5 8 (-78309170554478) box36653_15_gram717 box36653_15_gram718
private theorem box36653_15_gram716_checked : box36653_15_gram716.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram702_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram716_run box36653_15_gram716_left_eq box36653_15_gram716_right_eq box36653_15_gram717_checked box36653_15_gram718_checked

def box36653_15_gram702 : Tree 11 := .split 1 0x2150 0 8 (127423732327198) box36653_15_gram703 box36653_15_gram716
theorem box36653_15_gram702_checked : box36653_15_gram702.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram674_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram702_run box36653_15_gram702_left_eq box36653_15_gram702_right_eq box36653_15_gram703_checked box36653_15_gram716_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
