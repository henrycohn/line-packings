module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_1_gram110_run : box12133_1_gram56_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram56_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram56_right

private def box12133_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram56_right 0 0 1 8 (158265958901298) false).map Grid.toRows)
private def box12133_1_gram110_left : Option (Grid 12) := box12133_1_gram110_leftRows.map Grid.ofRows
private theorem box12133_1_gram110_left_eq : splitChild? row12133Orientation.signs box12133_1_gram56_right 0 0 1 8 (158265958901298) false = box12133_1_gram110_left := by decide +kernel

private def box12133_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram56_right 0 0 1 8 (158265958901298) true).map Grid.toRows)
private def box12133_1_gram110_right : Option (Grid 12) := box12133_1_gram110_rightRows.map Grid.ofRows
private theorem box12133_1_gram110_right_eq : splitChild? row12133Orientation.signs box12133_1_gram56_right 0 0 1 8 (158265958901298) true = box12133_1_gram110_right := by decide +kernel

private theorem box12133_1_gram111_run : box12133_1_gram110_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram110_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram110_left

private def box12133_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram110_left 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram111_left : Option (Grid 12) := box12133_1_gram111_leftRows.map Grid.ofRows
private theorem box12133_1_gram111_left_eq : splitChild? row12133Orientation.signs box12133_1_gram110_left 0 0 4 8 (54160013638720) false = box12133_1_gram111_left := by decide +kernel

private def box12133_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram110_left 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram111_right : Option (Grid 12) := box12133_1_gram111_rightRows.map Grid.ofRows
private theorem box12133_1_gram111_right_eq : splitChild? row12133Orientation.signs box12133_1_gram110_left 0 0 4 8 (54160013638720) true = box12133_1_gram111_right := by decide +kernel

private def box12133_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram111_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_1_gram112_run0 : Option (Grid 12) := box12133_1_gram112_run0Rows.map Grid.ofRows
private theorem box12133_1_gram112_run0_eq : (box12133_1_gram111_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_1_gram112_run0 := by decide +kernel

private theorem box12133_1_gram112_run : box12133_1_gram111_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_1_gram112_run0 :=
  box12133_1_gram112_run0_eq

private def box12133_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram112_run0 0 0 1 10 (85872992000666) false).map Grid.toRows)
private def box12133_1_gram112_left : Option (Grid 12) := box12133_1_gram112_leftRows.map Grid.ofRows
private theorem box12133_1_gram112_left_eq : splitChild? row12133Orientation.signs box12133_1_gram112_run0 0 0 1 10 (85872992000666) false = box12133_1_gram112_left := by decide +kernel

private def box12133_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram112_run0 0 0 1 10 (85872992000666) true).map Grid.toRows)
private def box12133_1_gram112_right : Option (Grid 12) := box12133_1_gram112_rightRows.map Grid.ofRows
private theorem box12133_1_gram112_right_eq : splitChild? row12133Orientation.signs box12133_1_gram112_run0 0 0 1 10 (85872992000666) true = box12133_1_gram112_right := by decide +kernel

private theorem box12133_1_gram113_run : box12133_1_gram112_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram112_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram112_left

private def box12133_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram112_left 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram113_left : Option (Grid 12) := box12133_1_gram113_leftRows.map Grid.ofRows
private theorem box12133_1_gram113_left_eq : splitChild? row12133Orientation.signs box12133_1_gram112_left 0 0 1 8 (135135560875757) false = box12133_1_gram113_left := by decide +kernel

private def box12133_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram112_left 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram113_right : Option (Grid 12) := box12133_1_gram113_rightRows.map Grid.ofRows
private theorem box12133_1_gram113_right_eq : splitChild? row12133Orientation.signs box12133_1_gram112_left 0 0 1 8 (135135560875757) true = box12133_1_gram113_right := by decide +kernel

private def box12133_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram113_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_1_gram114_run0 : Option (Grid 12) := box12133_1_gram114_run0Rows.map Grid.ofRows
private theorem box12133_1_gram114_run0_eq : (box12133_1_gram113_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031)) = box12133_1_gram114_run0 := by decide +kernel

private theorem box12133_1_gram114_run : box12133_1_gram113_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031) = box12133_1_gram114_run0 :=
  box12133_1_gram114_run0_eq

private def box12133_1_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram114_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram114_left : Option (Grid 12) := box12133_1_gram114_leftRows.map Grid.ofRows
private theorem box12133_1_gram114_left_eq : splitChild? row12133Orientation.signs box12133_1_gram114_run0 0 0 4 8 (34420373934180) false = box12133_1_gram114_left := by decide +kernel

private def box12133_1_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram114_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram114_right : Option (Grid 12) := box12133_1_gram114_rightRows.map Grid.ofRows
private theorem box12133_1_gram114_right_eq : splitChild? row12133Orientation.signs box12133_1_gram114_run0 0 0 4 8 (34420373934180) true = box12133_1_gram114_right := by decide +kernel

private def box12133_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram114_left.bind (run row12133Orientation.signs 24 0x324042a5ba8554b8b5a151a9ba8551a4b58050a954b8ba81a941a041b580421051b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_1_gram115_run0 : Option (Grid 12) := box12133_1_gram115_run0Rows.map Grid.ofRows
private theorem box12133_1_gram115_run0_eq : (box12133_1_gram114_left.bind (run row12133Orientation.signs 24 0x324042a5ba8554b8b5a151a9ba8551a4b58050a954b8ba81a941a041b580421051b8b498b198b098918490844081a841)) = box12133_1_gram115_run0 := by decide +kernel

private theorem box12133_1_gram115_run : box12133_1_gram114_left.bind (run row12133Orientation.signs 24 0x324042a5ba8554b8b5a151a9ba8551a4b58050a954b8ba81a941a041b580421051b8b498b198b098918490844081a841) = box12133_1_gram115_run0 :=
  box12133_1_gram115_run0_eq

private def box12133_1_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram115_run0 0 0 1 10 (74007615705495) false).map Grid.toRows)
private def box12133_1_gram115_left : Option (Grid 12) := box12133_1_gram115_leftRows.map Grid.ofRows
private theorem box12133_1_gram115_left_eq : splitChild? row12133Orientation.signs box12133_1_gram115_run0 0 0 1 10 (74007615705495) false = box12133_1_gram115_left := by decide +kernel

private def box12133_1_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram115_run0 0 0 1 10 (74007615705495) true).map Grid.toRows)
private def box12133_1_gram115_right : Option (Grid 12) := box12133_1_gram115_rightRows.map Grid.ofRows
private theorem box12133_1_gram115_right_eq : splitChild? row12133Orientation.signs box12133_1_gram115_run0 0 0 1 10 (74007615705495) true = box12133_1_gram115_right := by decide +kernel

private def box12133_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram115_left.bind (run row12133Orientation.signs 18 0x819080b990b8b052b5a1b2a1a25121ba51a950a9a095ba85b5a1ba81a251a941a8412130))).map Grid.toRows)
private def box12133_1_gram116_run0 : Option (Grid 12) := box12133_1_gram116_run0Rows.map Grid.ofRows
private theorem box12133_1_gram116_run0_eq : (box12133_1_gram115_left.bind (run row12133Orientation.signs 18 0x819080b990b8b052b5a1b2a1a25121ba51a950a9a095ba85b5a1ba81a251a941a8412130)) = box12133_1_gram116_run0 := by decide +kernel

private theorem box12133_1_gram116_run : box12133_1_gram115_left.bind (run row12133Orientation.signs 18 0x819080b990b8b052b5a1b2a1a25121ba51a950a9a095ba85b5a1ba81a251a941a8412130) = box12133_1_gram116_run0 :=
  box12133_1_gram116_run0_eq

def box12133_1_gram116 : Tree 12 := .close 18 0x819080b990b8b052b5a1b2a1a25121ba51a950a9a095ba85b5a1ba81a251a941a8412130
private theorem box12133_1_gram116_checked : box12133_1_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram115_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram116_run (by decide +kernel)

private def box12133_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram115_right.bind (run row12133Orientation.signs 12 0xb052b5a1b2a1a251213051a950a9a095ba81a941a841a041))).map Grid.toRows)
private def box12133_1_gram117_run0 : Option (Grid 12) := box12133_1_gram117_run0Rows.map Grid.ofRows
private theorem box12133_1_gram117_run0_eq : (box12133_1_gram115_right.bind (run row12133Orientation.signs 12 0xb052b5a1b2a1a251213051a950a9a095ba81a941a841a041)) = box12133_1_gram117_run0 := by decide +kernel

private theorem box12133_1_gram117_run : box12133_1_gram115_right.bind (run row12133Orientation.signs 12 0xb052b5a1b2a1a251213051a950a9a095ba81a941a841a041) = box12133_1_gram117_run0 :=
  box12133_1_gram117_run0_eq

def box12133_1_gram117 : Tree 12 := .close 12 0xb052b5a1b2a1a251213051a950a9a095ba81a941a841a041
private theorem box12133_1_gram117_checked : box12133_1_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram115_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram117_run (by decide +kernel)

def box12133_1_gram115 : Tree 12 := .split 24 0x324042a5ba8554b8b5a151a9ba8551a4b58050a954b8ba81a941a041b580421051b8b498b198b098918490844081a841 1 10 (74007615705495) box12133_1_gram116 box12133_1_gram117
private theorem box12133_1_gram115_checked : box12133_1_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram114_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram115_run box12133_1_gram115_left_eq box12133_1_gram115_right_eq box12133_1_gram116_checked box12133_1_gram117_checked

private def box12133_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram114_right.bind (run row12133Orientation.signs 26 0xb3212130321021baba85b5a1a251ba41a84051a9ba8551a4b384b1845183a941a04154b8b498539893849184ba8143814081a841))).map Grid.toRows)
private def box12133_1_gram118_run0 : Option (Grid 12) := box12133_1_gram118_run0Rows.map Grid.ofRows
private theorem box12133_1_gram118_run0_eq : (box12133_1_gram114_right.bind (run row12133Orientation.signs 26 0xb3212130321021baba85b5a1a251ba41a84051a9ba8551a4b384b1845183a941a04154b8b498539893849184ba8143814081a841)) = box12133_1_gram118_run0 := by decide +kernel

private theorem box12133_1_gram118_run : box12133_1_gram114_right.bind (run row12133Orientation.signs 26 0xb3212130321021baba85b5a1a251ba41a84051a9ba8551a4b384b1845183a941a04154b8b498539893849184ba8143814081a841) = box12133_1_gram118_run0 :=
  box12133_1_gram118_run0_eq

def box12133_1_gram118 : Tree 12 := .close 26 0xb3212130321021baba85b5a1a251ba41a84051a9ba8551a4b384b1845183a941a04154b8b498539893849184ba8143814081a841
private theorem box12133_1_gram118_checked : box12133_1_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram114_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram118_run (by decide +kernel)

def box12133_1_gram114 : Tree 12 := .split 10 0xb580b098509890819031b1989384938143818031 4 8 (34420373934180) box12133_1_gram115 box12133_1_gram118
private theorem box12133_1_gram114_checked : box12133_1_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram113_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram114_run box12133_1_gram114_left_eq box12133_1_gram114_right_eq box12133_1_gram115_checked box12133_1_gram118_checked

private def box12133_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram113_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031))).map Grid.toRows)
private def box12133_1_gram119_run0 : Option (Grid 12) := box12133_1_gram119_run0Rows.map Grid.ofRows
private theorem box12133_1_gram119_run0_eq : (box12133_1_gram113_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031)) = box12133_1_gram119_run0 := by decide +kernel

private theorem box12133_1_gram119_run : box12133_1_gram113_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031) = box12133_1_gram119_run0 :=
  box12133_1_gram119_run0_eq

private def box12133_1_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram119_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram119_left : Option (Grid 12) := box12133_1_gram119_leftRows.map Grid.ofRows
private theorem box12133_1_gram119_left_eq : splitChild? row12133Orientation.signs box12133_1_gram119_run0 0 0 4 8 (34420373934180) false = box12133_1_gram119_left := by decide +kernel

private def box12133_1_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram119_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram119_right : Option (Grid 12) := box12133_1_gram119_rightRows.map Grid.ofRows
private theorem box12133_1_gram119_right_eq : splitChild? row12133Orientation.signs box12133_1_gram119_run0 0 0 4 8 (34420373934180) true = box12133_1_gram119_right := by decide +kernel

private def box12133_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram119_left.bind (run row12133Orientation.signs 25 0xb052b2a1b581a25151a950a9b0985098ba85a941a04190314031b58051b8b198b09851a49384918490845483ba814081a841))).map Grid.toRows)
private def box12133_1_gram120_run0 : Option (Grid 12) := box12133_1_gram120_run0Rows.map Grid.ofRows
private theorem box12133_1_gram120_run0_eq : (box12133_1_gram119_left.bind (run row12133Orientation.signs 25 0xb052b2a1b581a25151a950a9b0985098ba85a941a04190314031b58051b8b198b09851a49384918490845483ba814081a841)) = box12133_1_gram120_run0 := by decide +kernel

private theorem box12133_1_gram120_run : box12133_1_gram119_left.bind (run row12133Orientation.signs 25 0xb052b2a1b581a25151a950a9b0985098ba85a941a04190314031b58051b8b198b09851a49384918490845483ba814081a841) = box12133_1_gram120_run0 :=
  box12133_1_gram120_run0_eq

def box12133_1_gram120 : Tree 12 := .close 25 0xb052b2a1b581a25151a950a9b0985098ba85a941a04190314031b58051b8b198b09851a49384918490845483ba814081a841
private theorem box12133_1_gram120_checked : box12133_1_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram119_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram120_run (by decide +kernel)

private def box12133_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram119_right.bind (run row12133Orientation.signs 21 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498ba814381a841))).map Grid.toRows)
private def box12133_1_gram121_run0 : Option (Grid 12) := box12133_1_gram121_run0Rows.map Grid.ofRows
private theorem box12133_1_gram121_run0_eq : (box12133_1_gram119_right.bind (run row12133Orientation.signs 21 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498ba814381a841)) = box12133_1_gram121_run0 := by decide +kernel

private theorem box12133_1_gram121_run : box12133_1_gram119_right.bind (run row12133Orientation.signs 21 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498ba814381a841) = box12133_1_gram121_run0 :=
  box12133_1_gram121_run0_eq

def box12133_1_gram121 : Tree 12 := .close 21 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498ba814381a841
private theorem box12133_1_gram121_checked : box12133_1_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram119_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram121_run (by decide +kernel)

def box12133_1_gram119 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918443818031 4 8 (34420373934180) box12133_1_gram120 box12133_1_gram121
private theorem box12133_1_gram119_checked : box12133_1_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram113_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram119_run box12133_1_gram119_left_eq box12133_1_gram119_right_eq box12133_1_gram120_checked box12133_1_gram121_checked

def box12133_1_gram113 : Tree 12 := .split 0 0x0 1 8 (135135560875757) box12133_1_gram114 box12133_1_gram119
private theorem box12133_1_gram113_checked : box12133_1_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram112_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram113_run box12133_1_gram113_left_eq box12133_1_gram113_right_eq box12133_1_gram114_checked box12133_1_gram119_checked

private theorem box12133_1_gram122_run : box12133_1_gram112_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram112_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram112_right

private def box12133_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram112_right 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram122_left : Option (Grid 12) := box12133_1_gram122_leftRows.map Grid.ofRows
private theorem box12133_1_gram122_left_eq : splitChild? row12133Orientation.signs box12133_1_gram112_right 0 0 1 8 (135135560875757) false = box12133_1_gram122_left := by decide +kernel

private def box12133_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram112_right 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram122_right : Option (Grid 12) := box12133_1_gram122_rightRows.map Grid.ofRows
private theorem box12133_1_gram122_right_eq : splitChild? row12133Orientation.signs box12133_1_gram112_right 0 0 1 8 (135135560875757) true = box12133_1_gram122_right := by decide +kernel

private def box12133_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram122_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031))).map Grid.toRows)
private def box12133_1_gram123_run0 : Option (Grid 12) := box12133_1_gram123_run0Rows.map Grid.ofRows
private theorem box12133_1_gram123_run0_eq : (box12133_1_gram122_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031)) = box12133_1_gram123_run0 := by decide +kernel

private theorem box12133_1_gram123_run : box12133_1_gram122_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031) = box12133_1_gram123_run0 :=
  box12133_1_gram123_run0_eq

private def box12133_1_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram123_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram123_left : Option (Grid 12) := box12133_1_gram123_leftRows.map Grid.ofRows
private theorem box12133_1_gram123_left_eq : splitChild? row12133Orientation.signs box12133_1_gram123_run0 0 0 4 8 (34420373934180) false = box12133_1_gram123_left := by decide +kernel

private def box12133_1_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram123_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram123_right : Option (Grid 12) := box12133_1_gram123_rightRows.map Grid.ofRows
private theorem box12133_1_gram123_right_eq : splitChild? row12133Orientation.signs box12133_1_gram123_run0 0 0 4 8 (34420373934180) true = box12133_1_gram123_right := by decide +kernel

private def box12133_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram123_left.bind (run row12133Orientation.signs 25 0xb052b2a1ba815081a25121303210b19881a521a5ba8551a454b8b58050a9a941a04151b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_1_gram124_run0 : Option (Grid 12) := box12133_1_gram124_run0Rows.map Grid.ofRows
private theorem box12133_1_gram124_run0_eq : (box12133_1_gram123_left.bind (run row12133Orientation.signs 25 0xb052b2a1ba815081a25121303210b19881a521a5ba8551a454b8b58050a9a941a04151b8b498b198b098918490844081a841)) = box12133_1_gram124_run0 := by decide +kernel

private theorem box12133_1_gram124_run : box12133_1_gram123_left.bind (run row12133Orientation.signs 25 0xb052b2a1ba815081a25121303210b19881a521a5ba8551a454b8b58050a9a941a04151b8b498b198b098918490844081a841) = box12133_1_gram124_run0 :=
  box12133_1_gram124_run0_eq

def box12133_1_gram124 : Tree 12 := .close 25 0xb052b2a1ba815081a25121303210b19881a521a5ba8551a454b8b58050a9a941a04151b8b498b198b098918490844081a841
private theorem box12133_1_gram124_checked : box12133_1_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram123_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram124_run (by decide +kernel)

private def box12133_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram123_right.bind (run row12133Orientation.signs 27 0xb052b5a1b2a15081a251ba4151a9ba8551a4b184b0845183a941b580a84054b8b4985398b0985098938491849084ba81a0814081a841))).map Grid.toRows)
private def box12133_1_gram125_run0 : Option (Grid 12) := box12133_1_gram125_run0Rows.map Grid.ofRows
private theorem box12133_1_gram125_run0_eq : (box12133_1_gram123_right.bind (run row12133Orientation.signs 27 0xb052b5a1b2a15081a251ba4151a9ba8551a4b184b0845183a941b580a84054b8b4985398b0985098938491849084ba81a0814081a841)) = box12133_1_gram125_run0 := by decide +kernel

private theorem box12133_1_gram125_run : box12133_1_gram123_right.bind (run row12133Orientation.signs 27 0xb052b5a1b2a15081a251ba4151a9ba8551a4b184b0845183a941b580a84054b8b4985398b0985098938491849084ba81a0814081a841) = box12133_1_gram125_run0 :=
  box12133_1_gram125_run0_eq

def box12133_1_gram125 : Tree 12 := .close 27 0xb052b5a1b2a15081a251ba4151a9ba8551a4b184b0845183a941b580a84054b8b4985398b0985098938491849084ba81a0814081a841
private theorem box12133_1_gram125_checked : box12133_1_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram123_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram125_run (by decide +kernel)

def box12133_1_gram123 : Tree 12 := .split 9 0xb580b09890819031b1989384938143818031 4 8 (34420373934180) box12133_1_gram124 box12133_1_gram125
private theorem box12133_1_gram123_checked : box12133_1_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram122_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram123_run box12133_1_gram123_left_eq box12133_1_gram123_right_eq box12133_1_gram124_checked box12133_1_gram125_checked

private def box12133_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram122_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031))).map Grid.toRows)
private def box12133_1_gram126_run0 : Option (Grid 12) := box12133_1_gram126_run0Rows.map Grid.ofRows
private theorem box12133_1_gram126_run0_eq : (box12133_1_gram122_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031)) = box12133_1_gram126_run0 := by decide +kernel

private theorem box12133_1_gram126_run : box12133_1_gram122_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031) = box12133_1_gram126_run0 :=
  box12133_1_gram126_run0_eq

private def box12133_1_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram126_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram126_left : Option (Grid 12) := box12133_1_gram126_leftRows.map Grid.ofRows
private theorem box12133_1_gram126_left_eq : splitChild? row12133Orientation.signs box12133_1_gram126_run0 0 0 4 8 (34420373934180) false = box12133_1_gram126_left := by decide +kernel

private def box12133_1_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram126_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram126_right : Option (Grid 12) := box12133_1_gram126_rightRows.map Grid.ofRows
private theorem box12133_1_gram126_right_eq : splitChild? row12133Orientation.signs box12133_1_gram126_run0 0 0 4 8 (34420373934180) true = box12133_1_gram126_right := by decide +kernel

private def box12133_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram126_left.bind (run row12133Orientation.signs 20 0x319891a59385539453845184548395a154a193815381a94151a951b8b19851a49384918454834381))).map Grid.toRows)
private def box12133_1_gram127_run0 : Option (Grid 12) := box12133_1_gram127_run0Rows.map Grid.ofRows
private theorem box12133_1_gram127_run0_eq : (box12133_1_gram126_left.bind (run row12133Orientation.signs 20 0x319891a59385539453845184548395a154a193815381a94151a951b8b19851a49384918454834381)) = box12133_1_gram127_run0 := by decide +kernel

private theorem box12133_1_gram127_run : box12133_1_gram126_left.bind (run row12133Orientation.signs 20 0x319891a59385539453845184548395a154a193815381a94151a951b8b19851a49384918454834381) = box12133_1_gram127_run0 :=
  box12133_1_gram127_run0_eq

def box12133_1_gram127 : Tree 12 := .close 20 0x319891a59385539453845184548395a154a193815381a94151a951b8b19851a49384918454834381
private theorem box12133_1_gram127_checked : box12133_1_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram126_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram127_run (by decide +kernel)

private def box12133_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram126_right.bind (run row12133Orientation.signs 26 0xb052b5a1b2a150a1a251ba4151a9ba8551a4b184b0845183a941a041b58054b8b4985398b0985098938491849084ba814081a841))).map Grid.toRows)
private def box12133_1_gram128_run0 : Option (Grid 12) := box12133_1_gram128_run0Rows.map Grid.ofRows
private theorem box12133_1_gram128_run0_eq : (box12133_1_gram126_right.bind (run row12133Orientation.signs 26 0xb052b5a1b2a150a1a251ba4151a9ba8551a4b184b0845183a941a041b58054b8b4985398b0985098938491849084ba814081a841)) = box12133_1_gram128_run0 := by decide +kernel

private theorem box12133_1_gram128_run : box12133_1_gram126_right.bind (run row12133Orientation.signs 26 0xb052b5a1b2a150a1a251ba4151a9ba8551a4b184b0845183a941a041b58054b8b4985398b0985098938491849084ba814081a841) = box12133_1_gram128_run0 :=
  box12133_1_gram128_run0_eq

def box12133_1_gram128 : Tree 12 := .close 26 0xb052b5a1b2a150a1a251ba4151a9ba8551a4b184b0845183a941a041b58054b8b4985398b0985098938491849084ba814081a841
private theorem box12133_1_gram128_checked : box12133_1_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram126_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram128_run (by decide +kernel)

def box12133_1_gram126 : Tree 12 := .split 12 0xb5805398b09893819081a9419031b1989384918443818031 4 8 (34420373934180) box12133_1_gram127 box12133_1_gram128
private theorem box12133_1_gram126_checked : box12133_1_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram122_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram126_run box12133_1_gram126_left_eq box12133_1_gram126_right_eq box12133_1_gram127_checked box12133_1_gram128_checked

def box12133_1_gram122 : Tree 12 := .split 0 0x0 1 8 (135135560875757) box12133_1_gram123 box12133_1_gram126
private theorem box12133_1_gram122_checked : box12133_1_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram112_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram122_run box12133_1_gram122_left_eq box12133_1_gram122_right_eq box12133_1_gram123_checked box12133_1_gram126_checked

def box12133_1_gram112 : Tree 12 := .split 1 0x9184 1 10 (85872992000666) box12133_1_gram113 box12133_1_gram122
private theorem box12133_1_gram112_checked : box12133_1_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram111_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram112_run box12133_1_gram112_left_eq box12133_1_gram112_right_eq box12133_1_gram113_checked box12133_1_gram122_checked

private def box12133_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram111_right.bind (run row12133Orientation.signs 2 0xb4984081))).map Grid.toRows)
private def box12133_1_gram129_run0 : Option (Grid 12) := box12133_1_gram129_run0Rows.map Grid.ofRows
private theorem box12133_1_gram129_run0_eq : (box12133_1_gram111_right.bind (run row12133Orientation.signs 2 0xb4984081)) = box12133_1_gram129_run0 := by decide +kernel

private theorem box12133_1_gram129_run : box12133_1_gram111_right.bind (run row12133Orientation.signs 2 0xb4984081) = box12133_1_gram129_run0 :=
  box12133_1_gram129_run0_eq

private def box12133_1_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram129_run0 0 0 1 10 (85872992000666) false).map Grid.toRows)
private def box12133_1_gram129_left : Option (Grid 12) := box12133_1_gram129_leftRows.map Grid.ofRows
private theorem box12133_1_gram129_left_eq : splitChild? row12133Orientation.signs box12133_1_gram129_run0 0 0 1 10 (85872992000666) false = box12133_1_gram129_left := by decide +kernel

private def box12133_1_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram129_run0 0 0 1 10 (85872992000666) true).map Grid.toRows)
private def box12133_1_gram129_right : Option (Grid 12) := box12133_1_gram129_rightRows.map Grid.ofRows
private theorem box12133_1_gram129_right_eq : splitChild? row12133Orientation.signs box12133_1_gram129_run0 0 0 1 10 (85872992000666) true = box12133_1_gram129_right := by decide +kernel

private def box12133_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram129_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_1_gram130_run0 : Option (Grid 12) := box12133_1_gram130_run0Rows.map Grid.ofRows
private theorem box12133_1_gram130_run0_eq : (box12133_1_gram129_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_1_gram130_run0 := by decide +kernel

private theorem box12133_1_gram130_run : box12133_1_gram129_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_1_gram130_run0 :=
  box12133_1_gram130_run0_eq

private def box12133_1_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram130_run0 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram130_left : Option (Grid 12) := box12133_1_gram130_leftRows.map Grid.ofRows
private theorem box12133_1_gram130_left_eq : splitChild? row12133Orientation.signs box12133_1_gram130_run0 0 0 1 8 (135135560875757) false = box12133_1_gram130_left := by decide +kernel

private def box12133_1_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram130_run0 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram130_right : Option (Grid 12) := box12133_1_gram130_rightRows.map Grid.ofRows
private theorem box12133_1_gram130_right_eq : splitChild? row12133Orientation.signs box12133_1_gram130_run0 0 0 1 8 (135135560875757) true = box12133_1_gram130_right := by decide +kernel

private def box12133_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram130_left.bind (run row12133Orientation.signs 32 0xb02121b02130b120b210321021b772b6b062b7a1ba71b27172b6ba85b7a1b271a840ba8560b3b243a041b731b580a8404210b198ba84b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_1_gram131_run0 : Option (Grid 12) := box12133_1_gram131_run0Rows.map Grid.ofRows
private theorem box12133_1_gram131_run0_eq : (box12133_1_gram130_left.bind (run row12133Orientation.signs 32 0xb02121b02130b120b210321021b772b6b062b7a1ba71b27172b6ba85b7a1b271a840ba8560b3b243a041b731b580a8404210b198ba84b3849184b08443814081a8418031)) = box12133_1_gram131_run0 := by decide +kernel

private def box12133_1_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram131_run0.bind (run row12133Orientation.signs 2 0xb02121b0))).map Grid.toRows)
private def box12133_1_gram131_run32 : Option (Grid 12) := box12133_1_gram131_run32Rows.map Grid.ofRows
private theorem box12133_1_gram131_run32_eq : (box12133_1_gram131_run0.bind (run row12133Orientation.signs 2 0xb02121b0)) = box12133_1_gram131_run32 := by decide +kernel

private theorem box12133_1_gram131_run : box12133_1_gram130_left.bind (run row12133Orientation.signs 34 0xb02121b02130b120b210321021b772b6b062b7a1ba71b27172b6ba85b7a1b271a840ba8560b3b243a041b731b580a8404210b198ba84b3849184b08443814081a8418031) = box12133_1_gram131_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb02121b02130b120b210321021b772b6b062b7a1ba71b27172b6ba85b7a1b271a840ba8560b3b243a041b731b580a8404210b198ba84b3849184b08443814081a8418031 box12133_1_gram131_run0_eq (box12133_1_gram131_run32_eq)

def box12133_1_gram131 : Tree 12 := .close 34 0xb02121b02130b120b210321021b772b6b062b7a1ba71b27172b6ba85b7a1b271a840ba8560b3b243a041b731b580a8404210b198ba84b3849184b08443814081a8418031
private theorem box12133_1_gram131_checked : box12133_1_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram130_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram131_run (by decide +kernel)

private def box12133_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram130_right.bind (run row12133Orientation.signs 28 0xb3212130321021bab1a2ba51a25151a454b8b5a1ba8551a454b8b5a1ba855183ba41b5805398b198ba84b38493849184b0844381a8418031))).map Grid.toRows)
private def box12133_1_gram132_run0 : Option (Grid 12) := box12133_1_gram132_run0Rows.map Grid.ofRows
private theorem box12133_1_gram132_run0_eq : (box12133_1_gram130_right.bind (run row12133Orientation.signs 28 0xb3212130321021bab1a2ba51a25151a454b8b5a1ba8551a454b8b5a1ba855183ba41b5805398b198ba84b38493849184b0844381a8418031)) = box12133_1_gram132_run0 := by decide +kernel

private theorem box12133_1_gram132_run : box12133_1_gram130_right.bind (run row12133Orientation.signs 28 0xb3212130321021bab1a2ba51a25151a454b8b5a1ba8551a454b8b5a1ba855183ba41b5805398b198ba84b38493849184b0844381a8418031) = box12133_1_gram132_run0 :=
  box12133_1_gram132_run0_eq

def box12133_1_gram132 : Tree 12 := .close 28 0xb3212130321021bab1a2ba51a25151a454b8b5a1ba8551a454b8b5a1ba855183ba41b5805398b198ba84b38493849184b0844381a8418031
private theorem box12133_1_gram132_checked : box12133_1_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram130_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram132_run (by decide +kernel)

def box12133_1_gram130 : Tree 12 := .split 2 0x42a1a041 1 8 (135135560875757) box12133_1_gram131 box12133_1_gram132
private theorem box12133_1_gram130_checked : box12133_1_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram129_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram130_run box12133_1_gram130_left_eq box12133_1_gram130_right_eq box12133_1_gram131_checked box12133_1_gram132_checked

private theorem box12133_1_gram133_run : box12133_1_gram129_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram129_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram129_right

private def box12133_1_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram129_right 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram133_left : Option (Grid 12) := box12133_1_gram133_leftRows.map Grid.ofRows
private theorem box12133_1_gram133_left_eq : splitChild? row12133Orientation.signs box12133_1_gram129_right 0 0 1 8 (135135560875757) false = box12133_1_gram133_left := by decide +kernel

private def box12133_1_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram129_right 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram133_right : Option (Grid 12) := box12133_1_gram133_rightRows.map Grid.ofRows
private theorem box12133_1_gram133_right_eq : splitChild? row12133Orientation.signs box12133_1_gram129_right 0 0 1 8 (135135560875757) true = box12133_1_gram133_right := by decide +kernel

private def box12133_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram133_left.bind (run row12133Orientation.signs 24 0x21a551a4a2b154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b8a041b580b1985198ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_1_gram134_run0 : Option (Grid 12) := box12133_1_gram134_run0Rows.map Grid.ofRows
private theorem box12133_1_gram134_run0_eq : (box12133_1_gram133_left.bind (run row12133Orientation.signs 24 0x21a551a4a2b154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b8a041b580b1985198ba849184b0844081a8418031)) = box12133_1_gram134_run0 := by decide +kernel

private theorem box12133_1_gram134_run : box12133_1_gram133_left.bind (run row12133Orientation.signs 24 0x21a551a4a2b154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b8a041b580b1985198ba849184b0844081a8418031) = box12133_1_gram134_run0 :=
  box12133_1_gram134_run0_eq

def box12133_1_gram134 : Tree 12 := .close 24 0x21a551a4a2b154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b8a041b580b1985198ba849184b0844081a8418031
private theorem box12133_1_gram134_checked : box12133_1_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram133_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram134_run (by decide +kernel)

private def box12133_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram133_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b1a451a454b8ba855183b580b198ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_1_gram135_run0 : Option (Grid 12) := box12133_1_gram135_run0Rows.map Grid.ofRows
private theorem box12133_1_gram135_run0_eq : (box12133_1_gram133_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b1a451a454b8ba855183b580b198ba849184b0844081a8418031)) = box12133_1_gram135_run0 := by decide +kernel

private theorem box12133_1_gram135_run : box12133_1_gram133_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b1a451a454b8ba855183b580b198ba849184b0844081a8418031) = box12133_1_gram135_run0 :=
  box12133_1_gram135_run0_eq

def box12133_1_gram135 : Tree 12 := .close 18 0x108551a454b8b5a1ba41b1a451a454b8ba855183b580b198ba849184b0844081a8418031
private theorem box12133_1_gram135_checked : box12133_1_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram133_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram135_run (by decide +kernel)

def box12133_1_gram133 : Tree 12 := .split 0 0x0 1 8 (135135560875757) box12133_1_gram134 box12133_1_gram135
private theorem box12133_1_gram133_checked : box12133_1_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram129_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram133_run box12133_1_gram133_left_eq box12133_1_gram133_right_eq box12133_1_gram134_checked box12133_1_gram135_checked

def box12133_1_gram129 : Tree 12 := .split 2 0xb4984081 1 10 (85872992000666) box12133_1_gram130 box12133_1_gram133
private theorem box12133_1_gram129_checked : box12133_1_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram111_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram129_run box12133_1_gram129_left_eq box12133_1_gram129_right_eq box12133_1_gram130_checked box12133_1_gram133_checked

def box12133_1_gram111 : Tree 12 := .split 0 0x0 4 8 (54160013638720) box12133_1_gram112 box12133_1_gram129
private theorem box12133_1_gram111_checked : box12133_1_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram110_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram111_run box12133_1_gram111_left_eq box12133_1_gram111_right_eq box12133_1_gram112_checked box12133_1_gram129_checked

private def box12133_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram110_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_1_gram136_run0 : Option (Grid 12) := box12133_1_gram136_run0Rows.map Grid.ofRows
private theorem box12133_1_gram136_run0_eq : (box12133_1_gram110_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_1_gram136_run0 := by decide +kernel

private theorem box12133_1_gram136_run : box12133_1_gram110_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_1_gram136_run0 :=
  box12133_1_gram136_run0_eq

private def box12133_1_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram136_run0 0 0 4 8 (58986262868299) false).map Grid.toRows)
private def box12133_1_gram136_left : Option (Grid 12) := box12133_1_gram136_leftRows.map Grid.ofRows
private theorem box12133_1_gram136_left_eq : splitChild? row12133Orientation.signs box12133_1_gram136_run0 0 0 4 8 (58986262868299) false = box12133_1_gram136_left := by decide +kernel

private def box12133_1_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram136_run0 0 0 4 8 (58986262868299) true).map Grid.toRows)
private def box12133_1_gram136_right : Option (Grid 12) := box12133_1_gram136_rightRows.map Grid.ofRows
private theorem box12133_1_gram136_right_eq : splitChild? row12133Orientation.signs box12133_1_gram136_run0 0 0 4 8 (58986262868299) true = box12133_1_gram136_right := by decide +kernel

private def box12133_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram136_left.bind (run row12133Orientation.signs 14 0x51a454b8b580b084518380314031539893814381b498918481434381))).map Grid.toRows)
private def box12133_1_gram137_run0 : Option (Grid 12) := box12133_1_gram137_run0Rows.map Grid.ofRows
private theorem box12133_1_gram137_run0_eq : (box12133_1_gram136_left.bind (run row12133Orientation.signs 14 0x51a454b8b580b084518380314031539893814381b498918481434381)) = box12133_1_gram137_run0 := by decide +kernel

private theorem box12133_1_gram137_run : box12133_1_gram136_left.bind (run row12133Orientation.signs 14 0x51a454b8b580b084518380314031539893814381b498918481434381) = box12133_1_gram137_run0 :=
  box12133_1_gram137_run0_eq

private def box12133_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram137_run0 0 0 1 10 (85872992000666) false).map Grid.toRows)
private def box12133_1_gram137_left : Option (Grid 12) := box12133_1_gram137_leftRows.map Grid.ofRows
private theorem box12133_1_gram137_left_eq : splitChild? row12133Orientation.signs box12133_1_gram137_run0 0 0 1 10 (85872992000666) false = box12133_1_gram137_left := by decide +kernel

private def box12133_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram137_run0 0 0 1 10 (85872992000666) true).map Grid.toRows)
private def box12133_1_gram137_right : Option (Grid 12) := box12133_1_gram137_rightRows.map Grid.ofRows
private theorem box12133_1_gram137_right_eq : splitChild? row12133Orientation.signs box12133_1_gram137_run0 0 0 1 10 (85872992000666) true = box12133_1_gram137_right := by decide +kernel

private def box12133_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram137_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941))).map Grid.toRows)
private def box12133_1_gram138_run0 : Option (Grid 12) := box12133_1_gram138_run0Rows.map Grid.ofRows
private theorem box12133_1_gram138_run0_eq : (box12133_1_gram137_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941)) = box12133_1_gram138_run0 := by decide +kernel

private theorem box12133_1_gram138_run : box12133_1_gram137_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941) = box12133_1_gram138_run0 :=
  box12133_1_gram138_run0_eq

def box12133_1_gram138 : Tree 12 := .close 6 0x1085519454a1548151a9a941
private theorem box12133_1_gram138_checked : box12133_1_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram137_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram138_run (by decide +kernel)

private def box12133_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram137_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941))).map Grid.toRows)
private def box12133_1_gram139_run0 : Option (Grid 12) := box12133_1_gram139_run0Rows.map Grid.ofRows
private theorem box12133_1_gram139_run0_eq : (box12133_1_gram137_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941)) = box12133_1_gram139_run0 := by decide +kernel

private theorem box12133_1_gram139_run : box12133_1_gram137_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941) = box12133_1_gram139_run0 :=
  box12133_1_gram139_run0_eq

def box12133_1_gram139 : Tree 12 := .close 4 0x805151a951a4a941
private theorem box12133_1_gram139_checked : box12133_1_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram137_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram139_run (by decide +kernel)

def box12133_1_gram137 : Tree 12 := .split 14 0x51a454b8b580b084518380314031539893814381b498918481434381 1 10 (85872992000666) box12133_1_gram138 box12133_1_gram139
private theorem box12133_1_gram137_checked : box12133_1_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram136_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram137_run box12133_1_gram137_left_eq box12133_1_gram137_right_eq box12133_1_gram138_checked box12133_1_gram139_checked

private def box12133_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram136_right.bind (run row12133Orientation.signs 6 0xb580b0844031b49891844381))).map Grid.toRows)
private def box12133_1_gram140_run0 : Option (Grid 12) := box12133_1_gram140_run0Rows.map Grid.ofRows
private theorem box12133_1_gram140_run0_eq : (box12133_1_gram136_right.bind (run row12133Orientation.signs 6 0xb580b0844031b49891844381)) = box12133_1_gram140_run0 := by decide +kernel

private theorem box12133_1_gram140_run : box12133_1_gram136_right.bind (run row12133Orientation.signs 6 0xb580b0844031b49891844381) = box12133_1_gram140_run0 :=
  box12133_1_gram140_run0_eq

private def box12133_1_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram140_run0 0 0 1 10 (85872992000666) false).map Grid.toRows)
private def box12133_1_gram140_left : Option (Grid 12) := box12133_1_gram140_leftRows.map Grid.ofRows
private theorem box12133_1_gram140_left_eq : splitChild? row12133Orientation.signs box12133_1_gram140_run0 0 0 1 10 (85872992000666) false = box12133_1_gram140_left := by decide +kernel

private def box12133_1_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram140_run0 0 0 1 10 (85872992000666) true).map Grid.toRows)
private def box12133_1_gram140_right : Option (Grid 12) := box12133_1_gram140_rightRows.map Grid.ofRows
private theorem box12133_1_gram140_right_eq : splitChild? row12133Orientation.signs box12133_1_gram140_run0 0 0 1 10 (85872992000666) true = box12133_1_gram140_right := by decide +kernel

private theorem box12133_1_gram141_run : box12133_1_gram140_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram140_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram140_left

private def box12133_1_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram140_left 0 0 1 8 (181396356926838) false).map Grid.toRows)
private def box12133_1_gram141_left : Option (Grid 12) := box12133_1_gram141_leftRows.map Grid.ofRows
private theorem box12133_1_gram141_left_eq : splitChild? row12133Orientation.signs box12133_1_gram140_left 0 0 1 8 (181396356926838) false = box12133_1_gram141_left := by decide +kernel

private def box12133_1_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram140_left 0 0 1 8 (181396356926838) true).map Grid.toRows)
private def box12133_1_gram141_right : Option (Grid 12) := box12133_1_gram141_rightRows.map Grid.ofRows
private theorem box12133_1_gram141_right_eq : splitChild? row12133Orientation.signs box12133_1_gram140_left 0 0 1 8 (181396356926838) true = box12133_1_gram141_right := by decide +kernel

private def box12133_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram141_left.bind (run row12133Orientation.signs 8 0xb580b08451835398ba849384a8418031))).map Grid.toRows)
private def box12133_1_gram142_run0 : Option (Grid 12) := box12133_1_gram142_run0Rows.map Grid.ofRows
private theorem box12133_1_gram142_run0_eq : (box12133_1_gram141_left.bind (run row12133Orientation.signs 8 0xb580b08451835398ba849384a8418031)) = box12133_1_gram142_run0 := by decide +kernel

private theorem box12133_1_gram142_run : box12133_1_gram141_left.bind (run row12133Orientation.signs 8 0xb580b08451835398ba849384a8418031) = box12133_1_gram142_run0 :=
  box12133_1_gram142_run0_eq

private def box12133_1_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram142_run0 0 0 4 8 (76312777958049) false).map Grid.toRows)
private def box12133_1_gram142_left : Option (Grid 12) := box12133_1_gram142_leftRows.map Grid.ofRows
private theorem box12133_1_gram142_left_eq : splitChild? row12133Orientation.signs box12133_1_gram142_run0 0 0 4 8 (76312777958049) false = box12133_1_gram142_left := by decide +kernel

private def box12133_1_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram142_run0 0 0 4 8 (76312777958049) true).map Grid.toRows)
private def box12133_1_gram142_right : Option (Grid 12) := box12133_1_gram142_rightRows.map Grid.ofRows
private theorem box12133_1_gram142_right_eq : splitChild? row12133Orientation.signs box12133_1_gram142_run0 0 0 4 8 (76312777958049) true = box12133_1_gram142_right := by decide +kernel

private def box12133_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram142_left.bind (run row12133Orientation.signs 21 0xb1a5a195ba85b1a451a45483518343b1ba41a941b580b4985398b198ba85b38493849184b0844381a841))).map Grid.toRows)
private def box12133_1_gram143_run0 : Option (Grid 12) := box12133_1_gram143_run0Rows.map Grid.ofRows
private theorem box12133_1_gram143_run0_eq : (box12133_1_gram142_left.bind (run row12133Orientation.signs 21 0xb1a5a195ba85b1a451a45483518343b1ba41a941b580b4985398b198ba85b38493849184b0844381a841)) = box12133_1_gram143_run0 := by decide +kernel

private theorem box12133_1_gram143_run : box12133_1_gram142_left.bind (run row12133Orientation.signs 21 0xb1a5a195ba85b1a451a45483518343b1ba41a941b580b4985398b198ba85b38493849184b0844381a841) = box12133_1_gram143_run0 :=
  box12133_1_gram143_run0_eq

def box12133_1_gram143 : Tree 12 := .close 21 0xb1a5a195ba85b1a451a45483518343b1ba41a941b580b4985398b198ba85b38493849184b0844381a841
private theorem box12133_1_gram143_checked : box12133_1_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram142_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram143_run (by decide +kernel)

private def box12133_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram142_right.bind (run row12133Orientation.signs 21 0x41baa195ba85a8b4b1a451a45483518343b1b5a1ba41a941b4985398b198ba85b384938491844381a841))).map Grid.toRows)
private def box12133_1_gram144_run0 : Option (Grid 12) := box12133_1_gram144_run0Rows.map Grid.ofRows
private theorem box12133_1_gram144_run0_eq : (box12133_1_gram142_right.bind (run row12133Orientation.signs 21 0x41baa195ba85a8b4b1a451a45483518343b1b5a1ba41a941b4985398b198ba85b384938491844381a841)) = box12133_1_gram144_run0 := by decide +kernel

private theorem box12133_1_gram144_run : box12133_1_gram142_right.bind (run row12133Orientation.signs 21 0x41baa195ba85a8b4b1a451a45483518343b1b5a1ba41a941b4985398b198ba85b384938491844381a841) = box12133_1_gram144_run0 :=
  box12133_1_gram144_run0_eq

def box12133_1_gram144 : Tree 12 := .close 21 0x41baa195ba85a8b4b1a451a45483518343b1b5a1ba41a941b4985398b198ba85b384938491844381a841
private theorem box12133_1_gram144_checked : box12133_1_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram142_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram144_run (by decide +kernel)

def box12133_1_gram142 : Tree 12 := .split 8 0xb580b08451835398ba849384a8418031 4 8 (76312777958049) box12133_1_gram143 box12133_1_gram144
private theorem box12133_1_gram142_checked : box12133_1_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram141_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram142_run box12133_1_gram142_left_eq box12133_1_gram142_right_eq box12133_1_gram143_checked box12133_1_gram144_checked

private def box12133_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram141_right.bind (run row12133Orientation.signs 28 0x51a4519454a154b851a4b5a1b58054b8ba8551a4b043ba414031b58054b8ba94b04343b1a9414031b580b1985198b38491844381a8418031))).map Grid.toRows)
private def box12133_1_gram145_run0 : Option (Grid 12) := box12133_1_gram145_run0Rows.map Grid.ofRows
private theorem box12133_1_gram145_run0_eq : (box12133_1_gram141_right.bind (run row12133Orientation.signs 28 0x51a4519454a154b851a4b5a1b58054b8ba8551a4b043ba414031b58054b8ba94b04343b1a9414031b580b1985198b38491844381a8418031)) = box12133_1_gram145_run0 := by decide +kernel

private theorem box12133_1_gram145_run : box12133_1_gram141_right.bind (run row12133Orientation.signs 28 0x51a4519454a154b851a4b5a1b58054b8ba8551a4b043ba414031b58054b8ba94b04343b1a9414031b580b1985198b38491844381a8418031) = box12133_1_gram145_run0 :=
  box12133_1_gram145_run0_eq

def box12133_1_gram145 : Tree 12 := .close 28 0x51a4519454a154b851a4b5a1b58054b8ba8551a4b043ba414031b58054b8ba94b04343b1a9414031b580b1985198b38491844381a8418031
private theorem box12133_1_gram145_checked : box12133_1_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram141_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram145_run (by decide +kernel)

def box12133_1_gram141 : Tree 12 := .split 0 0x0 1 8 (181396356926838) box12133_1_gram142 box12133_1_gram145
private theorem box12133_1_gram141_checked : box12133_1_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram140_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram141_run box12133_1_gram141_left_eq box12133_1_gram141_right_eq box12133_1_gram142_checked box12133_1_gram145_checked

private def box12133_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram140_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941))).map Grid.toRows)
private def box12133_1_gram146_run0 : Option (Grid 12) := box12133_1_gram146_run0Rows.map Grid.ofRows
private theorem box12133_1_gram146_run0_eq : (box12133_1_gram140_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941)) = box12133_1_gram146_run0 := by decide +kernel

private theorem box12133_1_gram146_run : box12133_1_gram140_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941) = box12133_1_gram146_run0 :=
  box12133_1_gram146_run0_eq

private def box12133_1_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram146_run0 0 0 1 8 (181396356926838) false).map Grid.toRows)
private def box12133_1_gram146_left : Option (Grid 12) := box12133_1_gram146_leftRows.map Grid.ofRows
private theorem box12133_1_gram146_left_eq : splitChild? row12133Orientation.signs box12133_1_gram146_run0 0 0 1 8 (181396356926838) false = box12133_1_gram146_left := by decide +kernel

private def box12133_1_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram146_run0 0 0 1 8 (181396356926838) true).map Grid.toRows)
private def box12133_1_gram146_right : Option (Grid 12) := box12133_1_gram146_rightRows.map Grid.ofRows
private theorem box12133_1_gram146_right_eq : splitChild? row12133Orientation.signs box12133_1_gram146_run0 0 0 1 8 (181396356926838) true = box12133_1_gram146_right := by decide +kernel

private def box12133_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram146_left.bind (run row12133Orientation.signs 32 0x41bab19891a5ba85a9b4b1a451a451945483a8b153b1b5a154a151baba85b1a451a4a8b1ba4154b8ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031))).map Grid.toRows)
private def box12133_1_gram147_run0 : Option (Grid 12) := box12133_1_gram147_run0Rows.map Grid.ofRows
private theorem box12133_1_gram147_run0_eq : (box12133_1_gram146_left.bind (run row12133Orientation.signs 32 0x41bab19891a5ba85a9b4b1a451a451945483a8b153b1b5a154a151baba85b1a451a4a8b1ba4154b8ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031)) = box12133_1_gram147_run0 := by decide +kernel

private def box12133_1_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram147_run0.bind (run row12133Orientation.signs 4 0x41bab19891a5ba85))).map Grid.toRows)
private def box12133_1_gram147_run32 : Option (Grid 12) := box12133_1_gram147_run32Rows.map Grid.ofRows
private theorem box12133_1_gram147_run32_eq : (box12133_1_gram147_run0.bind (run row12133Orientation.signs 4 0x41bab19891a5ba85)) = box12133_1_gram147_run32 := by decide +kernel

private theorem box12133_1_gram147_run : box12133_1_gram146_left.bind (run row12133Orientation.signs 36 0x41bab19891a5ba85a9b4b1a451a451945483a8b153b1b5a154a151baba85b1a451a4a8b1ba4154b8ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031) = box12133_1_gram147_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x41bab19891a5ba85a9b4b1a451a451945483a8b153b1b5a154a151baba85b1a451a4a8b1ba4154b8ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031 box12133_1_gram147_run0_eq (box12133_1_gram147_run32_eq)

def box12133_1_gram147 : Tree 12 := .close 36 0x41bab19891a5ba85a9b4b1a451a451945483a8b153b1b5a154a151baba85b1a451a4a8b1ba4154b8ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031
private theorem box12133_1_gram147_checked : box12133_1_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram146_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram147_run (by decide +kernel)

private def box12133_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram146_right.bind (run row12133Orientation.signs 20 0xb1a5ba85a8b4b5a4b1a451a454a1ba4154b8ba85b1a4b580b1985198ba859184b0844081a8418031))).map Grid.toRows)
private def box12133_1_gram148_run0 : Option (Grid 12) := box12133_1_gram148_run0Rows.map Grid.ofRows
private theorem box12133_1_gram148_run0_eq : (box12133_1_gram146_right.bind (run row12133Orientation.signs 20 0xb1a5ba85a8b4b5a4b1a451a454a1ba4154b8ba85b1a4b580b1985198ba859184b0844081a8418031)) = box12133_1_gram148_run0 := by decide +kernel

private theorem box12133_1_gram148_run : box12133_1_gram146_right.bind (run row12133Orientation.signs 20 0xb1a5ba85a8b4b5a4b1a451a454a1ba4154b8ba85b1a4b580b1985198ba859184b0844081a8418031) = box12133_1_gram148_run0 :=
  box12133_1_gram148_run0_eq

def box12133_1_gram148 : Tree 12 := .close 20 0xb1a5ba85a8b4b5a4b1a451a454a1ba4154b8ba85b1a4b580b1985198ba859184b0844081a8418031
private theorem box12133_1_gram148_checked : box12133_1_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram146_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram148_run (by decide +kernel)

def box12133_1_gram146 : Tree 12 := .split 3 0x51a4ba94a941 1 8 (181396356926838) box12133_1_gram147 box12133_1_gram148
private theorem box12133_1_gram146_checked : box12133_1_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram140_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram146_run box12133_1_gram146_left_eq box12133_1_gram146_right_eq box12133_1_gram147_checked box12133_1_gram148_checked

def box12133_1_gram140 : Tree 12 := .split 6 0xb580b0844031b49891844381 1 10 (85872992000666) box12133_1_gram141 box12133_1_gram146
private theorem box12133_1_gram140_checked : box12133_1_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram136_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram140_run box12133_1_gram140_left_eq box12133_1_gram140_right_eq box12133_1_gram141_checked box12133_1_gram146_checked

def box12133_1_gram136 : Tree 12 := .split 1 0x8431 4 8 (58986262868299) box12133_1_gram137 box12133_1_gram140
private theorem box12133_1_gram136_checked : box12133_1_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram110_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram136_run box12133_1_gram136_left_eq box12133_1_gram136_right_eq box12133_1_gram137_checked box12133_1_gram140_checked

def box12133_1_gram110 : Tree 12 := .split 0 0x0 1 8 (158265958901298) box12133_1_gram111 box12133_1_gram136
theorem box12133_1_gram110_checked : box12133_1_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram56_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram110_run box12133_1_gram110_left_eq box12133_1_gram110_right_eq box12133_1_gram111_checked box12133_1_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
