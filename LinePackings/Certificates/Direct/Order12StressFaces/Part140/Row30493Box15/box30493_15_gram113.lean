module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15.Bounds

/-! # Gram checks for row 30493 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_15_gram113_run : box30493_15_gram93_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram93_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram93_right

private def box30493_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram93_right 0 0 2 3 (74838235458786) false).map Grid.toRows)
private def box30493_15_gram113_left : Option (Grid 12) := box30493_15_gram113_leftRows.map Grid.ofRows
private theorem box30493_15_gram113_left_eq : splitChild? row30493Orientation.signs box30493_15_gram93_right 0 0 2 3 (74838235458786) false = box30493_15_gram113_left := by decide +kernel

private def box30493_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram93_right 0 0 2 3 (74838235458786) true).map Grid.toRows)
private def box30493_15_gram113_right : Option (Grid 12) := box30493_15_gram113_rightRows.map Grid.ofRows
private theorem box30493_15_gram113_right_eq : splitChild? row30493Orientation.signs box30493_15_gram93_right 0 0 2 3 (74838235458786) true = box30493_15_gram113_right := by decide +kernel

private def box30493_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram113_left.bind (run row30493Orientation.signs 5 0x70323270703232707032))).map Grid.toRows)
private def box30493_15_gram114_run0 : Option (Grid 12) := box30493_15_gram114_run0Rows.map Grid.ofRows
private theorem box30493_15_gram114_run0_eq : (box30493_15_gram113_left.bind (run row30493Orientation.signs 5 0x70323270703232707032)) = box30493_15_gram114_run0 := by decide +kernel

private theorem box30493_15_gram114_run : box30493_15_gram113_left.bind (run row30493Orientation.signs 5 0x70323270703232707032) = box30493_15_gram114_run0 :=
  box30493_15_gram114_run0_eq

def box30493_15_gram114 : Tree 12 := .close 5 0x70323270703232707032
private theorem box30493_15_gram114_checked : box30493_15_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram114_run (by decide +kernel)

private def box30493_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram113_right.bind (run row30493Orientation.signs 2 0x98329532))).map Grid.toRows)
private def box30493_15_gram115_run0 : Option (Grid 12) := box30493_15_gram115_run0Rows.map Grid.ofRows
private theorem box30493_15_gram115_run0_eq : (box30493_15_gram113_right.bind (run row30493Orientation.signs 2 0x98329532)) = box30493_15_gram115_run0 := by decide +kernel

private theorem box30493_15_gram115_run : box30493_15_gram113_right.bind (run row30493Orientation.signs 2 0x98329532) = box30493_15_gram115_run0 :=
  box30493_15_gram115_run0_eq

private def box30493_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram115_run0 0 0 3 5 (-80451446055557) false).map Grid.toRows)
private def box30493_15_gram115_left : Option (Grid 12) := box30493_15_gram115_leftRows.map Grid.ofRows
private theorem box30493_15_gram115_left_eq : splitChild? row30493Orientation.signs box30493_15_gram115_run0 0 0 3 5 (-80451446055557) false = box30493_15_gram115_left := by decide +kernel

private def box30493_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram115_run0 0 0 3 5 (-80451446055557) true).map Grid.toRows)
private def box30493_15_gram115_right : Option (Grid 12) := box30493_15_gram115_rightRows.map Grid.ofRows
private theorem box30493_15_gram115_right_eq : splitChild? row30493Orientation.signs box30493_15_gram115_run0 0 0 3 5 (-80451446055557) true = box30493_15_gram115_right := by decide +kernel

private def box30493_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram115_left.bind (run row30493Orientation.signs 6 0x421040312150312021535032))).map Grid.toRows)
private def box30493_15_gram116_run0 : Option (Grid 12) := box30493_15_gram116_run0Rows.map Grid.ofRows
private theorem box30493_15_gram116_run0_eq : (box30493_15_gram115_left.bind (run row30493Orientation.signs 6 0x421040312150312021535032)) = box30493_15_gram116_run0 := by decide +kernel

private theorem box30493_15_gram116_run : box30493_15_gram115_left.bind (run row30493Orientation.signs 6 0x421040312150312021535032) = box30493_15_gram116_run0 :=
  box30493_15_gram116_run0_eq

private def box30493_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram116_run0 0 0 2 3 (79334421809304) false).map Grid.toRows)
private def box30493_15_gram116_left : Option (Grid 12) := box30493_15_gram116_leftRows.map Grid.ofRows
private theorem box30493_15_gram116_left_eq : splitChild? row30493Orientation.signs box30493_15_gram116_run0 0 0 2 3 (79334421809304) false = box30493_15_gram116_left := by decide +kernel

private def box30493_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram116_run0 0 0 2 3 (79334421809304) true).map Grid.toRows)
private def box30493_15_gram116_right : Option (Grid 12) := box30493_15_gram116_rightRows.map Grid.ofRows
private theorem box30493_15_gram116_right_eq : splitChild? row30493Orientation.signs box30493_15_gram116_run0 0 0 2 3 (79334421809304) true = box30493_15_gram116_right := by decide +kernel

private def box30493_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram116_left.bind (run row30493Orientation.signs 32 0xb1944392b431423143924231439242314392423143924231b560b175917543917120312092869175b953985321507120b375b075978395638753865363526052753270325032))).map Grid.toRows)
private def box30493_15_gram117_run0 : Option (Grid 12) := box30493_15_gram117_run0Rows.map Grid.ofRows
private theorem box30493_15_gram117_run0_eq : (box30493_15_gram116_left.bind (run row30493Orientation.signs 32 0xb1944392b431423143924231439242314392423143924231b560b175917543917120312092869175b953985321507120b375b075978395638753865363526052753270325032)) = box30493_15_gram117_run0 := by decide +kernel

private def box30493_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram117_run0.bind (run row30493Orientation.signs 3 0xb1944392b431))).map Grid.toRows)
private def box30493_15_gram117_run32 : Option (Grid 12) := box30493_15_gram117_run32Rows.map Grid.ofRows
private theorem box30493_15_gram117_run32_eq : (box30493_15_gram117_run0.bind (run row30493Orientation.signs 3 0xb1944392b431)) = box30493_15_gram117_run32 := by decide +kernel

private theorem box30493_15_gram117_run : box30493_15_gram116_left.bind (run row30493Orientation.signs 35 0xb1944392b431423143924231439242314392423143924231b560b175917543917120312092869175b953985321507120b375b075978395638753865363526052753270325032) = box30493_15_gram117_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xb1944392b431423143924231439242314392423143924231b560b175917543917120312092869175b953985321507120b375b075978395638753865363526052753270325032 box30493_15_gram117_run0_eq (box30493_15_gram117_run32_eq)

private def box30493_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram117_run32 0 0 3 5 (-83261172394555) false).map Grid.toRows)
private def box30493_15_gram117_left : Option (Grid 12) := box30493_15_gram117_leftRows.map Grid.ofRows
private theorem box30493_15_gram117_left_eq : splitChild? row30493Orientation.signs box30493_15_gram117_run32 0 0 3 5 (-83261172394555) false = box30493_15_gram117_left := by decide +kernel

private def box30493_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram117_run32 0 0 3 5 (-83261172394555) true).map Grid.toRows)
private def box30493_15_gram117_right : Option (Grid 12) := box30493_15_gram117_rightRows.map Grid.ofRows
private theorem box30493_15_gram117_right_eq : splitChild? row30493Orientation.signs box30493_15_gram117_run32 0 0 3 5 (-83261172394555) true = box30493_15_gram117_right := by decide +kernel

private def box30493_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram117_left.bind (run row30493Orientation.signs 32 0x829442b3439243824231312084bab4a8b896b853985384924392b4314231215084ba9286b375b1753175b1949563b953b85398538653825343926352953275325032b4314231))).map Grid.toRows)
private def box30493_15_gram118_run0 : Option (Grid 12) := box30493_15_gram118_run0Rows.map Grid.ofRows
private theorem box30493_15_gram118_run0_eq : (box30493_15_gram117_left.bind (run row30493Orientation.signs 32 0x829442b3439243824231312084bab4a8b896b853985384924392b4314231215084ba9286b375b1753175b1949563b953b85398538653825343926352953275325032b4314231)) = box30493_15_gram118_run0 := by decide +kernel

private def box30493_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram118_run0.bind (run row30493Orientation.signs 3 0x829442b34392))).map Grid.toRows)
private def box30493_15_gram118_run32 : Option (Grid 12) := box30493_15_gram118_run32Rows.map Grid.ofRows
private theorem box30493_15_gram118_run32_eq : (box30493_15_gram118_run0.bind (run row30493Orientation.signs 3 0x829442b34392)) = box30493_15_gram118_run32 := by decide +kernel

private theorem box30493_15_gram118_run : box30493_15_gram117_left.bind (run row30493Orientation.signs 35 0x829442b3439243824231312084bab4a8b896b853985384924392b4314231215084ba9286b375b1753175b1949563b953b85398538653825343926352953275325032b4314231) = box30493_15_gram118_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x829442b3439243824231312084bab4a8b896b853985384924392b4314231215084ba9286b375b1753175b1949563b953b85398538653825343926352953275325032b4314231 box30493_15_gram118_run0_eq (box30493_15_gram118_run32_eq)

def box30493_15_gram118 : Tree 12 := .close 35 0x829442b3439243824231312084bab4a8b896b853985384924392b4314231215084ba9286b375b1753175b1949563b953b85398538653825343926352953275325032b4314231
private theorem box30493_15_gram118_checked : box30493_15_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram118_run (by decide +kernel)

private def box30493_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram117_right.bind (run row30493Orientation.signs 32 0x841081ba40b8b4a8b175b075b8a4b1a4a18481738492b431423140317120312084bab4a8b8969286b853985384924392b43142312150312084ba9286b975b375b1758073b5639563b85398538753865382532153635275325032))).map Grid.toRows)
private def box30493_15_gram119_run0 : Option (Grid 12) := box30493_15_gram119_run0Rows.map Grid.ofRows
private theorem box30493_15_gram119_run0_eq : (box30493_15_gram117_right.bind (run row30493Orientation.signs 32 0x841081ba40b8b4a8b175b075b8a4b1a4a18481738492b431423140317120312084bab4a8b8969286b853985384924392b43142312150312084ba9286b975b375b1758073b5639563b85398538753865382532153635275325032)) = box30493_15_gram119_run0 := by decide +kernel

private def box30493_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram119_run0.bind (run row30493Orientation.signs 13 0x841081ba40b8b4a8b175b075b8a4b1a4a18481738492b4314231))).map Grid.toRows)
private def box30493_15_gram119_run32 : Option (Grid 12) := box30493_15_gram119_run32Rows.map Grid.ofRows
private theorem box30493_15_gram119_run32_eq : (box30493_15_gram119_run0.bind (run row30493Orientation.signs 13 0x841081ba40b8b4a8b175b075b8a4b1a4a18481738492b4314231)) = box30493_15_gram119_run32 := by decide +kernel

private theorem box30493_15_gram119_run : box30493_15_gram117_right.bind (run row30493Orientation.signs 45 0x841081ba40b8b4a8b175b075b8a4b1a4a18481738492b431423140317120312084bab4a8b8969286b853985384924392b43142312150312084ba9286b975b375b1758073b5639563b85398538753865382532153635275325032) = box30493_15_gram119_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x841081ba40b8b4a8b175b075b8a4b1a4a18481738492b431423140317120312084bab4a8b8969286b853985384924392b43142312150312084ba9286b975b375b1758073b5639563b85398538753865382532153635275325032 box30493_15_gram119_run0_eq (box30493_15_gram119_run32_eq)

def box30493_15_gram119 : Tree 12 := .close 45 0x841081ba40b8b4a8b175b075b8a4b1a4a18481738492b431423140317120312084bab4a8b8969286b853985384924392b43142312150312084ba9286b975b375b1758073b5639563b85398538753865382532153635275325032
private theorem box30493_15_gram119_checked : box30493_15_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram117_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram119_run (by decide +kernel)

def box30493_15_gram117 : Tree 12 := .split 35 0xb1944392b431423143924231439242314392423143924231b560b175917543917120312092869175b953985321507120b375b075978395638753865363526052753270325032 3 5 (-83261172394555) box30493_15_gram118 box30493_15_gram119
private theorem box30493_15_gram117_checked : box30493_15_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram117_run box30493_15_gram117_left_eq box30493_15_gram117_right_eq box30493_15_gram118_checked box30493_15_gram119_checked

private def box30493_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram116_right.bind (run row30493Orientation.signs 32 0x43924231439242314392423143924231439242314392423143924231b175439171203120a3b892869175b8539853b86021507120b375b0759783807395638753865382536352605298329532753270325032))).map Grid.toRows)
private def box30493_15_gram120_run0 : Option (Grid 12) := box30493_15_gram120_run0Rows.map Grid.ofRows
private theorem box30493_15_gram120_run0_eq : (box30493_15_gram116_right.bind (run row30493Orientation.signs 32 0x43924231439242314392423143924231439242314392423143924231b175439171203120a3b892869175b8539853b86021507120b375b0759783807395638753865382536352605298329532753270325032)) = box30493_15_gram120_run0 := by decide +kernel

private def box30493_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram120_run0.bind (run row30493Orientation.signs 9 0x439242314392423143924231439242314392))).map Grid.toRows)
private def box30493_15_gram120_run32 : Option (Grid 12) := box30493_15_gram120_run32Rows.map Grid.ofRows
private theorem box30493_15_gram120_run32_eq : (box30493_15_gram120_run0.bind (run row30493Orientation.signs 9 0x439242314392423143924231439242314392)) = box30493_15_gram120_run32 := by decide +kernel

private theorem box30493_15_gram120_run : box30493_15_gram116_right.bind (run row30493Orientation.signs 41 0x43924231439242314392423143924231439242314392423143924231b175439171203120a3b892869175b8539853b86021507120b375b0759783807395638753865382536352605298329532753270325032) = box30493_15_gram120_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x43924231439242314392423143924231439242314392423143924231b175439171203120a3b892869175b8539853b86021507120b375b0759783807395638753865382536352605298329532753270325032 box30493_15_gram120_run0_eq (box30493_15_gram120_run32_eq)

private def box30493_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram120_run32 0 0 3 5 (-83261172394555) false).map Grid.toRows)
private def box30493_15_gram120_left : Option (Grid 12) := box30493_15_gram120_leftRows.map Grid.ofRows
private theorem box30493_15_gram120_left_eq : splitChild? row30493Orientation.signs box30493_15_gram120_run32 0 0 3 5 (-83261172394555) false = box30493_15_gram120_left := by decide +kernel

private def box30493_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram120_run32 0 0 3 5 (-83261172394555) true).map Grid.toRows)
private def box30493_15_gram120_right : Option (Grid 12) := box30493_15_gram120_rightRows.map Grid.ofRows
private theorem box30493_15_gram120_right_eq : splitChild? row30493Orientation.signs box30493_15_gram120_run32 0 0 3 5 (-83261172394555) true = box30493_15_gram120_right := by decide +kernel

private def box30493_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram120_left.bind (run row30493Orientation.signs 32 0xb941b4a891b4b8a4b1a4a184a1b38492b431423184bab4a8b1759175b1a4a184a1b38173849243924382b43142317120312084baa3b89286b95398534392b4314231b860215031209286b075b1a4a1b397838073956398538753865382532153439263526052953275325032b4314231))).map Grid.toRows)
private def box30493_15_gram121_run0 : Option (Grid 12) := box30493_15_gram121_run0Rows.map Grid.ofRows
private theorem box30493_15_gram121_run0_eq : (box30493_15_gram120_left.bind (run row30493Orientation.signs 32 0xb941b4a891b4b8a4b1a4a184a1b38492b431423184bab4a8b1759175b1a4a184a1b38173849243924382b43142317120312084baa3b89286b95398534392b4314231b860215031209286b075b1a4a1b397838073956398538753865382532153439263526052953275325032b4314231)) = box30493_15_gram121_run0 := by decide +kernel

private def box30493_15_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram121_run0.bind (run row30493Orientation.signs 24 0xb941b4a891b4b8a4b1a4a184a1b38492b431423184bab4a8b1759175b1a4a184a1b38173849243924382b43142317120))).map Grid.toRows)
private def box30493_15_gram121_run32 : Option (Grid 12) := box30493_15_gram121_run32Rows.map Grid.ofRows
private theorem box30493_15_gram121_run32_eq : (box30493_15_gram121_run0.bind (run row30493Orientation.signs 24 0xb941b4a891b4b8a4b1a4a184a1b38492b431423184bab4a8b1759175b1a4a184a1b38173849243924382b43142317120)) = box30493_15_gram121_run32 := by decide +kernel

private theorem box30493_15_gram121_run : box30493_15_gram120_left.bind (run row30493Orientation.signs 56 0xb941b4a891b4b8a4b1a4a184a1b38492b431423184bab4a8b1759175b1a4a184a1b38173849243924382b43142317120312084baa3b89286b95398534392b4314231b860215031209286b075b1a4a1b397838073956398538753865382532153439263526052953275325032b4314231) = box30493_15_gram121_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0xb941b4a891b4b8a4b1a4a184a1b38492b431423184bab4a8b1759175b1a4a184a1b38173849243924382b43142317120312084baa3b89286b95398534392b4314231b860215031209286b075b1a4a1b397838073956398538753865382532153439263526052953275325032b4314231 box30493_15_gram121_run0_eq (box30493_15_gram121_run32_eq)

def box30493_15_gram121 : Tree 12 := .close 56 0xb941b4a891b4b8a4b1a4a184a1b38492b431423184bab4a8b1759175b1a4a184a1b38173849243924382b43142317120312084baa3b89286b95398534392b4314231b860215031209286b075b1a4a1b397838073956398538753865382532153439263526052953275325032b4314231
private theorem box30493_15_gram121_checked : box30493_15_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram120_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram121_run (by decide +kernel)

private def box30493_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram120_right.bind (run row30493Orientation.signs 32 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4a184a1b3b953849243924382b431423184bab4a8b1759175b1a4a184a1b3817384924392b43174314231b8607120312084baa3b89286b375b175b075b194b95398534392b4314231b860b5602150712031209286b375b1759175b075b1a4a1b3978380739563b0639853875386538253215343926352605275325032b4314231))).map Grid.toRows)
private def box30493_15_gram122_run0 : Option (Grid 12) := box30493_15_gram122_run0Rows.map Grid.ofRows
private theorem box30493_15_gram122_run0_eq : (box30493_15_gram120_right.bind (run row30493Orientation.signs 32 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4a184a1b3b953849243924382b431423184bab4a8b1759175b1a4a184a1b3817384924392b43174314231b8607120312084baa3b89286b375b175b075b194b95398534392b4314231b860b5602150712031209286b375b1759175b075b1a4a1b3978380739563b0639853875386538253215343926352605275325032b4314231)) = box30493_15_gram122_run0 := by decide +kernel

private def box30493_15_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram122_run0.bind (run row30493Orientation.signs 32 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4a184a1b3b953849243924382b431423184bab4a8b1759175b1a4a184a1b3817384924392b43174314231b8607120312084baa3b89286b375b175b075b194b953))).map Grid.toRows)
private def box30493_15_gram122_run32 : Option (Grid 12) := box30493_15_gram122_run32Rows.map Grid.ofRows
private theorem box30493_15_gram122_run32_eq : (box30493_15_gram122_run0.bind (run row30493Orientation.signs 32 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4a184a1b3b953849243924382b431423184bab4a8b1759175b1a4a184a1b3817384924392b43174314231b8607120312084baa3b89286b375b175b075b194b953)) = box30493_15_gram122_run32 := by decide +kernel

private def box30493_15_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram122_run32.bind (run row30493Orientation.signs 15 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4))).map Grid.toRows)
private def box30493_15_gram122_run64 : Option (Grid 12) := box30493_15_gram122_run64Rows.map Grid.ofRows
private theorem box30493_15_gram122_run64_eq : (box30493_15_gram122_run32.bind (run row30493Orientation.signs 15 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4)) = box30493_15_gram122_run64 := by decide +kernel

private theorem box30493_15_gram122_run : box30493_15_gram120_right.bind (run row30493Orientation.signs 79 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4a184a1b3b953849243924382b431423184bab4a8b1759175b1a4a184a1b3817384924392b43174314231b8607120312084baa3b89286b375b175b075b194b95398534392b4314231b860b5602150712031209286b375b1759175b075b1a4a1b3978380739563b0639853875386538253215343926352605275325032b4314231) = box30493_15_gram122_run64 :=
  run_from_eq row30493Orientation.signs 32 47 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4a184a1b3b953849243924382b431423184bab4a8b1759175b1a4a184a1b3817384924392b43174314231b8607120312084baa3b89286b375b175b075b194b95398534392b4314231b860b5602150712031209286b375b1759175b075b1a4a1b3978380739563b0639853875386538253215343926352605275325032b4314231 box30493_15_gram122_run0_eq (run_from_eq row30493Orientation.signs 32 15 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4a184a1b3b953849243924382b431423184bab4a8b1759175b1a4a184a1b3817384924392b43174314231b8607120312084baa3b89286b375b175b075b194b953 box30493_15_gram122_run32_eq (box30493_15_gram122_run64_eq))

def box30493_15_gram122 : Tree 12 := .close 79 0xb953b5439543439243b15471b941b341423174b8b4a871b591b4b8a4b1a4a184a1b3b953849243924382b431423184bab4a8b1759175b1a4a184a1b3817384924392b43174314231b8607120312084baa3b89286b375b175b075b194b95398534392b4314231b860b5602150712031209286b375b1759175b075b1a4a1b3978380739563b0639853875386538253215343926352605275325032b4314231
private theorem box30493_15_gram122_checked : box30493_15_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram122_run (by decide +kernel)

def box30493_15_gram120 : Tree 12 := .split 41 0x43924231439242314392423143924231439242314392423143924231b175439171203120a3b892869175b8539853b86021507120b375b0759783807395638753865382536352605298329532753270325032 3 5 (-83261172394555) box30493_15_gram121 box30493_15_gram122
private theorem box30493_15_gram120_checked : box30493_15_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram120_run box30493_15_gram120_left_eq box30493_15_gram120_right_eq box30493_15_gram121_checked box30493_15_gram122_checked

def box30493_15_gram116 : Tree 12 := .split 6 0x421040312150312021535032 2 3 (79334421809304) box30493_15_gram117 box30493_15_gram120
private theorem box30493_15_gram116_checked : box30493_15_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram116_run box30493_15_gram116_left_eq box30493_15_gram116_right_eq box30493_15_gram117_checked box30493_15_gram120_checked

private def box30493_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram115_right.bind (run row30493Orientation.signs 7 0x7120421040312150312021535032))).map Grid.toRows)
private def box30493_15_gram123_run0 : Option (Grid 12) := box30493_15_gram123_run0Rows.map Grid.ofRows
private theorem box30493_15_gram123_run0_eq : (box30493_15_gram115_right.bind (run row30493Orientation.signs 7 0x7120421040312150312021535032)) = box30493_15_gram123_run0 := by decide +kernel

private theorem box30493_15_gram123_run : box30493_15_gram115_right.bind (run row30493Orientation.signs 7 0x7120421040312150312021535032) = box30493_15_gram123_run0 :=
  box30493_15_gram123_run0_eq

private def box30493_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram123_run0 0 0 2 3 (79334421809304) false).map Grid.toRows)
private def box30493_15_gram123_left : Option (Grid 12) := box30493_15_gram123_leftRows.map Grid.ofRows
private theorem box30493_15_gram123_left_eq : splitChild? row30493Orientation.signs box30493_15_gram123_run0 0 0 2 3 (79334421809304) false = box30493_15_gram123_left := by decide +kernel

private def box30493_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram123_run0 0 0 2 3 (79334421809304) true).map Grid.toRows)
private def box30493_15_gram123_right : Option (Grid 12) := box30493_15_gram123_rightRows.map Grid.ofRows
private theorem box30493_15_gram123_right_eq : splitChild? row30493Orientation.signs box30493_15_gram123_run0 0 0 2 3 (79334421809304) true = box30493_15_gram123_right := by decide +kernel

private def box30493_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram123_left.bind (run row30493Orientation.signs 32 0x84bab19443924382b431423184bab19443924382b431423184bab19443924382b431423184bab1944392b431423192b6b194b9534392b4314231b375b175b194b5634392b431423192b6b896b953b85343924231b375b1759175b563439242317120312092b6b375b563b95398534391b56031602150b37591756175b075978376839563b26387538653825363526052753270325032))).map Grid.toRows)
private def box30493_15_gram124_run0 : Option (Grid 12) := box30493_15_gram124_run0Rows.map Grid.ofRows
private theorem box30493_15_gram124_run0_eq : (box30493_15_gram123_left.bind (run row30493Orientation.signs 32 0x84bab19443924382b431423184bab19443924382b431423184bab19443924382b431423184bab1944392b431423192b6b194b9534392b4314231b375b175b194b5634392b431423192b6b896b953b85343924231b375b1759175b563439242317120312092b6b375b563b95398534391b56031602150b37591756175b075978376839563b26387538653825363526052753270325032)) = box30493_15_gram124_run0 := by decide +kernel

private def box30493_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram124_run0.bind (run row30493Orientation.signs 32 0x84bab19443924382b431423184bab19443924382b431423184bab19443924382b431423184bab1944392b431423192b6b194b9534392b4314231b375b175b194b5634392b431423192b6b896b953b85343924231b375))).map Grid.toRows)
private def box30493_15_gram124_run32 : Option (Grid 12) := box30493_15_gram124_run32Rows.map Grid.ofRows
private theorem box30493_15_gram124_run32_eq : (box30493_15_gram124_run0.bind (run row30493Orientation.signs 32 0x84bab19443924382b431423184bab19443924382b431423184bab19443924382b431423184bab1944392b431423192b6b194b9534392b4314231b375b175b194b5634392b431423192b6b896b953b85343924231b375)) = box30493_15_gram124_run32 := by decide +kernel

private def box30493_15_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram124_run32.bind (run row30493Orientation.signs 11 0x84bab19443924382b431423184bab19443924382b431))).map Grid.toRows)
private def box30493_15_gram124_run64 : Option (Grid 12) := box30493_15_gram124_run64Rows.map Grid.ofRows
private theorem box30493_15_gram124_run64_eq : (box30493_15_gram124_run32.bind (run row30493Orientation.signs 11 0x84bab19443924382b431423184bab19443924382b431)) = box30493_15_gram124_run64 := by decide +kernel

private theorem box30493_15_gram124_run : box30493_15_gram123_left.bind (run row30493Orientation.signs 75 0x84bab19443924382b431423184bab19443924382b431423184bab19443924382b431423184bab1944392b431423192b6b194b9534392b4314231b375b175b194b5634392b431423192b6b896b953b85343924231b375b1759175b563439242317120312092b6b375b563b95398534391b56031602150b37591756175b075978376839563b26387538653825363526052753270325032) = box30493_15_gram124_run64 :=
  run_from_eq row30493Orientation.signs 32 43 0x84bab19443924382b431423184bab19443924382b431423184bab19443924382b431423184bab1944392b431423192b6b194b9534392b4314231b375b175b194b5634392b431423192b6b896b953b85343924231b375b1759175b563439242317120312092b6b375b563b95398534391b56031602150b37591756175b075978376839563b26387538653825363526052753270325032 box30493_15_gram124_run0_eq (run_from_eq row30493Orientation.signs 32 11 0x84bab19443924382b431423184bab19443924382b431423184bab19443924382b431423184bab1944392b431423192b6b194b9534392b4314231b375b175b194b5634392b431423192b6b896b953b85343924231b375 box30493_15_gram124_run32_eq (box30493_15_gram124_run64_eq))

private def box30493_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram124_run64 0 0 3 5 (-77641719716560) false).map Grid.toRows)
private def box30493_15_gram124_left : Option (Grid 12) := box30493_15_gram124_leftRows.map Grid.ofRows
private theorem box30493_15_gram124_left_eq : splitChild? row30493Orientation.signs box30493_15_gram124_run64 0 0 3 5 (-77641719716560) false = box30493_15_gram124_left := by decide +kernel

private def box30493_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram124_run64 0 0 3 5 (-77641719716560) true).map Grid.toRows)
private def box30493_15_gram124_right : Option (Grid 12) := box30493_15_gram124_rightRows.map Grid.ofRows
private theorem box30493_15_gram124_right_eq : splitChild? row30493Orientation.signs box30493_15_gram124_run64 0 0 3 5 (-77641719716560) true = box30493_15_gram124_right := by decide +kernel

private def box30493_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram124_left.bind (run row30493Orientation.signs 32 0x8294928442b398538492439243824231215084bab4a8b8969286b276b37531757683b5639563b953b853985387538653765382538492439243826352953275325032b4314231))).map Grid.toRows)
private def box30493_15_gram125_run0 : Option (Grid 12) := box30493_15_gram125_run0Rows.map Grid.ofRows
private theorem box30493_15_gram125_run0_eq : (box30493_15_gram124_left.bind (run row30493Orientation.signs 32 0x8294928442b398538492439243824231215084bab4a8b8969286b276b37531757683b5639563b953b853985387538653765382538492439243826352953275325032b4314231)) = box30493_15_gram125_run0 := by decide +kernel

private def box30493_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram125_run0.bind (run row30493Orientation.signs 3 0x8294928442b3))).map Grid.toRows)
private def box30493_15_gram125_run32 : Option (Grid 12) := box30493_15_gram125_run32Rows.map Grid.ofRows
private theorem box30493_15_gram125_run32_eq : (box30493_15_gram125_run0.bind (run row30493Orientation.signs 3 0x8294928442b3)) = box30493_15_gram125_run32 := by decide +kernel

private theorem box30493_15_gram125_run : box30493_15_gram124_left.bind (run row30493Orientation.signs 35 0x8294928442b398538492439243824231215084bab4a8b8969286b276b37531757683b5639563b953b853985387538653765382538492439243826352953275325032b4314231) = box30493_15_gram125_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x8294928442b398538492439243824231215084bab4a8b8969286b276b37531757683b5639563b953b853985387538653765382538492439243826352953275325032b4314231 box30493_15_gram125_run0_eq (box30493_15_gram125_run32_eq)

def box30493_15_gram125 : Tree 12 := .close 35 0x8294928442b398538492439243824231215084bab4a8b8969286b276b37531757683b5639563b953b853985387538653765382538492439243826352953275325032b4314231
private theorem box30493_15_gram125_checked : box30493_15_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram124_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram125_run (by decide +kernel)

private def box30493_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram124_right.bind (run row30493Orientation.signs 32 0x918491749783748381738492984274b1b43142317120312084ba42b8b4a874a892b6b8a4b194b953b853985384924392b4314231215084bab4a892b6b896b975b375b1759175b194b5639563b953b853985397538753865382538492635275325032))).map Grid.toRows)
private def box30493_15_gram126_run0 : Option (Grid 12) := box30493_15_gram126_run0Rows.map Grid.ofRows
private theorem box30493_15_gram126_run0_eq : (box30493_15_gram124_right.bind (run row30493Orientation.signs 32 0x918491749783748381738492984274b1b43142317120312084ba42b8b4a874a892b6b8a4b194b953b853985384924392b4314231215084bab4a892b6b896b975b375b1759175b194b5639563b953b853985397538753865382538492635275325032)) = box30493_15_gram126_run0 := by decide +kernel

private def box30493_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram126_run0.bind (run row30493Orientation.signs 17 0x918491749783748381738492984274b1b43142317120312084ba42b8b4a874a892b6))).map Grid.toRows)
private def box30493_15_gram126_run32 : Option (Grid 12) := box30493_15_gram126_run32Rows.map Grid.ofRows
private theorem box30493_15_gram126_run32_eq : (box30493_15_gram126_run0.bind (run row30493Orientation.signs 17 0x918491749783748381738492984274b1b43142317120312084ba42b8b4a874a892b6)) = box30493_15_gram126_run32 := by decide +kernel

private theorem box30493_15_gram126_run : box30493_15_gram124_right.bind (run row30493Orientation.signs 49 0x918491749783748381738492984274b1b43142317120312084ba42b8b4a874a892b6b8a4b194b953b853985384924392b4314231215084bab4a892b6b896b975b375b1759175b194b5639563b953b853985397538753865382538492635275325032) = box30493_15_gram126_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x918491749783748381738492984274b1b43142317120312084ba42b8b4a874a892b6b8a4b194b953b853985384924392b4314231215084bab4a892b6b896b975b375b1759175b194b5639563b953b853985397538753865382538492635275325032 box30493_15_gram126_run0_eq (box30493_15_gram126_run32_eq)

def box30493_15_gram126 : Tree 12 := .close 49 0x918491749783748381738492984274b1b43142317120312084ba42b8b4a874a892b6b8a4b194b953b853985384924392b4314231215084bab4a892b6b896b975b375b1759175b194b5639563b953b853985397538753865382538492635275325032
private theorem box30493_15_gram126_checked : box30493_15_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram124_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram126_run (by decide +kernel)

def box30493_15_gram124 : Tree 12 := .split 75 0x84bab19443924382b431423184bab19443924382b431423184bab19443924382b431423184bab1944392b431423192b6b194b9534392b4314231b375b175b194b5634392b431423192b6b896b953b85343924231b375b1759175b563439242317120312092b6b375b563b95398534391b56031602150b37591756175b075978376839563b26387538653825363526052753270325032 3 5 (-77641719716560) box30493_15_gram125 box30493_15_gram126
private theorem box30493_15_gram124_checked : box30493_15_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram124_run box30493_15_gram124_left_eq box30493_15_gram124_right_eq box30493_15_gram125_checked box30493_15_gram126_checked

private def box30493_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram123_right.bind (run row30493Orientation.signs 32 0xb1944392b4314231b1944392b4314231b194439242314392b43142314392423192b6b9534392423192b6b375b1759175b563b953439171203120b3759175b56321507120b37597839563b2638753635298329532753270325032))).map Grid.toRows)
private def box30493_15_gram127_run0 : Option (Grid 12) := box30493_15_gram127_run0Rows.map Grid.ofRows
private theorem box30493_15_gram127_run0_eq : (box30493_15_gram123_right.bind (run row30493Orientation.signs 32 0xb1944392b4314231b1944392b4314231b194439242314392b43142314392423192b6b9534392423192b6b375b1759175b563b953439171203120b3759175b56321507120b37597839563b2638753635298329532753270325032)) = box30493_15_gram127_run0 := by decide +kernel

private def box30493_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram127_run0.bind (run row30493Orientation.signs 13 0xb1944392b4314231b1944392b4314231b194439242314392b431))).map Grid.toRows)
private def box30493_15_gram127_run32 : Option (Grid 12) := box30493_15_gram127_run32Rows.map Grid.ofRows
private theorem box30493_15_gram127_run32_eq : (box30493_15_gram127_run0.bind (run row30493Orientation.signs 13 0xb1944392b4314231b1944392b4314231b194439242314392b431)) = box30493_15_gram127_run32 := by decide +kernel

private theorem box30493_15_gram127_run : box30493_15_gram123_right.bind (run row30493Orientation.signs 45 0xb1944392b4314231b1944392b4314231b194439242314392b43142314392423192b6b9534392423192b6b375b1759175b563b953439171203120b3759175b56321507120b37597839563b2638753635298329532753270325032) = box30493_15_gram127_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0xb1944392b4314231b1944392b4314231b194439242314392b43142314392423192b6b9534392423192b6b375b1759175b563b953439171203120b3759175b56321507120b37597839563b2638753635298329532753270325032 box30493_15_gram127_run0_eq (box30493_15_gram127_run32_eq)

private def box30493_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram127_run32 0 0 3 5 (-77641719716560) false).map Grid.toRows)
private def box30493_15_gram127_left : Option (Grid 12) := box30493_15_gram127_leftRows.map Grid.ofRows
private theorem box30493_15_gram127_left_eq : splitChild? row30493Orientation.signs box30493_15_gram127_run32 0 0 3 5 (-77641719716560) false = box30493_15_gram127_left := by decide +kernel

private def box30493_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram127_run32 0 0 3 5 (-77641719716560) true).map Grid.toRows)
private def box30493_15_gram127_right : Option (Grid 12) := box30493_15_gram127_rightRows.map Grid.ofRows
private theorem box30493_15_gram127_right_eq : splitChild? row30493Orientation.signs box30493_15_gram127_run32 0 0 3 5 (-77641719716560) true = box30493_15_gram127_right := by decide +kernel

private def box30493_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram127_left.bind (run row30493Orientation.signs 32 0xb953b5439543439243b15471b941b341423174baa7b8b4a871b5b375b175917591b4b8a4b1a4a184a1b38173b563b953b85384924392b43142317120312084baa3b8b4a8b8969286b375b175b194b563b953b8539853849243924382b431423121507120312084ba9286b375b1759175b1949783b5639563b953b8539853875386538253215343926352953275325032b4314231))).map Grid.toRows)
private def box30493_15_gram128_run0 : Option (Grid 12) := box30493_15_gram128_run0Rows.map Grid.ofRows
private theorem box30493_15_gram128_run0_eq : (box30493_15_gram127_left.bind (run row30493Orientation.signs 32 0xb953b5439543439243b15471b941b341423174baa7b8b4a871b5b375b175917591b4b8a4b1a4a184a1b38173b563b953b85384924392b43142317120312084baa3b8b4a8b8969286b375b175b194b563b953b8539853849243924382b431423121507120312084ba9286b375b1759175b1949783b5639563b953b8539853875386538253215343926352953275325032b4314231)) = box30493_15_gram128_run0 := by decide +kernel

private def box30493_15_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram128_run0.bind (run row30493Orientation.signs 32 0xb953b5439543439243b15471b941b341423174baa7b8b4a871b5b375b175917591b4b8a4b1a4a184a1b38173b563b953b85384924392b43142317120312084baa3b8b4a8b8969286b375b175b194b563b953b853))).map Grid.toRows)
private def box30493_15_gram128_run32 : Option (Grid 12) := box30493_15_gram128_run32Rows.map Grid.ofRows
private theorem box30493_15_gram128_run32_eq : (box30493_15_gram128_run0.bind (run row30493Orientation.signs 32 0xb953b5439543439243b15471b941b341423174baa7b8b4a871b5b375b175917591b4b8a4b1a4a184a1b38173b563b953b85384924392b43142317120312084baa3b8b4a8b8969286b375b175b194b563b953b853)) = box30493_15_gram128_run32 := by decide +kernel

private def box30493_15_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram128_run32.bind (run row30493Orientation.signs 10 0xb953b5439543439243b15471b941b341423174ba))).map Grid.toRows)
private def box30493_15_gram128_run64 : Option (Grid 12) := box30493_15_gram128_run64Rows.map Grid.ofRows
private theorem box30493_15_gram128_run64_eq : (box30493_15_gram128_run32.bind (run row30493Orientation.signs 10 0xb953b5439543439243b15471b941b341423174ba)) = box30493_15_gram128_run64 := by decide +kernel

private theorem box30493_15_gram128_run : box30493_15_gram127_left.bind (run row30493Orientation.signs 74 0xb953b5439543439243b15471b941b341423174baa7b8b4a871b5b375b175917591b4b8a4b1a4a184a1b38173b563b953b85384924392b43142317120312084baa3b8b4a8b8969286b375b175b194b563b953b8539853849243924382b431423121507120312084ba9286b375b1759175b1949783b5639563b953b8539853875386538253215343926352953275325032b4314231) = box30493_15_gram128_run64 :=
  run_from_eq row30493Orientation.signs 32 42 0xb953b5439543439243b15471b941b341423174baa7b8b4a871b5b375b175917591b4b8a4b1a4a184a1b38173b563b953b85384924392b43142317120312084baa3b8b4a8b8969286b375b175b194b563b953b8539853849243924382b431423121507120312084ba9286b375b1759175b1949783b5639563b953b8539853875386538253215343926352953275325032b4314231 box30493_15_gram128_run0_eq (run_from_eq row30493Orientation.signs 32 10 0xb953b5439543439243b15471b941b341423174baa7b8b4a871b5b375b175917591b4b8a4b1a4a184a1b38173b563b953b85384924392b43142317120312084baa3b8b4a8b8969286b375b175b194b563b953b853 box30493_15_gram128_run32_eq (box30493_15_gram128_run64_eq))

def box30493_15_gram128 : Tree 12 := .close 74 0xb953b5439543439243b15471b941b341423174baa7b8b4a871b5b375b175917591b4b8a4b1a4a184a1b38173b563b953b85384924392b43142317120312084baa3b8b4a8b8969286b375b175b194b563b953b8539853849243924382b431423121507120312084ba9286b375b1759175b1949783b5639563b953b8539853875386538253215343926352953275325032b4314231
private theorem box30493_15_gram128_checked : box30493_15_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram128_run (by decide +kernel)

private def box30493_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram127_right.bind (run row30493Orientation.signs 32 0xb194b941b431b4a8b1759175b8a4b194b953b8538492b43142317120312084ba9286b375b1759175b194b563b953b853985397534392b43142312150712031209286b3759175b56395639853865382532153635275325032))).map Grid.toRows)
private def box30493_15_gram129_run0 : Option (Grid 12) := box30493_15_gram129_run0Rows.map Grid.ofRows
private theorem box30493_15_gram129_run0_eq : (box30493_15_gram127_right.bind (run row30493Orientation.signs 32 0xb194b941b431b4a8b1759175b8a4b194b953b8538492b43142317120312084ba9286b375b1759175b194b563b953b853985397534392b43142312150712031209286b3759175b56395639853865382532153635275325032)) = box30493_15_gram129_run0 := by decide +kernel

private def box30493_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram129_run0.bind (run row30493Orientation.signs 12 0xb194b941b431b4a8b1759175b8a4b194b953b8538492b431))).map Grid.toRows)
private def box30493_15_gram129_run32 : Option (Grid 12) := box30493_15_gram129_run32Rows.map Grid.ofRows
private theorem box30493_15_gram129_run32_eq : (box30493_15_gram129_run0.bind (run row30493Orientation.signs 12 0xb194b941b431b4a8b1759175b8a4b194b953b8538492b431)) = box30493_15_gram129_run32 := by decide +kernel

private theorem box30493_15_gram129_run : box30493_15_gram127_right.bind (run row30493Orientation.signs 44 0xb194b941b431b4a8b1759175b8a4b194b953b8538492b43142317120312084ba9286b375b1759175b194b563b953b853985397534392b43142312150712031209286b3759175b56395639853865382532153635275325032) = box30493_15_gram129_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xb194b941b431b4a8b1759175b8a4b194b953b8538492b43142317120312084ba9286b375b1759175b194b563b953b853985397534392b43142312150712031209286b3759175b56395639853865382532153635275325032 box30493_15_gram129_run0_eq (box30493_15_gram129_run32_eq)

def box30493_15_gram129 : Tree 12 := .close 44 0xb194b941b431b4a8b1759175b8a4b194b953b8538492b43142317120312084ba9286b375b1759175b194b563b953b853985397534392b43142312150712031209286b3759175b56395639853865382532153635275325032
private theorem box30493_15_gram129_checked : box30493_15_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram129_run (by decide +kernel)

def box30493_15_gram127 : Tree 12 := .split 45 0xb1944392b4314231b1944392b4314231b194439242314392b43142314392423192b6b9534392423192b6b375b1759175b563b953439171203120b3759175b56321507120b37597839563b2638753635298329532753270325032 3 5 (-77641719716560) box30493_15_gram128 box30493_15_gram129
private theorem box30493_15_gram127_checked : box30493_15_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram123_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram127_run box30493_15_gram127_left_eq box30493_15_gram127_right_eq box30493_15_gram128_checked box30493_15_gram129_checked

def box30493_15_gram123 : Tree 12 := .split 7 0x7120421040312150312021535032 2 3 (79334421809304) box30493_15_gram124 box30493_15_gram127
private theorem box30493_15_gram123_checked : box30493_15_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram123_run box30493_15_gram123_left_eq box30493_15_gram123_right_eq box30493_15_gram124_checked box30493_15_gram127_checked

def box30493_15_gram115 : Tree 12 := .split 2 0x98329532 3 5 (-80451446055557) box30493_15_gram116 box30493_15_gram123
private theorem box30493_15_gram115_checked : box30493_15_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram113_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram115_run box30493_15_gram115_left_eq box30493_15_gram115_right_eq box30493_15_gram116_checked box30493_15_gram123_checked

def box30493_15_gram113 : Tree 12 := .split 0 0x0 2 3 (74838235458786) box30493_15_gram114 box30493_15_gram115
theorem box30493_15_gram113_checked : box30493_15_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram113_run box30493_15_gram113_left_eq box30493_15_gram113_right_eq box30493_15_gram114_checked box30493_15_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
