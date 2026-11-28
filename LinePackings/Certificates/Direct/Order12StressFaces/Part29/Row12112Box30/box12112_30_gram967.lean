module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_30_gram967_run : box12112_30_gram966_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram966_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram966_left

private def box12112_30_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram966_left 0 0 3 6 (45271753705121) false).map Grid.toRows)
private def box12112_30_gram967_left : Option (Grid 12) := box12112_30_gram967_leftRows.map Grid.ofRows
private theorem box12112_30_gram967_left_eq : splitChild? row12112Orientation.signs box12112_30_gram966_left 0 0 3 6 (45271753705121) false = box12112_30_gram967_left := by decide +kernel

private def box12112_30_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram966_left 0 0 3 6 (45271753705121) true).map Grid.toRows)
private def box12112_30_gram967_right : Option (Grid 12) := box12112_30_gram967_rightRows.map Grid.ofRows
private theorem box12112_30_gram967_right_eq : splitChild? row12112Orientation.signs box12112_30_gram966_left 0 0 3 6 (45271753705121) true = box12112_30_gram967_right := by decide +kernel

private def box12112_30_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram967_left.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_30_gram968_run0 : Option (Grid 12) := box12112_30_gram968_run0Rows.map Grid.ofRows
private theorem box12112_30_gram968_run0_eq : (box12112_30_gram967_left.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_30_gram968_run0 := by decide +kernel

private theorem box12112_30_gram968_run : box12112_30_gram967_left.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_30_gram968_run0 :=
  box12112_30_gram968_run0_eq

private def box12112_30_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram968_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram968_left : Option (Grid 12) := box12112_30_gram968_leftRows.map Grid.ofRows
private theorem box12112_30_gram968_left_eq : splitChild? row12112Orientation.signs box12112_30_gram968_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram968_left := by decide +kernel

private def box12112_30_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram968_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram968_right : Option (Grid 12) := box12112_30_gram968_rightRows.map Grid.ofRows
private theorem box12112_30_gram968_right_eq : splitChild? row12112Orientation.signs box12112_30_gram968_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram968_right := by decide +kernel

private theorem box12112_30_gram969_run : box12112_30_gram968_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram968_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram968_left

private def box12112_30_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram968_left 0 0 2 3 (45661447295676) false).map Grid.toRows)
private def box12112_30_gram969_left : Option (Grid 12) := box12112_30_gram969_leftRows.map Grid.ofRows
private theorem box12112_30_gram969_left_eq : splitChild? row12112Orientation.signs box12112_30_gram968_left 0 0 2 3 (45661447295676) false = box12112_30_gram969_left := by decide +kernel

private def box12112_30_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram968_left 0 0 2 3 (45661447295676) true).map Grid.toRows)
private def box12112_30_gram969_right : Option (Grid 12) := box12112_30_gram969_rightRows.map Grid.ofRows
private theorem box12112_30_gram969_right_eq : splitChild? row12112Orientation.signs box12112_30_gram968_left 0 0 2 3 (45661447295676) true = box12112_30_gram969_right := by decide +kernel

private def box12112_30_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram969_left.bind (run row12112Orientation.signs 3 0x826363828632))).map Grid.toRows)
private def box12112_30_gram970_run0 : Option (Grid 12) := box12112_30_gram970_run0Rows.map Grid.ofRows
private theorem box12112_30_gram970_run0_eq : (box12112_30_gram969_left.bind (run row12112Orientation.signs 3 0x826363828632)) = box12112_30_gram970_run0 := by decide +kernel

private theorem box12112_30_gram970_run : box12112_30_gram969_left.bind (run row12112Orientation.signs 3 0x826363828632) = box12112_30_gram970_run0 :=
  box12112_30_gram970_run0_eq

def box12112_30_gram970 : Tree 12 := .close 3 0x826363828632
private theorem box12112_30_gram970_checked : box12112_30_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram969_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram970_run (by decide +kernel)

private def box12112_30_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram969_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132513243214310b38742965386a28564816451403164804310a8b5b873b563b83240814031b3878465a265b873b26343b2b372b83265324251549695865386b263b3726532b263b37281325132538692867283b26372638163b16251628632613260322130))).map Grid.toRows)
private def box12112_30_gram971_run0 : Option (Grid 12) := box12112_30_gram971_run0Rows.map Grid.ofRows
private theorem box12112_30_gram971_run0_eq : (box12112_30_gram969_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132513243214310b38742965386a28564816451403164804310a8b5b873b563b83240814031b3878465a265b873b26343b2b372b83265324251549695865386b263b3726532b263b37281325132538692867283b26372638163b16251628632613260322130)) = box12112_30_gram971_run0 := by decide +kernel

private def box12112_30_gram971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram971_run0.bind (run row12112Orientation.signs 22 0xb1a4a152b432b132513243214310b38742965386a28564816451403164804310a8b5b873b563b83240814031))).map Grid.toRows)
private def box12112_30_gram971_run32 : Option (Grid 12) := box12112_30_gram971_run32Rows.map Grid.ofRows
private theorem box12112_30_gram971_run32_eq : (box12112_30_gram971_run0.bind (run row12112Orientation.signs 22 0xb1a4a152b432b132513243214310b38742965386a28564816451403164804310a8b5b873b563b83240814031)) = box12112_30_gram971_run32 := by decide +kernel

private theorem box12112_30_gram971_run : box12112_30_gram969_right.bind (run row12112Orientation.signs 54 0xb1a4a152b432b132513243214310b38742965386a28564816451403164804310a8b5b873b563b83240814031b3878465a265b873b26343b2b372b83265324251549695865386b263b3726532b263b37281325132538692867283b26372638163b16251628632613260322130) = box12112_30_gram971_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a4a152b432b132513243214310b38742965386a28564816451403164804310a8b5b873b563b83240814031b3878465a265b873b26343b2b372b83265324251549695865386b263b3726532b263b37281325132538692867283b26372638163b16251628632613260322130 box12112_30_gram971_run0_eq (box12112_30_gram971_run32_eq)

def box12112_30_gram971 : Tree 12 := .close 54 0xb1a4a152b432b132513243214310b38742965386a28564816451403164804310a8b5b873b563b83240814031b3878465a265b873b26343b2b372b83265324251549695865386b263b3726532b263b37281325132538692867283b26372638163b16251628632613260322130
private theorem box12112_30_gram971_checked : box12112_30_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram969_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram971_run (by decide +kernel)

def box12112_30_gram969 : Tree 12 := .split 0 0x0 2 3 (45661447295676) box12112_30_gram970 box12112_30_gram971
private theorem box12112_30_gram969_checked : box12112_30_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram968_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram969_run box12112_30_gram969_left_eq box12112_30_gram969_right_eq box12112_30_gram970_checked box12112_30_gram971_checked

private def box12112_30_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram968_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_30_gram972_run0 : Option (Grid 12) := box12112_30_gram972_run0Rows.map Grid.ofRows
private theorem box12112_30_gram972_run0_eq : (box12112_30_gram968_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_30_gram972_run0 := by decide +kernel

private theorem box12112_30_gram972_run : box12112_30_gram968_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_30_gram972_run0 :=
  box12112_30_gram972_run0_eq

def box12112_30_gram972 : Tree 12 := .close 1 0x8632
private theorem box12112_30_gram972_checked : box12112_30_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram968_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram972_run (by decide +kernel)

def box12112_30_gram968 : Tree 12 := .split 3 0x768386526532 2 8 (-97240534856991) box12112_30_gram969 box12112_30_gram972
private theorem box12112_30_gram968_checked : box12112_30_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram967_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram968_run box12112_30_gram968_left_eq box12112_30_gram968_right_eq box12112_30_gram969_checked box12112_30_gram972_checked

private def box12112_30_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram967_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532))).map Grid.toRows)
private def box12112_30_gram973_run0 : Option (Grid 12) := box12112_30_gram973_run0Rows.map Grid.ofRows
private theorem box12112_30_gram973_run0_eq : (box12112_30_gram967_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532)) = box12112_30_gram973_run0 := by decide +kernel

private theorem box12112_30_gram973_run : box12112_30_gram967_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532) = box12112_30_gram973_run0 :=
  box12112_30_gram973_run0_eq

private def box12112_30_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram973_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram973_left : Option (Grid 12) := box12112_30_gram973_leftRows.map Grid.ofRows
private theorem box12112_30_gram973_left_eq : splitChild? row12112Orientation.signs box12112_30_gram973_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram973_left := by decide +kernel

private def box12112_30_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram973_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram973_right : Option (Grid 12) := box12112_30_gram973_rightRows.map Grid.ofRows
private theorem box12112_30_gram973_right_eq : splitChild? row12112Orientation.signs box12112_30_gram973_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram973_right := by decide +kernel

private def box12112_30_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram973_left.bind (run row12112Orientation.signs 27 0xb1949183b9638163936291628632b13261322130b387b9869386928632866382863286b3b832b863b263b372b130b263b063b3727283))).map Grid.toRows)
private def box12112_30_gram974_run0 : Option (Grid 12) := box12112_30_gram974_run0Rows.map Grid.ofRows
private theorem box12112_30_gram974_run0_eq : (box12112_30_gram973_left.bind (run row12112Orientation.signs 27 0xb1949183b9638163936291628632b13261322130b387b9869386928632866382863286b3b832b863b263b372b130b263b063b3727283)) = box12112_30_gram974_run0 := by decide +kernel

private theorem box12112_30_gram974_run : box12112_30_gram973_left.bind (run row12112Orientation.signs 27 0xb1949183b9638163936291628632b13261322130b387b9869386928632866382863286b3b832b863b263b372b130b263b063b3727283) = box12112_30_gram974_run0 :=
  box12112_30_gram974_run0_eq

def box12112_30_gram974 : Tree 12 := .close 27 0xb1949183b9638163936291628632b13261322130b387b9869386928632866382863286b3b832b863b263b372b130b263b063b3727283
private theorem box12112_30_gram974_checked : box12112_30_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram973_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram974_run (by decide +kernel)

private def box12112_30_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram973_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_30_gram975_run0 : Option (Grid 12) := box12112_30_gram975_run0Rows.map Grid.ofRows
private theorem box12112_30_gram975_run0_eq : (box12112_30_gram973_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_30_gram975_run0 := by decide +kernel

private theorem box12112_30_gram975_run : box12112_30_gram973_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_30_gram975_run0 :=
  box12112_30_gram975_run0_eq

def box12112_30_gram975 : Tree 12 := .close 2 0x86528632
private theorem box12112_30_gram975_checked : box12112_30_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram973_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram975_run (by decide +kernel)

def box12112_30_gram973 : Tree 12 := .split 6 0x7285756372637683b2636532 2 8 (-97240534856991) box12112_30_gram974 box12112_30_gram975
private theorem box12112_30_gram973_checked : box12112_30_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram967_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram973_run box12112_30_gram973_left_eq box12112_30_gram973_right_eq box12112_30_gram974_checked box12112_30_gram975_checked

def box12112_30_gram967 : Tree 12 := .split 0 0x0 3 6 (45271753705121) box12112_30_gram968 box12112_30_gram973
theorem box12112_30_gram967_checked : box12112_30_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram966_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram967_run box12112_30_gram967_left_eq box12112_30_gram967_right_eq box12112_30_gram968_checked box12112_30_gram973_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
