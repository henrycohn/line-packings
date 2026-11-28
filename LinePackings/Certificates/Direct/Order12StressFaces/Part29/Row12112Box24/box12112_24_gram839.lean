module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram809_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032))).map Grid.toRows)
private def box12112_24_gram839_run0 : Option (Grid 12) := box12112_24_gram839_run0Rows.map Grid.ofRows
private theorem box12112_24_gram839_run0_eq : (box12112_24_gram809_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032)) = box12112_24_gram839_run0 := by decide +kernel

private theorem box12112_24_gram839_run : box12112_24_gram809_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032) = box12112_24_gram839_run0 :=
  box12112_24_gram839_run0_eq

private def box12112_24_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram839_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram839_left : Option (Grid 12) := box12112_24_gram839_leftRows.map Grid.ofRows
private theorem box12112_24_gram839_left_eq : splitChild? row12112Orientation.signs box12112_24_gram839_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram839_left := by decide +kernel

private def box12112_24_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram839_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram839_right : Option (Grid 12) := box12112_24_gram839_rightRows.map Grid.ofRows
private theorem box12112_24_gram839_right_eq : splitChild? row12112Orientation.signs box12112_24_gram839_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram839_right := by decide +kernel

private def box12112_24_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram839_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b372b36275217285b263b3727521a285728572837183b26381528132))).map Grid.toRows)
private def box12112_24_gram840_run0 : Option (Grid 12) := box12112_24_gram840_run0Rows.map Grid.ofRows
private theorem box12112_24_gram840_run0_eq : (box12112_24_gram839_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b372b36275217285b263b3727521a285728572837183b26381528132)) = box12112_24_gram840_run0 := by decide +kernel

private def box12112_24_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram840_run0.bind (run row12112Orientation.signs 4 0xb263b372b362b263))).map Grid.toRows)
private def box12112_24_gram840_run32 : Option (Grid 12) := box12112_24_gram840_run32Rows.map Grid.ofRows
private theorem box12112_24_gram840_run32_eq : (box12112_24_gram840_run0.bind (run row12112Orientation.signs 4 0xb263b372b362b263)) = box12112_24_gram840_run32 := by decide +kernel

private theorem box12112_24_gram840_run : box12112_24_gram839_left.bind (run row12112Orientation.signs 36 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b372b36275217285b263b3727521a285728572837183b26381528132) = box12112_24_gram840_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b372b36275217285b263b3727521a285728572837183b26381528132 box12112_24_gram840_run0_eq (box12112_24_gram840_run32_eq)

private def box12112_24_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram840_run32 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram840_left : Option (Grid 12) := box12112_24_gram840_leftRows.map Grid.ofRows
private theorem box12112_24_gram840_left_eq : splitChild? row12112Orientation.signs box12112_24_gram840_run32 0 0 2 3 (64986229860836) false = box12112_24_gram840_left := by decide +kernel

private def box12112_24_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram840_run32 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram840_right : Option (Grid 12) := box12112_24_gram840_rightRows.map Grid.ofRows
private theorem box12112_24_gram840_right_eq : splitChild? row12112Orientation.signs box12112_24_gram840_run32 0 0 2 3 (64986229860836) true = box12112_24_gram840_right := by decide +kernel

private def box12112_24_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram840_left.bind (run row12112Orientation.signs 32 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263a253b3729172b362a152b5326532b132713251327521a321b98053b8a2b893b6a8b57285a19472b3b583b873b263b3729172b362b532a132b0327521b980a3b8a3b7728572b3b873b263b063b372b3629062805250329271a72175217285a19472837183b2635063b372b3629162b06281527532813261325132603292712130))).map Grid.toRows)
private def box12112_24_gram841_run0 : Option (Grid 12) := box12112_24_gram841_run0Rows.map Grid.ofRows
private theorem box12112_24_gram841_run0_eq : (box12112_24_gram840_left.bind (run row12112Orientation.signs 32 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263a253b3729172b362a152b5326532b132713251327521a321b98053b8a2b893b6a8b57285a19472b3b583b873b263b3729172b362b532a132b0327521b980a3b8a3b7728572b3b873b263b063b372b3629062805250329271a72175217285a19472837183b2635063b372b3629162b06281527532813261325132603292712130)) = box12112_24_gram841_run0 := by decide +kernel

private def box12112_24_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram841_run0.bind (run row12112Orientation.signs 32 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263a253b3729172b362a152b5326532b132713251327521a321b98053b8a2b893b6a8b57285a19472b3b583b873b263b3729172b362b532a132b0327521b980a3b8))).map Grid.toRows)
private def box12112_24_gram841_run32 : Option (Grid 12) := box12112_24_gram841_run32Rows.map Grid.ofRows
private theorem box12112_24_gram841_run32_eq : (box12112_24_gram841_run0.bind (run row12112Orientation.signs 32 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263a253b3729172b362a152b5326532b132713251327521a321b98053b8a2b893b6a8b57285a19472b3b583b873b263b3729172b362b532a132b0327521b980a3b8)) = box12112_24_gram841_run32 := by decide +kernel

private def box12112_24_gram841_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram841_run32.bind (run row12112Orientation.signs 32 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263))).map Grid.toRows)
private def box12112_24_gram841_run64 : Option (Grid 12) := box12112_24_gram841_run64Rows.map Grid.ofRows
private theorem box12112_24_gram841_run64_eq : (box12112_24_gram841_run32.bind (run row12112Orientation.signs 32 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263)) = box12112_24_gram841_run64 := by decide +kernel

private def box12112_24_gram841_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram841_run64.bind (run row12112Orientation.signs 6 0xb571b541b5217521b42154ba))).map Grid.toRows)
private def box12112_24_gram841_run96 : Option (Grid 12) := box12112_24_gram841_run96Rows.map Grid.ofRows
private theorem box12112_24_gram841_run96_eq : (box12112_24_gram841_run64.bind (run row12112Orientation.signs 6 0xb571b541b5217521b42154ba)) = box12112_24_gram841_run96 := by decide +kernel

private theorem box12112_24_gram841_run : box12112_24_gram840_left.bind (run row12112Orientation.signs 102 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263a253b3729172b362a152b5326532b132713251327521a321b98053b8a2b893b6a8b57285a19472b3b583b873b263b3729172b362b532a132b0327521b980a3b8a3b7728572b3b873b263b063b372b3629062805250329271a72175217285a19472837183b2635063b372b3629162b06281527532813261325132603292712130) = box12112_24_gram841_run96 :=
  run_from_eq row12112Orientation.signs 32 70 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263a253b3729172b362a152b5326532b132713251327521a321b98053b8a2b893b6a8b57285a19472b3b583b873b263b3729172b362b532a132b0327521b980a3b8a3b7728572b3b873b263b063b372b3629062805250329271a72175217285a19472837183b2635063b372b3629162b06281527532813261325132603292712130 box12112_24_gram841_run0_eq (run_from_eq row12112Orientation.signs 32 38 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263a253b3729172b362a152b5326532b132713251327521a321b98053b8a2b893b6a8b57285a19472b3b583b873b263b3729172b362b532a132b0327521b980a3b8 box12112_24_gram841_run32_eq (run_from_eq row12112Orientation.signs 32 6 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263 box12112_24_gram841_run64_eq (box12112_24_gram841_run96_eq)))

def box12112_24_gram841 : Tree 12 := .close 102 0xb571b541b5217521b42154ba51ba42a5b1a4a194a2b37183b263b3729172a352a1528152b532b432b132713243914251a321532151baa2b893b65496a8b57285a19472b3b5839583b873b263a253b3729172b362a152b5326532b132713251327521a321b98053b8a2b893b6a8b57285a19472b3b583b873b263b3729172b362b532a132b0327521b980a3b8a3b7728572b3b873b263b063b372b3629062805250329271a72175217285a19472837183b2635063b372b3629162b06281527532813261325132603292712130
private theorem box12112_24_gram841_checked : box12112_24_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram840_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram841_run (by decide +kernel)

private def box12112_24_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram840_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram842_run0 : Option (Grid 12) := box12112_24_gram842_run0Rows.map Grid.ofRows
private theorem box12112_24_gram842_run0_eq : (box12112_24_gram840_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram842_run0 := by decide +kernel

private theorem box12112_24_gram842_run : box12112_24_gram840_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram842_run0 :=
  box12112_24_gram842_run0_eq

def box12112_24_gram842 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram842_checked : box12112_24_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram840_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram842_run (by decide +kernel)

def box12112_24_gram840 : Tree 12 := .split 36 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b372b36275217285b263b3727521a285728572837183b26381528132 2 3 (64986229860836) box12112_24_gram841 box12112_24_gram842
private theorem box12112_24_gram840_checked : box12112_24_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram839_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram840_run box12112_24_gram840_left_eq box12112_24_gram840_right_eq box12112_24_gram841_checked box12112_24_gram842_checked

private def box12112_24_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram839_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b372b2637285))).map Grid.toRows)
private def box12112_24_gram843_run0 : Option (Grid 12) := box12112_24_gram843_run0Rows.map Grid.ofRows
private theorem box12112_24_gram843_run0_eq : (box12112_24_gram839_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b372b2637285)) = box12112_24_gram843_run0 := by decide +kernel

private theorem box12112_24_gram843_run : box12112_24_gram839_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b372b2637285) = box12112_24_gram843_run0 :=
  box12112_24_gram843_run0_eq

private def box12112_24_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram843_run0 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram843_left : Option (Grid 12) := box12112_24_gram843_leftRows.map Grid.ofRows
private theorem box12112_24_gram843_left_eq : splitChild? row12112Orientation.signs box12112_24_gram843_run0 0 0 2 3 (64986229860836) false = box12112_24_gram843_left := by decide +kernel

private def box12112_24_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram843_run0 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram843_right : Option (Grid 12) := box12112_24_gram843_rightRows.map Grid.ofRows
private theorem box12112_24_gram843_right_eq : splitChild? row12112Orientation.signs box12112_24_gram843_run0 0 0 2 3 (64986229860836) true = box12112_24_gram843_right := by decide +kernel

private def box12112_24_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram843_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a25151baa2b8a8b5a194b183b8738173b263b37291728172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130))).map Grid.toRows)
private def box12112_24_gram844_run0 : Option (Grid 12) := box12112_24_gram844_run0Rows.map Grid.ofRows
private theorem box12112_24_gram844_run0_eq : (box12112_24_gram843_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a25151baa2b8a8b5a194b183b8738173b263b37291728172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130)) = box12112_24_gram844_run0 := by decide +kernel

private def box12112_24_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram844_run0.bind (run row12112Orientation.signs 6 0xb1a2a152b132a25151baa2b8))).map Grid.toRows)
private def box12112_24_gram844_run32 : Option (Grid 12) := box12112_24_gram844_run32Rows.map Grid.ofRows
private theorem box12112_24_gram844_run32_eq : (box12112_24_gram844_run0.bind (run row12112Orientation.signs 6 0xb1a2a152b132a25151baa2b8)) = box12112_24_gram844_run32 := by decide +kernel

private theorem box12112_24_gram844_run : box12112_24_gram843_left.bind (run row12112Orientation.signs 38 0xb1a2a152b132a25151baa2b8a8b5a194b183b8738173b263b37291728172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130) = box12112_24_gram844_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a2a152b132a25151baa2b8a8b5a194b183b8738173b263b37291728172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130 box12112_24_gram844_run0_eq (box12112_24_gram844_run32_eq)

def box12112_24_gram844 : Tree 12 := .close 38 0xb1a2a152b132a25151baa2b8a8b5a194b183b8738173b263b37291728172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130
private theorem box12112_24_gram844_checked : box12112_24_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram843_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram844_run (by decide +kernel)

private def box12112_24_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram843_right.bind (run row12112Orientation.signs 32 0x72b3b873b263b372b362713272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b3624391728572b3b263b372b36293629271752172b3b263b372b362b263b063b372b3627285b263b37275217183b26372634253b372b3629162b06290628152813261325132603292712130))).map Grid.toRows)
private def box12112_24_gram845_run0 : Option (Grid 12) := box12112_24_gram845_run0Rows.map Grid.ofRows
private theorem box12112_24_gram845_run0_eq : (box12112_24_gram843_right.bind (run row12112Orientation.signs 32 0x72b3b873b263b372b362713272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b3624391728572b3b263b372b36293629271752172b3b263b372b362b263b063b372b3627285b263b37275217183b26372634253b372b3629162b06290628152813261325132603292712130)) = box12112_24_gram845_run0 := by decide +kernel

private def box12112_24_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram845_run0.bind (run row12112Orientation.signs 27 0x72b3b873b263b372b362713272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b3624391728572b3b263b372))).map Grid.toRows)
private def box12112_24_gram845_run32 : Option (Grid 12) := box12112_24_gram845_run32Rows.map Grid.ofRows
private theorem box12112_24_gram845_run32_eq : (box12112_24_gram845_run0.bind (run row12112Orientation.signs 27 0x72b3b873b263b372b362713272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b3624391728572b3b263b372)) = box12112_24_gram845_run32 := by decide +kernel

private theorem box12112_24_gram845_run : box12112_24_gram843_right.bind (run row12112Orientation.signs 59 0x72b3b873b263b372b362713272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b3624391728572b3b263b372b36293629271752172b3b263b372b362b263b063b372b3627285b263b37275217183b26372634253b372b3629162b06290628152813261325132603292712130) = box12112_24_gram845_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x72b3b873b263b372b362713272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b3624391728572b3b263b372b36293629271752172b3b263b372b362b263b063b372b3627285b263b37275217183b26372634253b372b3629162b06290628152813261325132603292712130 box12112_24_gram845_run0_eq (box12112_24_gram845_run32_eq)

private def box12112_24_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram845_run32 0 0 3 6 (102012884035909) false).map Grid.toRows)
private def box12112_24_gram845_left : Option (Grid 12) := box12112_24_gram845_leftRows.map Grid.ofRows
private theorem box12112_24_gram845_left_eq : splitChild? row12112Orientation.signs box12112_24_gram845_run32 0 0 3 6 (102012884035909) false = box12112_24_gram845_left := by decide +kernel

private def box12112_24_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram845_run32 0 0 3 6 (102012884035909) true).map Grid.toRows)
private def box12112_24_gram845_right : Option (Grid 12) := box12112_24_gram845_rightRows.map Grid.ofRows
private theorem box12112_24_gram845_right_eq : splitChild? row12112Orientation.signs box12112_24_gram845_run32 0 0 3 6 (102012884035909) true = box12112_24_gram845_right := by decide +kernel

private def box12112_24_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram845_left.bind (run row12112Orientation.signs 23 0xb1a4a194a152b432b13243214210a2b8a8b542a5b873b563b263b372b36243914031a2b8a8b5b563b26393626532))).map Grid.toRows)
private def box12112_24_gram846_run0 : Option (Grid 12) := box12112_24_gram846_run0Rows.map Grid.ofRows
private theorem box12112_24_gram846_run0_eq : (box12112_24_gram845_left.bind (run row12112Orientation.signs 23 0xb1a4a194a152b432b13243214210a2b8a8b542a5b873b563b263b372b36243914031a2b8a8b5b563b26393626532)) = box12112_24_gram846_run0 := by decide +kernel

private theorem box12112_24_gram846_run : box12112_24_gram845_left.bind (run row12112Orientation.signs 23 0xb1a4a194a152b432b13243214210a2b8a8b542a5b873b563b263b372b36243914031a2b8a8b5b563b26393626532) = box12112_24_gram846_run0 :=
  box12112_24_gram846_run0_eq

def box12112_24_gram846 : Tree 12 := .close 23 0xb1a4a194a152b432b13243214210a2b8a8b542a5b873b563b263b372b36243914031a2b8a8b5b563b26393626532
private theorem box12112_24_gram846_checked : box12112_24_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram845_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram846_run (by decide +kernel)

private def box12112_24_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram845_right.bind (run row12112Orientation.signs 32 0xb941b421b98042a5b1a491a4a194b873a982b372b172b362a152b4327132513243919271a251421053b8a2b893b6a8b5a19472b3b5837183b873b563b2638163b372b36293629162b062906265326132b032603292714031b980))).map Grid.toRows)
private def box12112_24_gram847_run0 : Option (Grid 12) := box12112_24_gram847_run0Rows.map Grid.ofRows
private theorem box12112_24_gram847_run0_eq : (box12112_24_gram845_right.bind (run row12112Orientation.signs 32 0xb941b421b98042a5b1a491a4a194b873a982b372b172b362a152b4327132513243919271a251421053b8a2b893b6a8b5a19472b3b5837183b873b563b2638163b372b36293629162b062906265326132b032603292714031b980)) = box12112_24_gram847_run0 := by decide +kernel

private def box12112_24_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram847_run0.bind (run row12112Orientation.signs 13 0xb941b421b98042a5b1a491a4a194b873a982b372b172b362a152))).map Grid.toRows)
private def box12112_24_gram847_run32 : Option (Grid 12) := box12112_24_gram847_run32Rows.map Grid.ofRows
private theorem box12112_24_gram847_run32_eq : (box12112_24_gram847_run0.bind (run row12112Orientation.signs 13 0xb941b421b98042a5b1a491a4a194b873a982b372b172b362a152)) = box12112_24_gram847_run32 := by decide +kernel

private theorem box12112_24_gram847_run : box12112_24_gram845_right.bind (run row12112Orientation.signs 45 0xb941b421b98042a5b1a491a4a194b873a982b372b172b362a152b4327132513243919271a251421053b8a2b893b6a8b5a19472b3b5837183b873b563b2638163b372b36293629162b062906265326132b032603292714031b980) = box12112_24_gram847_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb941b421b98042a5b1a491a4a194b873a982b372b172b362a152b4327132513243919271a251421053b8a2b893b6a8b5a19472b3b5837183b873b563b2638163b372b36293629162b062906265326132b032603292714031b980 box12112_24_gram847_run0_eq (box12112_24_gram847_run32_eq)

def box12112_24_gram847 : Tree 12 := .close 45 0xb941b421b98042a5b1a491a4a194b873a982b372b172b362a152b4327132513243919271a251421053b8a2b893b6a8b5a19472b3b5837183b873b563b2638163b372b36293629162b062906265326132b032603292714031b980
private theorem box12112_24_gram847_checked : box12112_24_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram845_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram847_run (by decide +kernel)

def box12112_24_gram845 : Tree 12 := .split 59 0x72b3b873b263b372b362713272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b3624391728572b3b263b372b36293629271752172b3b263b372b362b263b063b372b3627285b263b37275217183b26372634253b372b3629162b06290628152813261325132603292712130 3 6 (102012884035909) box12112_24_gram846 box12112_24_gram847
private theorem box12112_24_gram845_checked : box12112_24_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram843_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram845_run box12112_24_gram845_left_eq box12112_24_gram845_right_eq box12112_24_gram846_checked box12112_24_gram847_checked

def box12112_24_gram843 : Tree 12 := .split 9 0xb263b372b263b372b362b263b372b2637285 2 3 (64986229860836) box12112_24_gram844 box12112_24_gram845
private theorem box12112_24_gram843_checked : box12112_24_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram839_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram843_run box12112_24_gram843_left_eq box12112_24_gram843_right_eq box12112_24_gram844_checked box12112_24_gram845_checked

def box12112_24_gram839 : Tree 12 := .split 16 0x5132518686737632b120728575637263b0635120768381635063653261326032 2 8 (-140224205541156) box12112_24_gram840 box12112_24_gram843
theorem box12112_24_gram839_checked : box12112_24_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram809_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram839_run box12112_24_gram839_left_eq box12112_24_gram839_right_eq box12112_24_gram840_checked box12112_24_gram843_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
