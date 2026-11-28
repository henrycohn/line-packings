module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box02.Bounds

/-! # Gram checks for row 8145 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_2_gram1_run : box8145_2_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram0_left

private def box8145_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram0_left 0 0 5 6 (109527157289589) false).map Grid.toRows)
private def box8145_2_gram1_left : Option (Grid 12) := box8145_2_gram1_leftRows.map Grid.ofRows
private theorem box8145_2_gram1_left_eq : splitChild? row8145Orientation.signs box8145_2_gram0_left 0 0 5 6 (109527157289589) false = box8145_2_gram1_left := by decide +kernel

private def box8145_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram0_left 0 0 5 6 (109527157289589) true).map Grid.toRows)
private def box8145_2_gram1_right : Option (Grid 12) := box8145_2_gram1_rightRows.map Grid.ofRows
private theorem box8145_2_gram1_right_eq : splitChild? row8145Orientation.signs box8145_2_gram0_left 0 0 5 6 (109527157289589) true = box8145_2_gram1_right := by decide +kernel

private theorem box8145_2_gram2_run : box8145_2_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram1_left

private def box8145_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram1_left 0 0 1 5 (-27131613128114) false).map Grid.toRows)
private def box8145_2_gram2_left : Option (Grid 12) := box8145_2_gram2_leftRows.map Grid.ofRows
private theorem box8145_2_gram2_left_eq : splitChild? row8145Orientation.signs box8145_2_gram1_left 0 0 1 5 (-27131613128114) false = box8145_2_gram2_left := by decide +kernel

private def box8145_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram1_left 0 0 1 5 (-27131613128114) true).map Grid.toRows)
private def box8145_2_gram2_right : Option (Grid 12) := box8145_2_gram2_rightRows.map Grid.ofRows
private theorem box8145_2_gram2_right_eq : splitChild? row8145Orientation.signs box8145_2_gram1_left 0 0 1 5 (-27131613128114) true = box8145_2_gram2_right := by decide +kernel

private def box8145_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram2_left.bind (run row8145Orientation.signs 7 0x8241a19581949154215454616521))).map Grid.toRows)
private def box8145_2_gram3_run0 : Option (Grid 12) := box8145_2_gram3_run0Rows.map Grid.ofRows
private theorem box8145_2_gram3_run0_eq : (box8145_2_gram2_left.bind (run row8145Orientation.signs 7 0x8241a19581949154215454616521)) = box8145_2_gram3_run0 := by decide +kernel

private theorem box8145_2_gram3_run : box8145_2_gram2_left.bind (run row8145Orientation.signs 7 0x8241a19581949154215454616521) = box8145_2_gram3_run0 :=
  box8145_2_gram3_run0_eq

private def box8145_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram3_run0 0 0 5 6 (66498903413191) false).map Grid.toRows)
private def box8145_2_gram3_left : Option (Grid 12) := box8145_2_gram3_leftRows.map Grid.ofRows
private theorem box8145_2_gram3_left_eq : splitChild? row8145Orientation.signs box8145_2_gram3_run0 0 0 5 6 (66498903413191) false = box8145_2_gram3_left := by decide +kernel

private def box8145_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram3_run0 0 0 5 6 (66498903413191) true).map Grid.toRows)
private def box8145_2_gram3_right : Option (Grid 12) := box8145_2_gram3_rightRows.map Grid.ofRows
private theorem box8145_2_gram3_right_eq : splitChild? row8145Orientation.signs box8145_2_gram3_run0 0 0 5 6 (66498903413191) true = box8145_2_gram3_right := by decide +kernel

private def box8145_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram3_left.bind (run row8145Orientation.signs 31 0x65a1652151a621a661a5a184615465a2a461546151a6a265a1658165a1845164615465a2a162a452864254618241a26581652165516465a282a6a2658642))).map Grid.toRows)
private def box8145_2_gram4_run0 : Option (Grid 12) := box8145_2_gram4_run0Rows.map Grid.ofRows
private theorem box8145_2_gram4_run0_eq : (box8145_2_gram3_left.bind (run row8145Orientation.signs 31 0x65a1652151a621a661a5a184615465a2a461546151a6a265a1658165a1845164615465a2a162a452864254618241a26581652165516465a282a6a2658642)) = box8145_2_gram4_run0 := by decide +kernel

private theorem box8145_2_gram4_run : box8145_2_gram3_left.bind (run row8145Orientation.signs 31 0x65a1652151a621a661a5a184615465a2a461546151a6a265a1658165a1845164615465a2a162a452864254618241a26581652165516465a282a6a2658642) = box8145_2_gram4_run0 :=
  box8145_2_gram4_run0_eq

def box8145_2_gram4 : Tree 12 := .close 31 0x65a1652151a621a661a5a184615465a2a461546151a6a265a1658165a1845164615465a2a162a452864254618241a26581652165516465a282a6a2658642
private theorem box8145_2_gram4_checked : box8145_2_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram4_run (by decide +kernel)

private def box8145_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram3_right.bind (run row8145Orientation.signs 8 0x61a5a1846154a4615461a16551646154))).map Grid.toRows)
private def box8145_2_gram5_run0 : Option (Grid 12) := box8145_2_gram5_run0Rows.map Grid.ofRows
private theorem box8145_2_gram5_run0_eq : (box8145_2_gram3_right.bind (run row8145Orientation.signs 8 0x61a5a1846154a4615461a16551646154)) = box8145_2_gram5_run0 := by decide +kernel

private theorem box8145_2_gram5_run : box8145_2_gram3_right.bind (run row8145Orientation.signs 8 0x61a5a1846154a4615461a16551646154) = box8145_2_gram5_run0 :=
  box8145_2_gram5_run0_eq

def box8145_2_gram5 : Tree 12 := .close 8 0x61a5a1846154a4615461a16551646154
private theorem box8145_2_gram5_checked : box8145_2_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram5_run (by decide +kernel)

def box8145_2_gram3 : Tree 12 := .split 7 0x8241a19581949154215454616521 5 6 (66498903413191) box8145_2_gram4 box8145_2_gram5
private theorem box8145_2_gram3_checked : box8145_2_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram3_run box8145_2_gram3_left_eq box8145_2_gram3_right_eq box8145_2_gram4_checked box8145_2_gram5_checked

private theorem box8145_2_gram6_run : box8145_2_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram2_right

private def box8145_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram2_right 0 0 4 5 (81553409410773) false).map Grid.toRows)
private def box8145_2_gram6_left : Option (Grid 12) := box8145_2_gram6_leftRows.map Grid.ofRows
private theorem box8145_2_gram6_left_eq : splitChild? row8145Orientation.signs box8145_2_gram2_right 0 0 4 5 (81553409410773) false = box8145_2_gram6_left := by decide +kernel

private def box8145_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram2_right 0 0 4 5 (81553409410773) true).map Grid.toRows)
private def box8145_2_gram6_right : Option (Grid 12) := box8145_2_gram6_rightRows.map Grid.ofRows
private theorem box8145_2_gram6_right_eq : splitChild? row8145Orientation.signs box8145_2_gram2_right 0 0 4 5 (81553409410773) true = box8145_2_gram6_right := by decide +kernel

private theorem box8145_2_gram7_run : box8145_2_gram6_left.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram6_left :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram6_left

private def box8145_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram6_left 0 0 5 6 (62640343606737) false).map Grid.toRows)
private def box8145_2_gram7_left : Option (Grid 12) := box8145_2_gram7_leftRows.map Grid.ofRows
private theorem box8145_2_gram7_left_eq : splitChild? row8145Orientation.signs box8145_2_gram6_left 0 0 5 6 (62640343606737) false = box8145_2_gram7_left := by decide +kernel

private def box8145_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram6_left 0 0 5 6 (62640343606737) true).map Grid.toRows)
private def box8145_2_gram7_right : Option (Grid 12) := box8145_2_gram7_rightRows.map Grid.ofRows
private theorem box8145_2_gram7_right_eq : splitChild? row8145Orientation.signs box8145_2_gram6_left 0 0 5 6 (62640343606737) true = box8145_2_gram7_right := by decide +kernel

private def box8145_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram7_left.bind (run row8145Orientation.signs 32 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a184864282412130321082a6816565a2864282412130321082a642a621a6a465a265a1658165a184865465a22130321021a6a465a2658165a184865465a2a465a26565a221303210a2658165216565a2a452a152a26565a2a265))).map Grid.toRows)
private def box8145_2_gram8_run0 : Option (Grid 12) := box8145_2_gram8_run0Rows.map Grid.ofRows
private theorem box8145_2_gram8_run0_eq : (box8145_2_gram7_left.bind (run row8145Orientation.signs 32 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a184864282412130321082a6816565a2864282412130321082a642a621a6a465a265a1658165a184865465a22130321021a6a465a2658165a184865465a2a465a26565a221303210a2658165216565a2a452a152a26565a2a265)) = box8145_2_gram8_run0 := by decide +kernel

private def box8145_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram8_run0.bind (run row8145Orientation.signs 32 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a184864282412130321082a6816565a2864282412130321082a6))).map Grid.toRows)
private def box8145_2_gram8_run32 : Option (Grid 12) := box8145_2_gram8_run32Rows.map Grid.ofRows
private theorem box8145_2_gram8_run32_eq : (box8145_2_gram8_run0.bind (run row8145Orientation.signs 32 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a184864282412130321082a6816565a2864282412130321082a6)) = box8145_2_gram8_run32 := by decide +kernel

private def box8145_2_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram8_run32.bind (run row8145Orientation.signs 32 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130))).map Grid.toRows)
private def box8145_2_gram8_run64 : Option (Grid 12) := box8145_2_gram8_run64Rows.map Grid.ofRows
private theorem box8145_2_gram8_run64_eq : (box8145_2_gram8_run32.bind (run row8145Orientation.signs 32 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130)) = box8145_2_gram8_run64 := by decide +kernel

private theorem box8145_2_gram8_run : box8145_2_gram7_left.bind (run row8145Orientation.signs 96 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a184864282412130321082a6816565a2864282412130321082a642a621a6a465a265a1658165a184865465a22130321021a6a465a2658165a184865465a2a465a26565a221303210a2658165216565a2a452a152a26565a2a265) = box8145_2_gram8_run64 :=
  run_from_eq row8145Orientation.signs 32 64 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a184864282412130321082a6816565a2864282412130321082a642a621a6a465a265a1658165a184865465a22130321021a6a465a2658165a184865465a2a465a26565a221303210a2658165216565a2a452a152a26565a2a265 box8145_2_gram8_run0_eq (run_from_eq row8145Orientation.signs 32 32 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a184864282412130321082a6816565a2864282412130321082a6 box8145_2_gram8_run32_eq (box8145_2_gram8_run64_eq))

private def box8145_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram8_run64 0 0 4 5 (48653469667329) false).map Grid.toRows)
private def box8145_2_gram8_left : Option (Grid 12) := box8145_2_gram8_leftRows.map Grid.ofRows
private theorem box8145_2_gram8_left_eq : splitChild? row8145Orientation.signs box8145_2_gram8_run64 0 0 4 5 (48653469667329) false = box8145_2_gram8_left := by decide +kernel

private def box8145_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram8_run64 0 0 4 5 (48653469667329) true).map Grid.toRows)
private def box8145_2_gram8_right : Option (Grid 12) := box8145_2_gram8_rightRows.map Grid.ofRows
private theorem box8145_2_gram8_right_eq : splitChild? row8145Orientation.signs box8145_2_gram8_run64 0 0 4 5 (48653469667329) true = box8145_2_gram8_right := by decide +kernel

private def box8145_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram8_left.bind (run row8145Orientation.signs 5 0x85a28541824121303210))).map Grid.toRows)
private def box8145_2_gram9_run0 : Option (Grid 12) := box8145_2_gram9_run0Rows.map Grid.ofRows
private theorem box8145_2_gram9_run0_eq : (box8145_2_gram8_left.bind (run row8145Orientation.signs 5 0x85a28541824121303210)) = box8145_2_gram9_run0 := by decide +kernel

private theorem box8145_2_gram9_run : box8145_2_gram8_left.bind (run row8145Orientation.signs 5 0x85a28541824121303210) = box8145_2_gram9_run0 :=
  box8145_2_gram9_run0_eq

def box8145_2_gram9 : Tree 12 := .close 5 0x85a28541824121303210
private theorem box8145_2_gram9_checked : box8145_2_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram9_run (by decide +kernel)

private def box8145_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram8_right.bind (run row8145Orientation.signs 5 0x815485a2824121303210))).map Grid.toRows)
private def box8145_2_gram10_run0 : Option (Grid 12) := box8145_2_gram10_run0Rows.map Grid.ofRows
private theorem box8145_2_gram10_run0_eq : (box8145_2_gram8_right.bind (run row8145Orientation.signs 5 0x815485a2824121303210)) = box8145_2_gram10_run0 := by decide +kernel

private theorem box8145_2_gram10_run : box8145_2_gram8_right.bind (run row8145Orientation.signs 5 0x815485a2824121303210) = box8145_2_gram10_run0 :=
  box8145_2_gram10_run0_eq

def box8145_2_gram10 : Tree 12 := .close 5 0x815485a2824121303210
private theorem box8145_2_gram10_checked : box8145_2_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram10_run (by decide +kernel)

def box8145_2_gram8 : Tree 12 := .split 96 0x85a682a681a651a621a6a184864282412130321082a642a621a6a4658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a2658165a184864282412130321082a6816565a2864282412130321082a642a621a6a465a265a1658165a184865465a22130321021a6a465a2658165a184865465a2a465a26565a221303210a2658165216565a2a452a152a26565a2a265 4 5 (48653469667329) box8145_2_gram9 box8145_2_gram10
private theorem box8145_2_gram8_checked : box8145_2_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram8_run box8145_2_gram8_left_eq box8145_2_gram8_right_eq box8145_2_gram9_checked box8145_2_gram10_checked

private def box8145_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram7_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_2_gram11_run0 : Option (Grid 12) := box8145_2_gram11_run0Rows.map Grid.ofRows
private theorem box8145_2_gram11_run0_eq : (box8145_2_gram7_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_2_gram11_run0 := by decide +kernel

private theorem box8145_2_gram11_run : box8145_2_gram7_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_2_gram11_run0 :=
  box8145_2_gram11_run0_eq

private def box8145_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram11_run0 0 0 1 5 (11539687536457) false).map Grid.toRows)
private def box8145_2_gram11_left : Option (Grid 12) := box8145_2_gram11_leftRows.map Grid.ofRows
private theorem box8145_2_gram11_left_eq : splitChild? row8145Orientation.signs box8145_2_gram11_run0 0 0 1 5 (11539687536457) false = box8145_2_gram11_left := by decide +kernel

private def box8145_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram11_run0 0 0 1 5 (11539687536457) true).map Grid.toRows)
private def box8145_2_gram11_right : Option (Grid 12) := box8145_2_gram11_rightRows.map Grid.ofRows
private theorem box8145_2_gram11_right_eq : splitChild? row8145Orientation.signs box8145_2_gram11_run0 0 0 1 5 (11539687536457) true = box8145_2_gram11_right := by decide +kernel

private def box8145_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram11_left.bind (run row8145Orientation.signs 6 0xa184a461a16581949154a152))).map Grid.toRows)
private def box8145_2_gram12_run0 : Option (Grid 12) := box8145_2_gram12_run0Rows.map Grid.ofRows
private theorem box8145_2_gram12_run0_eq : (box8145_2_gram11_left.bind (run row8145Orientation.signs 6 0xa184a461a16581949154a152)) = box8145_2_gram12_run0 := by decide +kernel

private theorem box8145_2_gram12_run : box8145_2_gram11_left.bind (run row8145Orientation.signs 6 0xa184a461a16581949154a152) = box8145_2_gram12_run0 :=
  box8145_2_gram12_run0_eq

private def box8145_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram12_run0 0 0 4 5 (48653469667329) false).map Grid.toRows)
private def box8145_2_gram12_left : Option (Grid 12) := box8145_2_gram12_leftRows.map Grid.ofRows
private theorem box8145_2_gram12_left_eq : splitChild? row8145Orientation.signs box8145_2_gram12_run0 0 0 4 5 (48653469667329) false = box8145_2_gram12_left := by decide +kernel

private def box8145_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram12_run0 0 0 4 5 (48653469667329) true).map Grid.toRows)
private def box8145_2_gram12_right : Option (Grid 12) := box8145_2_gram12_rightRows.map Grid.ofRows
private theorem box8145_2_gram12_right_eq : splitChild? row8145Orientation.signs box8145_2_gram12_run0 0 0 4 5 (48653469667329) true = box8145_2_gram12_right := by decide +kernel

private def box8145_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram12_left.bind (run row8145Orientation.signs 8 0x8691a18496549254915461542154a452))).map Grid.toRows)
private def box8145_2_gram13_run0 : Option (Grid 12) := box8145_2_gram13_run0Rows.map Grid.ofRows
private theorem box8145_2_gram13_run0_eq : (box8145_2_gram12_left.bind (run row8145Orientation.signs 8 0x8691a18496549254915461542154a452)) = box8145_2_gram13_run0 := by decide +kernel

private theorem box8145_2_gram13_run : box8145_2_gram12_left.bind (run row8145Orientation.signs 8 0x8691a18496549254915461542154a452) = box8145_2_gram13_run0 :=
  box8145_2_gram13_run0_eq

private def box8145_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram13_run0 0 0 5 6 (86083750448163) false).map Grid.toRows)
private def box8145_2_gram13_left : Option (Grid 12) := box8145_2_gram13_leftRows.map Grid.ofRows
private theorem box8145_2_gram13_left_eq : splitChild? row8145Orientation.signs box8145_2_gram13_run0 0 0 5 6 (86083750448163) false = box8145_2_gram13_left := by decide +kernel

private def box8145_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram13_run0 0 0 5 6 (86083750448163) true).map Grid.toRows)
private def box8145_2_gram13_right : Option (Grid 12) := box8145_2_gram13_rightRows.map Grid.ofRows
private theorem box8145_2_gram13_right_eq : splitChild? row8145Orientation.signs box8145_2_gram13_run0 0 0 5 6 (86083750448163) true = box8145_2_gram13_right := by decide +kernel

private def box8145_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram13_left.bind (run row8145Orientation.signs 24 0xa864865485a2865285a165a1a461a451a251854182412130321081a651a621a682a561a5a18486548541a465a1658165))).map Grid.toRows)
private def box8145_2_gram14_run0 : Option (Grid 12) := box8145_2_gram14_run0Rows.map Grid.ofRows
private theorem box8145_2_gram14_run0_eq : (box8145_2_gram13_left.bind (run row8145Orientation.signs 24 0xa864865485a2865285a165a1a461a451a251854182412130321081a651a621a682a561a5a18486548541a465a1658165)) = box8145_2_gram14_run0 := by decide +kernel

private theorem box8145_2_gram14_run : box8145_2_gram13_left.bind (run row8145Orientation.signs 24 0xa864865485a2865285a165a1a461a451a251854182412130321081a651a621a682a561a5a18486548541a465a1658165) = box8145_2_gram14_run0 :=
  box8145_2_gram14_run0_eq

def box8145_2_gram14 : Tree 12 := .close 24 0xa864865485a2865285a165a1a461a451a251854182412130321081a651a621a682a561a5a18486548541a465a1658165
private theorem box8145_2_gram14_checked : box8145_2_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram14_run (by decide +kernel)

private def box8145_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram13_right.bind (run row8145Orientation.signs 14 0xa184819282412130321082a621a6a465a265a1658694916496546154))).map Grid.toRows)
private def box8145_2_gram15_run0 : Option (Grid 12) := box8145_2_gram15_run0Rows.map Grid.ofRows
private theorem box8145_2_gram15_run0_eq : (box8145_2_gram13_right.bind (run row8145Orientation.signs 14 0xa184819282412130321082a621a6a465a265a1658694916496546154)) = box8145_2_gram15_run0 := by decide +kernel

private theorem box8145_2_gram15_run : box8145_2_gram13_right.bind (run row8145Orientation.signs 14 0xa184819282412130321082a621a6a465a265a1658694916496546154) = box8145_2_gram15_run0 :=
  box8145_2_gram15_run0_eq

def box8145_2_gram15 : Tree 12 := .close 14 0xa184819282412130321082a621a6a465a265a1658694916496546154
private theorem box8145_2_gram15_checked : box8145_2_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram15_run (by decide +kernel)

def box8145_2_gram13 : Tree 12 := .split 8 0x8691a18496549254915461542154a452 5 6 (86083750448163) box8145_2_gram14 box8145_2_gram15
private theorem box8145_2_gram13_checked : box8145_2_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram13_run box8145_2_gram13_left_eq box8145_2_gram13_right_eq box8145_2_gram14_checked box8145_2_gram15_checked

private def box8145_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram12_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658194915461546541))).map Grid.toRows)
private def box8145_2_gram16_run0 : Option (Grid 12) := box8145_2_gram16_run0Rows.map Grid.ofRows
private theorem box8145_2_gram16_run0_eq : (box8145_2_gram12_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658194915461546541)) = box8145_2_gram16_run0 := by decide +kernel

private theorem box8145_2_gram16_run : box8145_2_gram12_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658194915461546541) = box8145_2_gram16_run0 :=
  box8145_2_gram16_run0_eq

def box8145_2_gram16 : Tree 12 := .close 8 0x61a5a184a461a1658194915461546541
private theorem box8145_2_gram16_checked : box8145_2_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram16_run (by decide +kernel)

def box8145_2_gram12 : Tree 12 := .split 6 0xa184a461a16581949154a152 4 5 (48653469667329) box8145_2_gram13 box8145_2_gram16
private theorem box8145_2_gram12_checked : box8145_2_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram12_run box8145_2_gram12_left_eq box8145_2_gram12_right_eq box8145_2_gram13_checked box8145_2_gram16_checked

private def box8145_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram11_right.bind (run row8145Orientation.signs 9 0x21303210a184a46121303210a1652165a152))).map Grid.toRows)
private def box8145_2_gram17_run0 : Option (Grid 12) := box8145_2_gram17_run0Rows.map Grid.ofRows
private theorem box8145_2_gram17_run0_eq : (box8145_2_gram11_right.bind (run row8145Orientation.signs 9 0x21303210a184a46121303210a1652165a152)) = box8145_2_gram17_run0 := by decide +kernel

private theorem box8145_2_gram17_run : box8145_2_gram11_right.bind (run row8145Orientation.signs 9 0x21303210a184a46121303210a1652165a152) = box8145_2_gram17_run0 :=
  box8145_2_gram17_run0_eq

private def box8145_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram17_run0 0 0 4 5 (48653469667329) false).map Grid.toRows)
private def box8145_2_gram17_left : Option (Grid 12) := box8145_2_gram17_leftRows.map Grid.ofRows
private theorem box8145_2_gram17_left_eq : splitChild? row8145Orientation.signs box8145_2_gram17_run0 0 0 4 5 (48653469667329) false = box8145_2_gram17_left := by decide +kernel

private def box8145_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram17_run0 0 0 4 5 (48653469667329) true).map Grid.toRows)
private def box8145_2_gram17_right : Option (Grid 12) := box8145_2_gram17_rightRows.map Grid.ofRows
private theorem box8145_2_gram17_right_eq : splitChild? row8145Orientation.signs box8145_2_gram17_run0 0 0 4 5 (48653469667329) true = box8145_2_gram17_right := by decide +kernel

private def box8145_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram17_left.bind (run row8145Orientation.signs 7 0x50212130321082a686542154a452))).map Grid.toRows)
private def box8145_2_gram18_run0 : Option (Grid 12) := box8145_2_gram18_run0Rows.map Grid.ofRows
private theorem box8145_2_gram18_run0_eq : (box8145_2_gram17_left.bind (run row8145Orientation.signs 7 0x50212130321082a686542154a452)) = box8145_2_gram18_run0 := by decide +kernel

private theorem box8145_2_gram18_run : box8145_2_gram17_left.bind (run row8145Orientation.signs 7 0x50212130321082a686542154a452) = box8145_2_gram18_run0 :=
  box8145_2_gram18_run0_eq

private def box8145_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram18_run0 0 0 5 6 (86083750448163) false).map Grid.toRows)
private def box8145_2_gram18_left : Option (Grid 12) := box8145_2_gram18_leftRows.map Grid.ofRows
private theorem box8145_2_gram18_left_eq : splitChild? row8145Orientation.signs box8145_2_gram18_run0 0 0 5 6 (86083750448163) false = box8145_2_gram18_left := by decide +kernel

private def box8145_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram18_run0 0 0 5 6 (86083750448163) true).map Grid.toRows)
private def box8145_2_gram18_right : Option (Grid 12) := box8145_2_gram18_rightRows.map Grid.ofRows
private theorem box8145_2_gram18_right_eq : splitChild? row8145Orientation.signs box8145_2_gram18_run0 0 0 5 6 (86083750448163) true = box8145_2_gram18_right := by decide +kernel

private def box8145_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram18_left.bind (run row8145Orientation.signs 15 0x2130321050424051213032105042405150424051a465a265216550424051))).map Grid.toRows)
private def box8145_2_gram19_run0 : Option (Grid 12) := box8145_2_gram19_run0Rows.map Grid.ofRows
private theorem box8145_2_gram19_run0_eq : (box8145_2_gram18_left.bind (run row8145Orientation.signs 15 0x2130321050424051213032105042405150424051a465a265216550424051)) = box8145_2_gram19_run0 := by decide +kernel

private theorem box8145_2_gram19_run : box8145_2_gram18_left.bind (run row8145Orientation.signs 15 0x2130321050424051213032105042405150424051a465a265216550424051) = box8145_2_gram19_run0 :=
  box8145_2_gram19_run0_eq

private def box8145_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram19_run0 0 0 1 5 (30875337868742) false).map Grid.toRows)
private def box8145_2_gram19_left : Option (Grid 12) := box8145_2_gram19_leftRows.map Grid.ofRows
private theorem box8145_2_gram19_left_eq : splitChild? row8145Orientation.signs box8145_2_gram19_run0 0 0 1 5 (30875337868742) false = box8145_2_gram19_left := by decide +kernel

private def box8145_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram19_run0 0 0 1 5 (30875337868742) true).map Grid.toRows)
private def box8145_2_gram19_right : Option (Grid 12) := box8145_2_gram19_rightRows.map Grid.ofRows
private theorem box8145_2_gram19_right_eq : splitChild? row8145Orientation.signs box8145_2_gram19_run0 0 0 1 5 (30875337868742) true = box8145_2_gram19_right := by decide +kernel

private def box8145_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram19_left.bind (run row8145Orientation.signs 32 0x21a5a1848152854182412130321082a521a5a18481929251854182412130321082a521a58165a18486548541816586548541213032108165865485418165216591546154))).map Grid.toRows)
private def box8145_2_gram20_run0 : Option (Grid 12) := box8145_2_gram20_run0Rows.map Grid.ofRows
private theorem box8145_2_gram20_run0_eq : (box8145_2_gram19_left.bind (run row8145Orientation.signs 32 0x21a5a1848152854182412130321082a521a5a18481929251854182412130321082a521a58165a18486548541816586548541213032108165865485418165216591546154)) = box8145_2_gram20_run0 := by decide +kernel

private def box8145_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram20_run0.bind (run row8145Orientation.signs 2 0x21a5a184))).map Grid.toRows)
private def box8145_2_gram20_run32 : Option (Grid 12) := box8145_2_gram20_run32Rows.map Grid.ofRows
private theorem box8145_2_gram20_run32_eq : (box8145_2_gram20_run0.bind (run row8145Orientation.signs 2 0x21a5a184)) = box8145_2_gram20_run32 := by decide +kernel

private theorem box8145_2_gram20_run : box8145_2_gram19_left.bind (run row8145Orientation.signs 34 0x21a5a1848152854182412130321082a521a5a18481929251854182412130321082a521a58165a18486548541816586548541213032108165865485418165216591546154) = box8145_2_gram20_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x21a5a1848152854182412130321082a521a5a18481929251854182412130321082a521a58165a18486548541816586548541213032108165865485418165216591546154 box8145_2_gram20_run0_eq (box8145_2_gram20_run32_eq)

def box8145_2_gram20 : Tree 12 := .close 34 0x21a5a1848152854182412130321082a521a5a18481929251854182412130321082a521a58165a18486548541816586548541213032108165865485418165216591546154
private theorem box8145_2_gram20_checked : box8145_2_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram20_run (by decide +kernel)

private def box8145_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram19_right.bind (run row8145Orientation.signs 32 0x40a880a5a0848043a062506283424251605140518041a450854021304310321082a58043a06250626152834242516051405180415021854021304310321082a686548043506261528342425160514051804150218540213043103210804350626152834250424251605140518241804150212130431032102165615450424051))).map Grid.toRows)
private def box8145_2_gram21_run0 : Option (Grid 12) := box8145_2_gram21_run0Rows.map Grid.ofRows
private theorem box8145_2_gram21_run0_eq : (box8145_2_gram19_right.bind (run row8145Orientation.signs 32 0x40a880a5a0848043a062506283424251605140518041a450854021304310321082a58043a06250626152834242516051405180415021854021304310321082a686548043506261528342425160514051804150218540213043103210804350626152834250424251605140518241804150212130431032102165615450424051)) = box8145_2_gram21_run0 := by decide +kernel

private def box8145_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram21_run0.bind (run row8145Orientation.signs 32 0x40a880a5a0848043a062506283424251605140518041a450854021304310321082a58043a06250626152834242516051405180415021854021304310321082a6))).map Grid.toRows)
private def box8145_2_gram21_run32 : Option (Grid 12) := box8145_2_gram21_run32Rows.map Grid.ofRows
private theorem box8145_2_gram21_run32_eq : (box8145_2_gram21_run0.bind (run row8145Orientation.signs 32 0x40a880a5a0848043a062506283424251605140518041a450854021304310321082a58043a06250626152834242516051405180415021854021304310321082a6)) = box8145_2_gram21_run32 := by decide +kernel

private theorem box8145_2_gram21_run : box8145_2_gram19_right.bind (run row8145Orientation.signs 64 0x40a880a5a0848043a062506283424251605140518041a450854021304310321082a58043a06250626152834242516051405180415021854021304310321082a686548043506261528342425160514051804150218540213043103210804350626152834250424251605140518241804150212130431032102165615450424051) = box8145_2_gram21_run32 :=
  run_from_eq row8145Orientation.signs 32 32 0x40a880a5a0848043a062506283424251605140518041a450854021304310321082a58043a06250626152834242516051405180415021854021304310321082a686548043506261528342425160514051804150218540213043103210804350626152834250424251605140518241804150212130431032102165615450424051 box8145_2_gram21_run0_eq (box8145_2_gram21_run32_eq)

def box8145_2_gram21 : Tree 12 := .close 64 0x40a880a5a0848043a062506283424251605140518041a450854021304310321082a58043a06250626152834242516051405180415021854021304310321082a686548043506261528342425160514051804150218540213043103210804350626152834250424251605140518241804150212130431032102165615450424051
private theorem box8145_2_gram21_checked : box8145_2_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram21_run (by decide +kernel)

def box8145_2_gram19 : Tree 12 := .split 15 0x2130321050424051213032105042405150424051a465a265216550424051 1 5 (30875337868742) box8145_2_gram20 box8145_2_gram21
private theorem box8145_2_gram19_checked : box8145_2_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram19_run box8145_2_gram19_left_eq box8145_2_gram19_right_eq box8145_2_gram20_checked box8145_2_gram21_checked

private def box8145_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram18_right.bind (run row8145Orientation.signs 17 0x21a661a5a184814361528342824143212130321082a642a6a465a265216586949654))).map Grid.toRows)
private def box8145_2_gram22_run0 : Option (Grid 12) := box8145_2_gram22_run0Rows.map Grid.ofRows
private theorem box8145_2_gram22_run0_eq : (box8145_2_gram18_right.bind (run row8145Orientation.signs 17 0x21a661a5a184814361528342824143212130321082a642a6a465a265216586949654)) = box8145_2_gram22_run0 := by decide +kernel

private theorem box8145_2_gram22_run : box8145_2_gram18_right.bind (run row8145Orientation.signs 17 0x21a661a5a184814361528342824143212130321082a642a6a465a265216586949654) = box8145_2_gram22_run0 :=
  box8145_2_gram22_run0_eq

def box8145_2_gram22 : Tree 12 := .close 17 0x21a661a5a184814361528342824143212130321082a642a6a465a265216586949654
private theorem box8145_2_gram22_checked : box8145_2_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram22_run (by decide +kernel)

def box8145_2_gram18 : Tree 12 := .split 7 0x50212130321082a686542154a452 5 6 (86083750448163) box8145_2_gram19 box8145_2_gram22
private theorem box8145_2_gram18_checked : box8145_2_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram18_run box8145_2_gram18_left_eq box8145_2_gram18_right_eq box8145_2_gram19_checked box8145_2_gram22_checked

private def box8145_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram17_right.bind (run row8145Orientation.signs 32 0x31828132823183212130321082a686a521848342814286918541824143212130321085a682a681a686a5a18421848691a461854185a682a681a6a18481928691a4619641824182a6a165819496548654925491546154))).map Grid.toRows)
private def box8145_2_gram23_run0 : Option (Grid 12) := box8145_2_gram23_run0Rows.map Grid.ofRows
private theorem box8145_2_gram23_run0_eq : (box8145_2_gram17_right.bind (run row8145Orientation.signs 32 0x31828132823183212130321082a686a521848342814286918541824143212130321085a682a681a686a5a18421848691a461854185a682a681a6a18481928691a4619641824182a6a165819496548654925491546154)) = box8145_2_gram23_run0 := by decide +kernel

private def box8145_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram23_run0.bind (run row8145Orientation.signs 11 0x31828132823183212130321082a686a5218483428142))).map Grid.toRows)
private def box8145_2_gram23_run32 : Option (Grid 12) := box8145_2_gram23_run32Rows.map Grid.ofRows
private theorem box8145_2_gram23_run32_eq : (box8145_2_gram23_run0.bind (run row8145Orientation.signs 11 0x31828132823183212130321082a686a5218483428142)) = box8145_2_gram23_run32 := by decide +kernel

private theorem box8145_2_gram23_run : box8145_2_gram17_right.bind (run row8145Orientation.signs 43 0x31828132823183212130321082a686a521848342814286918541824143212130321085a682a681a686a5a18421848691a461854185a682a681a6a18481928691a4619641824182a6a165819496548654925491546154) = box8145_2_gram23_run32 :=
  run_from_eq row8145Orientation.signs 32 11 0x31828132823183212130321082a686a521848342814286918541824143212130321085a682a681a686a5a18421848691a461854185a682a681a6a18481928691a4619641824182a6a165819496548654925491546154 box8145_2_gram23_run0_eq (box8145_2_gram23_run32_eq)

def box8145_2_gram23 : Tree 12 := .close 43 0x31828132823183212130321082a686a521848342814286918541824143212130321085a682a681a686a5a18421848691a461854185a682a681a6a18481928691a4619641824182a6a165819496548654925491546154
private theorem box8145_2_gram23_checked : box8145_2_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram23_run (by decide +kernel)

def box8145_2_gram17 : Tree 12 := .split 9 0x21303210a184a46121303210a1652165a152 4 5 (48653469667329) box8145_2_gram18 box8145_2_gram23
private theorem box8145_2_gram17_checked : box8145_2_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram17_run box8145_2_gram17_left_eq box8145_2_gram17_right_eq box8145_2_gram18_checked box8145_2_gram23_checked

def box8145_2_gram11 : Tree 12 := .split 1 0xa265 1 5 (11539687536457) box8145_2_gram12 box8145_2_gram17
private theorem box8145_2_gram11_checked : box8145_2_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram11_run box8145_2_gram11_left_eq box8145_2_gram11_right_eq box8145_2_gram12_checked box8145_2_gram17_checked

def box8145_2_gram7 : Tree 12 := .split 0 0x0 5 6 (62640343606737) box8145_2_gram8 box8145_2_gram11
private theorem box8145_2_gram7_checked : box8145_2_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram7_run box8145_2_gram7_left_eq box8145_2_gram7_right_eq box8145_2_gram8_checked box8145_2_gram11_checked

private def box8145_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram6_right.bind (run row8145Orientation.signs 3 0xa152a2656541))).map Grid.toRows)
private def box8145_2_gram24_run0 : Option (Grid 12) := box8145_2_gram24_run0Rows.map Grid.ofRows
private theorem box8145_2_gram24_run0_eq : (box8145_2_gram6_right.bind (run row8145Orientation.signs 3 0xa152a2656541)) = box8145_2_gram24_run0 := by decide +kernel

private theorem box8145_2_gram24_run : box8145_2_gram6_right.bind (run row8145Orientation.signs 3 0xa152a2656541) = box8145_2_gram24_run0 :=
  box8145_2_gram24_run0_eq

private def box8145_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram24_run0 0 0 5 6 (55084280054971) false).map Grid.toRows)
private def box8145_2_gram24_left : Option (Grid 12) := box8145_2_gram24_leftRows.map Grid.ofRows
private theorem box8145_2_gram24_left_eq : splitChild? row8145Orientation.signs box8145_2_gram24_run0 0 0 5 6 (55084280054971) false = box8145_2_gram24_left := by decide +kernel

private def box8145_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram24_run0 0 0 5 6 (55084280054971) true).map Grid.toRows)
private def box8145_2_gram24_right : Option (Grid 12) := box8145_2_gram24_rightRows.map Grid.ofRows
private theorem box8145_2_gram24_right_eq : splitChild? row8145Orientation.signs box8145_2_gram24_run0 0 0 5 6 (55084280054971) true = box8145_2_gram24_right := by decide +kernel

private def box8145_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram24_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_2_gram25_run0 : Option (Grid 12) := box8145_2_gram25_run0Rows.map Grid.ofRows
private theorem box8145_2_gram25_run0_eq : (box8145_2_gram24_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_2_gram25_run0 := by decide +kernel

private theorem box8145_2_gram25_run : box8145_2_gram24_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_2_gram25_run0 :=
  box8145_2_gram25_run0_eq

def box8145_2_gram25 : Tree 12 := .close 1 0xa265
private theorem box8145_2_gram25_checked : box8145_2_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram25_run (by decide +kernel)

private def box8145_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram24_right.bind (run row8145Orientation.signs 32 0xa184a482a452a1528291a251925142512130321082a681a621a6a1849154615421548192a45291428691a4615461965182a6a16521658194516486549254915461545461))).map Grid.toRows)
private def box8145_2_gram26_run0 : Option (Grid 12) := box8145_2_gram26_run0Rows.map Grid.ofRows
private theorem box8145_2_gram26_run0_eq : (box8145_2_gram24_right.bind (run row8145Orientation.signs 32 0xa184a482a452a1528291a251925142512130321082a681a621a6a1849154615421548192a45291428691a4615461965182a6a16521658194516486549254915461545461)) = box8145_2_gram26_run0 := by decide +kernel

private def box8145_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram26_run0.bind (run row8145Orientation.signs 2 0xa184a482))).map Grid.toRows)
private def box8145_2_gram26_run32 : Option (Grid 12) := box8145_2_gram26_run32Rows.map Grid.ofRows
private theorem box8145_2_gram26_run32_eq : (box8145_2_gram26_run0.bind (run row8145Orientation.signs 2 0xa184a482)) = box8145_2_gram26_run32 := by decide +kernel

private theorem box8145_2_gram26_run : box8145_2_gram24_right.bind (run row8145Orientation.signs 34 0xa184a482a452a1528291a251925142512130321082a681a621a6a1849154615421548192a45291428691a4615461965182a6a16521658194516486549254915461545461) = box8145_2_gram26_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0xa184a482a452a1528291a251925142512130321082a681a621a6a1849154615421548192a45291428691a4615461965182a6a16521658194516486549254915461545461 box8145_2_gram26_run0_eq (box8145_2_gram26_run32_eq)

def box8145_2_gram26 : Tree 12 := .close 34 0xa184a482a452a1528291a251925142512130321082a681a621a6a1849154615421548192a45291428691a4615461965182a6a16521658194516486549254915461545461
private theorem box8145_2_gram26_checked : box8145_2_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram26_run (by decide +kernel)

def box8145_2_gram24 : Tree 12 := .split 3 0xa152a2656541 5 6 (55084280054971) box8145_2_gram25 box8145_2_gram26
private theorem box8145_2_gram24_checked : box8145_2_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram24_run box8145_2_gram24_left_eq box8145_2_gram24_right_eq box8145_2_gram25_checked box8145_2_gram26_checked

def box8145_2_gram6 : Tree 12 := .split 0 0x0 4 5 (81553409410773) box8145_2_gram7 box8145_2_gram24
private theorem box8145_2_gram6_checked : box8145_2_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram6_run box8145_2_gram6_left_eq box8145_2_gram6_right_eq box8145_2_gram7_checked box8145_2_gram24_checked

def box8145_2_gram2 : Tree 12 := .split 0 0x0 1 5 (-27131613128114) box8145_2_gram3 box8145_2_gram6
private theorem box8145_2_gram2_checked : box8145_2_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram2_run box8145_2_gram2_left_eq box8145_2_gram2_right_eq box8145_2_gram3_checked box8145_2_gram6_checked

private def box8145_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram1_right.bind (run row8145Orientation.signs 5 0xa1959164516496545461))).map Grid.toRows)
private def box8145_2_gram27_run0 : Option (Grid 12) := box8145_2_gram27_run0Rows.map Grid.ofRows
private theorem box8145_2_gram27_run0_eq : (box8145_2_gram1_right.bind (run row8145Orientation.signs 5 0xa1959164516496545461)) = box8145_2_gram27_run0 := by decide +kernel

private theorem box8145_2_gram27_run : box8145_2_gram1_right.bind (run row8145Orientation.signs 5 0xa1959164516496545461) = box8145_2_gram27_run0 :=
  box8145_2_gram27_run0_eq

private def box8145_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram27_run0 0 0 1 5 (11451864325412) false).map Grid.toRows)
private def box8145_2_gram27_left : Option (Grid 12) := box8145_2_gram27_leftRows.map Grid.ofRows
private theorem box8145_2_gram27_left_eq : splitChild? row8145Orientation.signs box8145_2_gram27_run0 0 0 1 5 (11451864325412) false = box8145_2_gram27_left := by decide +kernel

private def box8145_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram27_run0 0 0 1 5 (11451864325412) true).map Grid.toRows)
private def box8145_2_gram27_right : Option (Grid 12) := box8145_2_gram27_rightRows.map Grid.ofRows
private theorem box8145_2_gram27_right_eq : splitChild? row8145Orientation.signs box8145_2_gram27_run0 0 0 1 5 (11451864325412) true = box8145_2_gram27_right := by decide +kernel

private def box8145_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram27_left.bind (run row8145Orientation.signs 18 0xa1848192a46182412130321082a6a265a165216586949164965492549154615454616541))).map Grid.toRows)
private def box8145_2_gram28_run0 : Option (Grid 12) := box8145_2_gram28_run0Rows.map Grid.ofRows
private theorem box8145_2_gram28_run0_eq : (box8145_2_gram27_left.bind (run row8145Orientation.signs 18 0xa1848192a46182412130321082a6a265a165216586949164965492549154615454616541)) = box8145_2_gram28_run0 := by decide +kernel

private theorem box8145_2_gram28_run : box8145_2_gram27_left.bind (run row8145Orientation.signs 18 0xa1848192a46182412130321082a6a265a165216586949164965492549154615454616541) = box8145_2_gram28_run0 :=
  box8145_2_gram28_run0_eq

def box8145_2_gram28 : Tree 12 := .close 18 0xa1848192a46182412130321082a6a265a165216586949164965492549154615454616541
private theorem box8145_2_gram28_checked : box8145_2_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram28_run (by decide +kernel)

private def box8145_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram27_right.bind (run row8145Orientation.signs 7 0x2165654161522130321021656541))).map Grid.toRows)
private def box8145_2_gram29_run0 : Option (Grid 12) := box8145_2_gram29_run0Rows.map Grid.ofRows
private theorem box8145_2_gram29_run0_eq : (box8145_2_gram27_right.bind (run row8145Orientation.signs 7 0x2165654161522130321021656541)) = box8145_2_gram29_run0 := by decide +kernel

private theorem box8145_2_gram29_run : box8145_2_gram27_right.bind (run row8145Orientation.signs 7 0x2165654161522130321021656541) = box8145_2_gram29_run0 :=
  box8145_2_gram29_run0_eq

private def box8145_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram29_run0 0 0 5 6 (143766003585879) false).map Grid.toRows)
private def box8145_2_gram29_left : Option (Grid 12) := box8145_2_gram29_leftRows.map Grid.ofRows
private theorem box8145_2_gram29_left_eq : splitChild? row8145Orientation.signs box8145_2_gram29_run0 0 0 5 6 (143766003585879) false = box8145_2_gram29_left := by decide +kernel

private def box8145_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram29_run0 0 0 5 6 (143766003585879) true).map Grid.toRows)
private def box8145_2_gram29_right : Option (Grid 12) := box8145_2_gram29_rightRows.map Grid.ofRows
private theorem box8145_2_gram29_right_eq : splitChild? row8145Orientation.signs box8145_2_gram29_run0 0 0 5 6 (143766003585879) true = box8145_2_gram29_right := by decide +kernel

private def box8145_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram29_left.bind (run row8145Orientation.signs 22 0xa165a18481434382516261528342a4618241652143212130321082a6a265a165216586546152546121303210))).map Grid.toRows)
private def box8145_2_gram30_run0 : Option (Grid 12) := box8145_2_gram30_run0Rows.map Grid.ofRows
private theorem box8145_2_gram30_run0_eq : (box8145_2_gram29_left.bind (run row8145Orientation.signs 22 0xa165a18481434382516261528342a4618241652143212130321082a6a265a165216586546152546121303210)) = box8145_2_gram30_run0 := by decide +kernel

private theorem box8145_2_gram30_run : box8145_2_gram29_left.bind (run row8145Orientation.signs 22 0xa165a18481434382516261528342a4618241652143212130321082a6a265a165216586546152546121303210) = box8145_2_gram30_run0 :=
  box8145_2_gram30_run0_eq

def box8145_2_gram30 : Tree 12 := .close 22 0xa165a18481434382516261528342a4618241652143212130321082a6a265a165216586546152546121303210
private theorem box8145_2_gram30_checked : box8145_2_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram30_run (by decide +kernel)

private def box8145_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram29_right.bind (run row8145Orientation.signs 4 0x6521213032102165))).map Grid.toRows)
private def box8145_2_gram31_run0 : Option (Grid 12) := box8145_2_gram31_run0Rows.map Grid.ofRows
private theorem box8145_2_gram31_run0_eq : (box8145_2_gram29_right.bind (run row8145Orientation.signs 4 0x6521213032102165)) = box8145_2_gram31_run0 := by decide +kernel

private theorem box8145_2_gram31_run : box8145_2_gram29_right.bind (run row8145Orientation.signs 4 0x6521213032102165) = box8145_2_gram31_run0 :=
  box8145_2_gram31_run0_eq

def box8145_2_gram31 : Tree 12 := .close 4 0x6521213032102165
private theorem box8145_2_gram31_checked : box8145_2_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram31_run (by decide +kernel)

def box8145_2_gram29 : Tree 12 := .split 7 0x2165654161522130321021656541 5 6 (143766003585879) box8145_2_gram30 box8145_2_gram31
private theorem box8145_2_gram29_checked : box8145_2_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram29_run box8145_2_gram29_left_eq box8145_2_gram29_right_eq box8145_2_gram30_checked box8145_2_gram31_checked

def box8145_2_gram27 : Tree 12 := .split 5 0xa1959164516496545461 1 5 (11451864325412) box8145_2_gram28 box8145_2_gram29
private theorem box8145_2_gram27_checked : box8145_2_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram27_run box8145_2_gram27_left_eq box8145_2_gram27_right_eq box8145_2_gram28_checked box8145_2_gram29_checked

def box8145_2_gram1 : Tree 12 := .split 0 0x0 5 6 (109527157289589) box8145_2_gram2 box8145_2_gram27
theorem box8145_2_gram1_checked : box8145_2_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram1_run box8145_2_gram1_left_eq box8145_2_gram1_right_eq box8145_2_gram2_checked box8145_2_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
