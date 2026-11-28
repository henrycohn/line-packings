module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram419_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_11_gram473_run0 : Option (Grid 11) := box36653_11_gram473_run0Rows.map Grid.ofRows
private theorem box36653_11_gram473_run0_eq : (box36653_11_gram419_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram473_run0 := by decide +kernel

private theorem box36653_11_gram473_run : box36653_11_gram419_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_11_gram473_run0 :=
  box36653_11_gram473_run0_eq

private def box36653_11_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram473_run0 0 0 0 8 (149470853236539) false).map Grid.toRows)
private def box36653_11_gram473_left : Option (Grid 11) := box36653_11_gram473_leftRows.map Grid.ofRows
private theorem box36653_11_gram473_left_eq : splitChild? row36653Orientation.signs box36653_11_gram473_run0 0 0 0 8 (149470853236539) false = box36653_11_gram473_left := by decide +kernel

private def box36653_11_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram473_run0 0 0 0 8 (149470853236539) true).map Grid.toRows)
private def box36653_11_gram473_right : Option (Grid 11) := box36653_11_gram473_rightRows.map Grid.ofRows
private theorem box36653_11_gram473_right_eq : splitChild? row36653Orientation.signs box36653_11_gram473_run0 0 0 0 8 (149470853236539) true = box36653_11_gram473_right := by decide +kernel

private theorem box36653_11_gram474_run : box36653_11_gram473_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram473_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram473_left

private def box36653_11_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram473_left 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram474_left : Option (Grid 11) := box36653_11_gram474_leftRows.map Grid.ofRows
private theorem box36653_11_gram474_left_eq : splitChild? row36653Orientation.signs box36653_11_gram473_left 0 0 5 8 (-149470853236540) false = box36653_11_gram474_left := by decide +kernel

private def box36653_11_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram473_left 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram474_right : Option (Grid 11) := box36653_11_gram474_rightRows.map Grid.ofRows
private theorem box36653_11_gram474_right_eq : splitChild? row36653Orientation.signs box36653_11_gram473_left 0 0 5 8 (-149470853236540) true = box36653_11_gram474_right := by decide +kernel

private def box36653_11_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram474_left.bind (run row36653Orientation.signs 8 0x40868054605240515041643065205410408560526580))).map Grid.toRows)
private def box36653_11_gram475_run0 : Option (Grid 11) := box36653_11_gram475_run0Rows.map Grid.ofRows
private theorem box36653_11_gram475_run0_eq : (box36653_11_gram474_left.bind (run row36653Orientation.signs 8 0x40868054605240515041643065205410408560526580)) = box36653_11_gram475_run0 := by decide +kernel

private def box36653_11_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram475_run0.bind (run row36653Orientation.signs 3 0x408680546052))).map Grid.toRows)
private def box36653_11_gram475_run8 : Option (Grid 11) := box36653_11_gram475_run8Rows.map Grid.ofRows
private theorem box36653_11_gram475_run8_eq : (box36653_11_gram475_run0.bind (run row36653Orientation.signs 3 0x408680546052)) = box36653_11_gram475_run8 := by decide +kernel

private theorem box36653_11_gram475_run : box36653_11_gram474_left.bind (run row36653Orientation.signs 11 0x40868054605240515041643065205410408560526580) = box36653_11_gram475_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40868054605240515041643065205410408560526580 box36653_11_gram475_run0_eq (box36653_11_gram475_run8_eq)

def box36653_11_gram475 : Tree 11 := .close 11 0x40868054605240515041643065205410408560526580
private theorem box36653_11_gram475_checked : box36653_11_gram475.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram474_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram475_run (by decide +kernel)

private theorem box36653_11_gram476_run : box36653_11_gram474_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram474_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram474_right

private def box36653_11_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram474_right 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram476_left : Option (Grid 11) := box36653_11_gram476_leftRows.map Grid.ofRows
private theorem box36653_11_gram476_left_eq : splitChild? row36653Orientation.signs box36653_11_gram474_right 0 0 0 5 (174423483979417) false = box36653_11_gram476_left := by decide +kernel

private def box36653_11_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram474_right 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram476_right : Option (Grid 11) := box36653_11_gram476_rightRows.map Grid.ofRows
private theorem box36653_11_gram476_right_eq : splitChild? row36653Orientation.signs box36653_11_gram474_right 0 0 0 5 (174423483979417) true = box36653_11_gram476_right := by decide +kernel

private theorem box36653_11_gram477_run : box36653_11_gram476_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram476_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram476_left

private def box36653_11_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram476_left 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram477_left : Option (Grid 11) := box36653_11_gram477_leftRows.map Grid.ofRows
private theorem box36653_11_gram477_left_eq : splitChild? row36653Orientation.signs box36653_11_gram476_left 0 0 5 8 (-124518222493662) false = box36653_11_gram477_left := by decide +kernel

private def box36653_11_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram476_left 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram477_right : Option (Grid 11) := box36653_11_gram477_rightRows.map Grid.ofRows
private theorem box36653_11_gram477_right_eq : splitChild? row36653Orientation.signs box36653_11_gram476_left 0 0 5 8 (-124518222493662) true = box36653_11_gram477_right := by decide +kernel

private def box36653_11_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram477_left.bind (run row36653Orientation.signs 8 0x50415460645065406520541040a660a4a054a0834051a360a386a685a054a052605265205410a2854085605265808250))).map Grid.toRows)
private def box36653_11_gram478_run0 : Option (Grid 11) := box36653_11_gram478_run0Rows.map Grid.ofRows
private theorem box36653_11_gram478_run0_eq : (box36653_11_gram477_left.bind (run row36653Orientation.signs 8 0x50415460645065406520541040a660a4a054a0834051a360a386a685a054a052605265205410a2854085605265808250)) = box36653_11_gram478_run0 := by decide +kernel

private def box36653_11_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram478_run0.bind (run row36653Orientation.signs 8 0x50415460645065406520541040a660a4a054a0834051a360a386a685a054a052))).map Grid.toRows)
private def box36653_11_gram478_run8 : Option (Grid 11) := box36653_11_gram478_run8Rows.map Grid.ofRows
private theorem box36653_11_gram478_run8_eq : (box36653_11_gram478_run0.bind (run row36653Orientation.signs 8 0x50415460645065406520541040a660a4a054a0834051a360a386a685a054a052)) = box36653_11_gram478_run8 := by decide +kernel

private def box36653_11_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram478_run8.bind (run row36653Orientation.signs 8 0x50415460645065406520541040a660a4))).map Grid.toRows)
private def box36653_11_gram478_run16 : Option (Grid 11) := box36653_11_gram478_run16Rows.map Grid.ofRows
private theorem box36653_11_gram478_run16_eq : (box36653_11_gram478_run8.bind (run row36653Orientation.signs 8 0x50415460645065406520541040a660a4)) = box36653_11_gram478_run16 := by decide +kernel

private theorem box36653_11_gram478_run : box36653_11_gram477_left.bind (run row36653Orientation.signs 24 0x50415460645065406520541040a660a4a054a0834051a360a386a685a054a052605265205410a2854085605265808250) = box36653_11_gram478_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x50415460645065406520541040a660a4a054a0834051a360a386a685a054a052605265205410a2854085605265808250 box36653_11_gram478_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x50415460645065406520541040a660a4a054a0834051a360a386a685a054a052 box36653_11_gram478_run8_eq (box36653_11_gram478_run16_eq))

def box36653_11_gram478 : Tree 11 := .close 24 0x50415460645065406520541040a660a4a054a0834051a360a386a685a054a052605265205410a2854085605265808250
private theorem box36653_11_gram478_checked : box36653_11_gram478.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram477_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram478_run (by decide +kernel)

private def box36653_11_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram477_right.bind (run row36653Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36653_11_gram479_run0 : Option (Grid 11) := box36653_11_gram479_run0Rows.map Grid.ofRows
private theorem box36653_11_gram479_run0_eq : (box36653_11_gram477_right.bind (run row36653Orientation.signs 1 0x4085)) = box36653_11_gram479_run0 := by decide +kernel

private theorem box36653_11_gram479_run : box36653_11_gram477_right.bind (run row36653Orientation.signs 1 0x4085) = box36653_11_gram479_run0 :=
  box36653_11_gram479_run0_eq

private def box36653_11_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram479_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram479_left : Option (Grid 11) := box36653_11_gram479_leftRows.map Grid.ofRows
private theorem box36653_11_gram479_left_eq : splitChild? row36653Orientation.signs box36653_11_gram479_run0 0 0 0 8 (124518222493661) false = box36653_11_gram479_left := by decide +kernel

private def box36653_11_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram479_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram479_right : Option (Grid 11) := box36653_11_gram479_rightRows.map Grid.ofRows
private theorem box36653_11_gram479_right_eq : splitChild? row36653Orientation.signs box36653_11_gram479_run0 0 0 0 8 (124518222493661) true = box36653_11_gram479_right := by decide +kernel

private def box36653_11_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram479_left.bind (run row36653Orientation.signs 8 0x8460408660524051648064306520541065a84063a64360524380652065a84063a64360524380652065a84063a64360524380652065a84063a6436052438065a8a643405154804380))).map Grid.toRows)
private def box36653_11_gram480_run0 : Option (Grid 11) := box36653_11_gram480_run0Rows.map Grid.ofRows
private theorem box36653_11_gram480_run0_eq : (box36653_11_gram479_left.bind (run row36653Orientation.signs 8 0x8460408660524051648064306520541065a84063a64360524380652065a84063a64360524380652065a84063a64360524380652065a84063a6436052438065a8a643405154804380)) = box36653_11_gram480_run0 := by decide +kernel

private def box36653_11_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram480_run0.bind (run row36653Orientation.signs 8 0x8460408660524051648064306520541065a84063a64360524380652065a84063a64360524380652065a84063a64360524380652065a84063))).map Grid.toRows)
private def box36653_11_gram480_run8 : Option (Grid 11) := box36653_11_gram480_run8Rows.map Grid.ofRows
private theorem box36653_11_gram480_run8_eq : (box36653_11_gram480_run0.bind (run row36653Orientation.signs 8 0x8460408660524051648064306520541065a84063a64360524380652065a84063a64360524380652065a84063a64360524380652065a84063)) = box36653_11_gram480_run8 := by decide +kernel

private def box36653_11_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram480_run8.bind (run row36653Orientation.signs 8 0x8460408660524051648064306520541065a84063a64360524380652065a84063a643605243806520))).map Grid.toRows)
private def box36653_11_gram480_run16 : Option (Grid 11) := box36653_11_gram480_run16Rows.map Grid.ofRows
private theorem box36653_11_gram480_run16_eq : (box36653_11_gram480_run8.bind (run row36653Orientation.signs 8 0x8460408660524051648064306520541065a84063a64360524380652065a84063a643605243806520)) = box36653_11_gram480_run16 := by decide +kernel

private def box36653_11_gram480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram480_run16.bind (run row36653Orientation.signs 8 0x8460408660524051648064306520541065a84063a6436052))).map Grid.toRows)
private def box36653_11_gram480_run24 : Option (Grid 11) := box36653_11_gram480_run24Rows.map Grid.ofRows
private theorem box36653_11_gram480_run24_eq : (box36653_11_gram480_run16.bind (run row36653Orientation.signs 8 0x8460408660524051648064306520541065a84063a6436052)) = box36653_11_gram480_run24 := by decide +kernel

private def box36653_11_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram480_run24.bind (run row36653Orientation.signs 4 0x8460408660524051))).map Grid.toRows)
private def box36653_11_gram480_run32 : Option (Grid 11) := box36653_11_gram480_run32Rows.map Grid.ofRows
private theorem box36653_11_gram480_run32_eq : (box36653_11_gram480_run24.bind (run row36653Orientation.signs 4 0x8460408660524051)) = box36653_11_gram480_run32 := by decide +kernel

private theorem box36653_11_gram480_run : box36653_11_gram479_left.bind (run row36653Orientation.signs 36 0x8460408660524051648064306520541065a84063a64360524380652065a84063a64360524380652065a84063a64360524380652065a84063a6436052438065a8a643405154804380) = box36653_11_gram480_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x8460408660524051648064306520541065a84063a64360524380652065a84063a64360524380652065a84063a64360524380652065a84063a6436052438065a8a643405154804380 box36653_11_gram480_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x8460408660524051648064306520541065a84063a64360524380652065a84063a64360524380652065a84063a64360524380652065a84063 box36653_11_gram480_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x8460408660524051648064306520541065a84063a64360524380652065a84063a643605243806520 box36653_11_gram480_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x8460408660524051648064306520541065a84063a6436052 box36653_11_gram480_run24_eq (box36653_11_gram480_run32_eq))))

def box36653_11_gram480 : Tree 11 := .close 36 0x8460408660524051648064306520541065a84063a64360524380652065a84063a64360524380652065a84063a64360524380652065a84063a6436052438065a8a643405154804380
private theorem box36653_11_gram480_checked : box36653_11_gram480.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram479_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram480_run (by decide +kernel)

private def box36653_11_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram479_right.bind (run row36653Orientation.signs 8 0x408640636052405164306520541065a8a6436052438040856580))).map Grid.toRows)
private def box36653_11_gram481_run0 : Option (Grid 11) := box36653_11_gram481_run0Rows.map Grid.ofRows
private theorem box36653_11_gram481_run0_eq : (box36653_11_gram479_right.bind (run row36653Orientation.signs 8 0x408640636052405164306520541065a8a6436052438040856580)) = box36653_11_gram481_run0 := by decide +kernel

private def box36653_11_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram481_run0.bind (run row36653Orientation.signs 5 0x40864063605240516430))).map Grid.toRows)
private def box36653_11_gram481_run8 : Option (Grid 11) := box36653_11_gram481_run8Rows.map Grid.ofRows
private theorem box36653_11_gram481_run8_eq : (box36653_11_gram481_run0.bind (run row36653Orientation.signs 5 0x40864063605240516430)) = box36653_11_gram481_run8 := by decide +kernel

private theorem box36653_11_gram481_run : box36653_11_gram479_right.bind (run row36653Orientation.signs 13 0x408640636052405164306520541065a8a6436052438040856580) = box36653_11_gram481_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x408640636052405164306520541065a8a6436052438040856580 box36653_11_gram481_run0_eq (box36653_11_gram481_run8_eq)

def box36653_11_gram481 : Tree 11 := .close 13 0x408640636052405164306520541065a8a6436052438040856580
private theorem box36653_11_gram481_checked : box36653_11_gram481.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram479_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram481_run (by decide +kernel)

def box36653_11_gram479 : Tree 11 := .split 1 0x4085 0 8 (124518222493661) box36653_11_gram480 box36653_11_gram481
private theorem box36653_11_gram479_checked : box36653_11_gram479.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram477_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram479_run box36653_11_gram479_left_eq box36653_11_gram479_right_eq box36653_11_gram480_checked box36653_11_gram481_checked

def box36653_11_gram477 : Tree 11 := .split 0 0x0 5 8 (-124518222493662) box36653_11_gram478 box36653_11_gram479
private theorem box36653_11_gram477_checked : box36653_11_gram477.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram476_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram477_run box36653_11_gram477_left_eq box36653_11_gram477_right_eq box36653_11_gram478_checked box36653_11_gram479_checked

private def box36653_11_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram476_right.bind (run row36653Orientation.signs 8 0xa0836052a3606520a685a054605265205410a64360524051438065205410a0846052405165205410605240516520541040856052405165805480))).map Grid.toRows)
private def box36653_11_gram482_run0 : Option (Grid 11) := box36653_11_gram482_run0Rows.map Grid.ofRows
private theorem box36653_11_gram482_run0_eq : (box36653_11_gram476_right.bind (run row36653Orientation.signs 8 0xa0836052a3606520a685a054605265205410a64360524051438065205410a0846052405165205410605240516520541040856052405165805480)) = box36653_11_gram482_run0 := by decide +kernel

private def box36653_11_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram482_run0.bind (run row36653Orientation.signs 8 0xa0836052a3606520a685a054605265205410a64360524051438065205410a08460524051652054106052))).map Grid.toRows)
private def box36653_11_gram482_run8 : Option (Grid 11) := box36653_11_gram482_run8Rows.map Grid.ofRows
private theorem box36653_11_gram482_run8_eq : (box36653_11_gram482_run0.bind (run row36653Orientation.signs 8 0xa0836052a3606520a685a054605265205410a64360524051438065205410a08460524051652054106052)) = box36653_11_gram482_run8 := by decide +kernel

private def box36653_11_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram482_run8.bind (run row36653Orientation.signs 8 0xa0836052a3606520a685a054605265205410a643605240514380))).map Grid.toRows)
private def box36653_11_gram482_run16 : Option (Grid 11) := box36653_11_gram482_run16Rows.map Grid.ofRows
private theorem box36653_11_gram482_run16_eq : (box36653_11_gram482_run8.bind (run row36653Orientation.signs 8 0xa0836052a3606520a685a054605265205410a643605240514380)) = box36653_11_gram482_run16 := by decide +kernel

private def box36653_11_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram482_run16.bind (run row36653Orientation.signs 5 0xa0836052a3606520a685))).map Grid.toRows)
private def box36653_11_gram482_run24 : Option (Grid 11) := box36653_11_gram482_run24Rows.map Grid.ofRows
private theorem box36653_11_gram482_run24_eq : (box36653_11_gram482_run16.bind (run row36653Orientation.signs 5 0xa0836052a3606520a685)) = box36653_11_gram482_run24 := by decide +kernel

private theorem box36653_11_gram482_run : box36653_11_gram476_right.bind (run row36653Orientation.signs 29 0xa0836052a3606520a685a054605265205410a64360524051438065205410a0846052405165205410605240516520541040856052405165805480) = box36653_11_gram482_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0xa0836052a3606520a685a054605265205410a64360524051438065205410a0846052405165205410605240516520541040856052405165805480 box36653_11_gram482_run0_eq (run_from_eq row36653Orientation.signs 8 13 0xa0836052a3606520a685a054605265205410a64360524051438065205410a08460524051652054106052 box36653_11_gram482_run8_eq (run_from_eq row36653Orientation.signs 8 5 0xa0836052a3606520a685a054605265205410a643605240514380 box36653_11_gram482_run16_eq (box36653_11_gram482_run24_eq)))

private def box36653_11_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram482_run24 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram482_left : Option (Grid 11) := box36653_11_gram482_leftRows.map Grid.ofRows
private theorem box36653_11_gram482_left_eq : splitChild? row36653Orientation.signs box36653_11_gram482_run24 0 0 5 8 (-124518222493662) false = box36653_11_gram482_left := by decide +kernel

private def box36653_11_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram482_run24 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram482_right : Option (Grid 11) := box36653_11_gram482_rightRows.map Grid.ofRows
private theorem box36653_11_gram482_right_eq : splitChild? row36653Orientation.signs box36653_11_gram482_run24 0 0 5 8 (-124518222493662) true = box36653_11_gram482_right := by decide +kernel

private def box36653_11_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram482_left.bind (run row36653Orientation.signs 7 0x40a6a685a0546052405165805480))).map Grid.toRows)
private def box36653_11_gram483_run0 : Option (Grid 11) := box36653_11_gram483_run0Rows.map Grid.ofRows
private theorem box36653_11_gram483_run0_eq : (box36653_11_gram482_left.bind (run row36653Orientation.signs 7 0x40a6a685a0546052405165805480)) = box36653_11_gram483_run0 := by decide +kernel

private theorem box36653_11_gram483_run : box36653_11_gram482_left.bind (run row36653Orientation.signs 7 0x40a6a685a0546052405165805480) = box36653_11_gram483_run0 :=
  box36653_11_gram483_run0_eq

def box36653_11_gram483 : Tree 11 := .close 7 0x40a6a685a0546052405165805480
private theorem box36653_11_gram483_checked : box36653_11_gram483.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram482_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram483_run (by decide +kernel)

private def box36653_11_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram482_right.bind (run row36653Orientation.signs 8 0x605265406520541040a6a68560a46584a054a083a64365436052405164a04380a36053606520541053a843a640a6a685a0836052a3606520))).map Grid.toRows)
private def box36653_11_gram484_run0 : Option (Grid 11) := box36653_11_gram484_run0Rows.map Grid.ofRows
private theorem box36653_11_gram484_run0_eq : (box36653_11_gram482_right.bind (run row36653Orientation.signs 8 0x605265406520541040a6a68560a46584a054a083a64365436052405164a04380a36053606520541053a843a640a6a685a0836052a3606520)) = box36653_11_gram484_run0 := by decide +kernel

private def box36653_11_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram484_run0.bind (run row36653Orientation.signs 8 0x605265406520541040a6a68560a46584a054a083a64365436052405164a04380a360536065205410))).map Grid.toRows)
private def box36653_11_gram484_run8 : Option (Grid 11) := box36653_11_gram484_run8Rows.map Grid.ofRows
private theorem box36653_11_gram484_run8_eq : (box36653_11_gram484_run0.bind (run row36653Orientation.signs 8 0x605265406520541040a6a68560a46584a054a083a64365436052405164a04380a360536065205410)) = box36653_11_gram484_run8 := by decide +kernel

private def box36653_11_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram484_run8.bind (run row36653Orientation.signs 8 0x605265406520541040a6a68560a46584a054a083a6436543))).map Grid.toRows)
private def box36653_11_gram484_run16 : Option (Grid 11) := box36653_11_gram484_run16Rows.map Grid.ofRows
private theorem box36653_11_gram484_run16_eq : (box36653_11_gram484_run8.bind (run row36653Orientation.signs 8 0x605265406520541040a6a68560a46584a054a083a6436543)) = box36653_11_gram484_run16 := by decide +kernel

private def box36653_11_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram484_run16.bind (run row36653Orientation.signs 4 0x6052654065205410))).map Grid.toRows)
private def box36653_11_gram484_run24 : Option (Grid 11) := box36653_11_gram484_run24Rows.map Grid.ofRows
private theorem box36653_11_gram484_run24_eq : (box36653_11_gram484_run16.bind (run row36653Orientation.signs 4 0x6052654065205410)) = box36653_11_gram484_run24 := by decide +kernel

private theorem box36653_11_gram484_run : box36653_11_gram482_right.bind (run row36653Orientation.signs 28 0x605265406520541040a6a68560a46584a054a083a64365436052405164a04380a36053606520541053a843a640a6a685a0836052a3606520) = box36653_11_gram484_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x605265406520541040a6a68560a46584a054a083a64365436052405164a04380a36053606520541053a843a640a6a685a0836052a3606520 box36653_11_gram484_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x605265406520541040a6a68560a46584a054a083a64365436052405164a04380a360536065205410 box36653_11_gram484_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x605265406520541040a6a68560a46584a054a083a6436543 box36653_11_gram484_run16_eq (box36653_11_gram484_run24_eq)))

def box36653_11_gram484 : Tree 11 := .close 28 0x605265406520541040a6a68560a46584a054a083a64365436052405164a04380a36053606520541053a843a640a6a685a0836052a3606520
private theorem box36653_11_gram484_checked : box36653_11_gram484.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram482_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram484_run (by decide +kernel)

def box36653_11_gram482 : Tree 11 := .split 29 0xa0836052a3606520a685a054605265205410a64360524051438065205410a0846052405165205410605240516520541040856052405165805480 5 8 (-124518222493662) box36653_11_gram483 box36653_11_gram484
private theorem box36653_11_gram482_checked : box36653_11_gram482.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram476_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram482_run box36653_11_gram482_left_eq box36653_11_gram482_right_eq box36653_11_gram483_checked box36653_11_gram484_checked

def box36653_11_gram476 : Tree 11 := .split 0 0x0 0 5 (174423483979417) box36653_11_gram477 box36653_11_gram482
private theorem box36653_11_gram476_checked : box36653_11_gram476.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram474_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram476_run box36653_11_gram476_left_eq box36653_11_gram476_right_eq box36653_11_gram477_checked box36653_11_gram482_checked

def box36653_11_gram474 : Tree 11 := .split 0 0x0 5 8 (-149470853236540) box36653_11_gram475 box36653_11_gram476
private theorem box36653_11_gram474_checked : box36653_11_gram474.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram473_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram474_run box36653_11_gram474_left_eq box36653_11_gram474_right_eq box36653_11_gram475_checked box36653_11_gram476_checked

private def box36653_11_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram473_right.bind (run row36653Orientation.signs 8 0x65206510614361526052438031806450815021508140652040855062805260524051658054808230))).map Grid.toRows)
private def box36653_11_gram485_run0 : Option (Grid 11) := box36653_11_gram485_run0Rows.map Grid.ofRows
private theorem box36653_11_gram485_run0_eq : (box36653_11_gram473_right.bind (run row36653Orientation.signs 8 0x65206510614361526052438031806450815021508140652040855062805260524051658054808230)) = box36653_11_gram485_run0 := by decide +kernel

private def box36653_11_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram485_run0.bind (run row36653Orientation.signs 8 0x652065106143615260524380318064508150215081406520))).map Grid.toRows)
private def box36653_11_gram485_run8 : Option (Grid 11) := box36653_11_gram485_run8Rows.map Grid.ofRows
private theorem box36653_11_gram485_run8_eq : (box36653_11_gram485_run0.bind (run row36653Orientation.signs 8 0x652065106143615260524380318064508150215081406520)) = box36653_11_gram485_run8 := by decide +kernel

private def box36653_11_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram485_run8.bind (run row36653Orientation.signs 4 0x6520651061436152))).map Grid.toRows)
private def box36653_11_gram485_run16 : Option (Grid 11) := box36653_11_gram485_run16Rows.map Grid.ofRows
private theorem box36653_11_gram485_run16_eq : (box36653_11_gram485_run8.bind (run row36653Orientation.signs 4 0x6520651061436152)) = box36653_11_gram485_run16 := by decide +kernel

private theorem box36653_11_gram485_run : box36653_11_gram473_right.bind (run row36653Orientation.signs 20 0x65206510614361526052438031806450815021508140652040855062805260524051658054808230) = box36653_11_gram485_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x65206510614361526052438031806450815021508140652040855062805260524051658054808230 box36653_11_gram485_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x652065106143615260524380318064508150215081406520 box36653_11_gram485_run8_eq (box36653_11_gram485_run16_eq))

def box36653_11_gram485 : Tree 11 := .close 20 0x65206510614361526052438031806450815021508140652040855062805260524051658054808230
private theorem box36653_11_gram485_checked : box36653_11_gram485.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram473_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram485_run (by decide +kernel)

def box36653_11_gram473 : Tree 11 := .split 1 0x4051 0 8 (149470853236539) box36653_11_gram474 box36653_11_gram485
theorem box36653_11_gram473_checked : box36653_11_gram473.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram419_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram473_run box36653_11_gram473_left_eq box36653_11_gram473_right_eq box36653_11_gram474_checked box36653_11_gram485_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
