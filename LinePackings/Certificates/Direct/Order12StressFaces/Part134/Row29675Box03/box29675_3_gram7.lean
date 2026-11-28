module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.Bounds

/-! # Gram checks for row 29675 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram6_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_3_gram7_run0 : Option (Grid 12) := box29675_3_gram7_run0Rows.map Grid.ofRows
private theorem box29675_3_gram7_run0_eq : (box29675_3_gram6_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_3_gram7_run0 := by decide +kernel

private theorem box29675_3_gram7_run : box29675_3_gram6_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_3_gram7_run0 :=
  box29675_3_gram7_run0_eq

private def box29675_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram7_run0 0 0 1 8 (-63937605559043) false).map Grid.toRows)
private def box29675_3_gram7_left : Option (Grid 12) := box29675_3_gram7_leftRows.map Grid.ofRows
private theorem box29675_3_gram7_left_eq : splitChild? row29675Orientation.signs box29675_3_gram7_run0 0 0 1 8 (-63937605559043) false = box29675_3_gram7_left := by decide +kernel

private def box29675_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram7_run0 0 0 1 8 (-63937605559043) true).map Grid.toRows)
private def box29675_3_gram7_right : Option (Grid 12) := box29675_3_gram7_rightRows.map Grid.ofRows
private theorem box29675_3_gram7_right_eq : splitChild? row29675Orientation.signs box29675_3_gram7_run0 0 0 1 8 (-63937605559043) true = box29675_3_gram7_right := by decide +kernel

private theorem box29675_3_gram8_run : box29675_3_gram7_left.bind (run row29675Orientation.signs 0 0x0) = box29675_3_gram7_left :=
  run_from_zero row29675Orientation.signs 0 box29675_3_gram7_left

private def box29675_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram7_left 0 0 0 8 (67434296973385) false).map Grid.toRows)
private def box29675_3_gram8_left : Option (Grid 12) := box29675_3_gram8_leftRows.map Grid.ofRows
private theorem box29675_3_gram8_left_eq : splitChild? row29675Orientation.signs box29675_3_gram7_left 0 0 0 8 (67434296973385) false = box29675_3_gram8_left := by decide +kernel

private def box29675_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram7_left 0 0 0 8 (67434296973385) true).map Grid.toRows)
private def box29675_3_gram8_right : Option (Grid 12) := box29675_3_gram8_rightRows.map Grid.ofRows
private theorem box29675_3_gram8_right_eq : splitChild? row29675Orientation.signs box29675_3_gram7_left 0 0 0 8 (67434296973385) true = box29675_3_gram8_right := by decide +kernel

private def box29675_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram8_left.bind (run row29675Orientation.signs 2 0x80728740))).map Grid.toRows)
private def box29675_3_gram9_run0 : Option (Grid 12) := box29675_3_gram9_run0Rows.map Grid.ofRows
private theorem box29675_3_gram9_run0_eq : (box29675_3_gram8_left.bind (run row29675Orientation.signs 2 0x80728740)) = box29675_3_gram9_run0 := by decide +kernel

private theorem box29675_3_gram9_run : box29675_3_gram8_left.bind (run row29675Orientation.signs 2 0x80728740) = box29675_3_gram9_run0 :=
  box29675_3_gram9_run0_eq

def box29675_3_gram9 : Tree 12 := .close 2 0x80728740
private theorem box29675_3_gram9_checked : box29675_3_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram9_run (by decide +kernel)

private def box29675_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram8_right.bind (run row29675Orientation.signs 3 0xa87487408720))).map Grid.toRows)
private def box29675_3_gram10_run0 : Option (Grid 12) := box29675_3_gram10_run0Rows.map Grid.ofRows
private theorem box29675_3_gram10_run0_eq : (box29675_3_gram8_right.bind (run row29675Orientation.signs 3 0xa87487408720)) = box29675_3_gram10_run0 := by decide +kernel

private theorem box29675_3_gram10_run : box29675_3_gram8_right.bind (run row29675Orientation.signs 3 0xa87487408720) = box29675_3_gram10_run0 :=
  box29675_3_gram10_run0_eq

private def box29675_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram10_run0 0 0 1 8 (-87492275760244) false).map Grid.toRows)
private def box29675_3_gram10_left : Option (Grid 12) := box29675_3_gram10_leftRows.map Grid.ofRows
private theorem box29675_3_gram10_left_eq : splitChild? row29675Orientation.signs box29675_3_gram10_run0 0 0 1 8 (-87492275760244) false = box29675_3_gram10_left := by decide +kernel

private def box29675_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram10_run0 0 0 1 8 (-87492275760244) true).map Grid.toRows)
private def box29675_3_gram10_right : Option (Grid 12) := box29675_3_gram10_rightRows.map Grid.ofRows
private theorem box29675_3_gram10_right_eq : splitChild? row29675Orientation.signs box29675_3_gram10_run0 0 0 1 8 (-87492275760244) true = box29675_3_gram10_right := by decide +kernel

private def box29675_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram10_left.bind (run row29675Orientation.signs 9 0xba40b0949541b485b1859782b89154819281))).map Grid.toRows)
private def box29675_3_gram11_run0 : Option (Grid 12) := box29675_3_gram11_run0Rows.map Grid.ofRows
private theorem box29675_3_gram11_run0_eq : (box29675_3_gram10_left.bind (run row29675Orientation.signs 9 0xba40b0949541b485b1859782b89154819281)) = box29675_3_gram11_run0 := by decide +kernel

private theorem box29675_3_gram11_run : box29675_3_gram10_left.bind (run row29675Orientation.signs 9 0xba40b0949541b485b1859782b89154819281) = box29675_3_gram11_run0 :=
  box29675_3_gram11_run0_eq

private def box29675_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram11_run0 0 0 0 8 (90406185272195) false).map Grid.toRows)
private def box29675_3_gram11_left : Option (Grid 12) := box29675_3_gram11_leftRows.map Grid.ofRows
private theorem box29675_3_gram11_left_eq : splitChild? row29675Orientation.signs box29675_3_gram11_run0 0 0 0 8 (90406185272195) false = box29675_3_gram11_left := by decide +kernel

private def box29675_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram11_run0 0 0 0 8 (90406185272195) true).map Grid.toRows)
private def box29675_3_gram11_right : Option (Grid 12) := box29675_3_gram11_rightRows.map Grid.ofRows
private theorem box29675_3_gram11_right_eq : splitChild? row29675Orientation.signs box29675_3_gram11_run0 0 0 0 8 (90406185272195) true = box29675_3_gram11_right := by decide +kernel

private def box29675_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram11_left.bind (run row29675Orientation.signs 29 0x70b5b075b0949074b06297b1b791b7819781b485b1857584718497a36072b8715021213087206087b7a671847082768073803280874087208310))).map Grid.toRows)
private def box29675_3_gram12_run0 : Option (Grid 12) := box29675_3_gram12_run0Rows.map Grid.ofRows
private theorem box29675_3_gram12_run0_eq : (box29675_3_gram11_left.bind (run row29675Orientation.signs 29 0x70b5b075b0949074b06297b1b791b7819781b485b1857584718497a36072b8715021213087206087b7a671847082768073803280874087208310)) = box29675_3_gram12_run0 := by decide +kernel

private theorem box29675_3_gram12_run : box29675_3_gram11_left.bind (run row29675Orientation.signs 29 0x70b5b075b0949074b06297b1b791b7819781b485b1857584718497a36072b8715021213087206087b7a671847082768073803280874087208310) = box29675_3_gram12_run0 :=
  box29675_3_gram12_run0_eq

def box29675_3_gram12 : Tree 12 := .close 29 0x70b5b075b0949074b06297b1b791b7819781b485b1857584718497a36072b8715021213087206087b7a671847082768073803280874087208310
private theorem box29675_3_gram12_checked : box29675_3_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram12_run (by decide +kernel)

private def box29675_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram11_right.bind (run row29675Orientation.signs 1 0x7680))).map Grid.toRows)
private def box29675_3_gram13_run0 : Option (Grid 12) := box29675_3_gram13_run0Rows.map Grid.ofRows
private theorem box29675_3_gram13_run0_eq : (box29675_3_gram11_right.bind (run row29675Orientation.signs 1 0x7680)) = box29675_3_gram13_run0 := by decide +kernel

private theorem box29675_3_gram13_run : box29675_3_gram11_right.bind (run row29675Orientation.signs 1 0x7680) = box29675_3_gram13_run0 :=
  box29675_3_gram13_run0_eq

private def box29675_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram13_run0 0 0 1 8 (-99269610860844) false).map Grid.toRows)
private def box29675_3_gram13_left : Option (Grid 12) := box29675_3_gram13_leftRows.map Grid.ofRows
private theorem box29675_3_gram13_left_eq : splitChild? row29675Orientation.signs box29675_3_gram13_run0 0 0 1 8 (-99269610860844) false = box29675_3_gram13_left := by decide +kernel

private def box29675_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram13_run0 0 0 1 8 (-99269610860844) true).map Grid.toRows)
private def box29675_3_gram13_right : Option (Grid 12) := box29675_3_gram13_rightRows.map Grid.ofRows
private theorem box29675_3_gram13_right_eq : splitChild? row29675Orientation.signs box29675_3_gram13_run0 0 0 1 8 (-99269610860844) true = box29675_3_gram13_right := by decide +kernel

private def box29675_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram13_left.bind (run row29675Orientation.signs 32 0x431040bab485b075b094b791b781b87150414031a4704350ba40974087407540b7a6b09497a375627352b052b891b851b4515341504140314350ba40a9407540b485b185b094758471846583b8915481438190815081872173808310))).map Grid.toRows)
private def box29675_3_gram14_run0 : Option (Grid 12) := box29675_3_gram14_run0Rows.map Grid.ofRows
private theorem box29675_3_gram14_run0_eq : (box29675_3_gram13_left.bind (run row29675Orientation.signs 32 0x431040bab485b075b094b791b781b87150414031a4704350ba40974087407540b7a6b09497a375627352b052b891b851b4515341504140314350ba40a9407540b485b185b094758471846583b8915481438190815081872173808310)) = box29675_3_gram14_run0 := by decide +kernel

private def box29675_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram14_run0.bind (run row29675Orientation.signs 14 0x431040bab485b075b094b791b781b87150414031a4704350ba409740))).map Grid.toRows)
private def box29675_3_gram14_run32 : Option (Grid 12) := box29675_3_gram14_run32Rows.map Grid.ofRows
private theorem box29675_3_gram14_run32_eq : (box29675_3_gram14_run0.bind (run row29675Orientation.signs 14 0x431040bab485b075b094b791b781b87150414031a4704350ba409740)) = box29675_3_gram14_run32 := by decide +kernel

private theorem box29675_3_gram14_run : box29675_3_gram13_left.bind (run row29675Orientation.signs 46 0x431040bab485b075b094b791b781b87150414031a4704350ba40974087407540b7a6b09497a375627352b052b891b851b4515341504140314350ba40a9407540b485b185b094758471846583b8915481438190815081872173808310) = box29675_3_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0x431040bab485b075b094b791b781b87150414031a4704350ba40974087407540b7a6b09497a375627352b052b891b851b4515341504140314350ba40a9407540b485b185b094758471846583b8915481438190815081872173808310 box29675_3_gram14_run0_eq (box29675_3_gram14_run32_eq)

def box29675_3_gram14 : Tree 12 := .close 46 0x431040bab485b075b094b791b781b87150414031a4704350ba40974087407540b7a6b09497a375627352b052b891b851b4515341504140314350ba40a9407540b485b185b094758471846583b8915481438190815081872173808310
private theorem box29675_3_gram14_checked : box29675_3_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram14_run (by decide +kernel)

private def box29675_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram13_right.bind (run row29675Orientation.signs 6 0x4350ba40b485958154815081))).map Grid.toRows)
private def box29675_3_gram15_run0 : Option (Grid 12) := box29675_3_gram15_run0Rows.map Grid.ofRows
private theorem box29675_3_gram15_run0_eq : (box29675_3_gram13_right.bind (run row29675Orientation.signs 6 0x4350ba40b485958154815081)) = box29675_3_gram15_run0 := by decide +kernel

private theorem box29675_3_gram15_run : box29675_3_gram13_right.bind (run row29675Orientation.signs 6 0x4350ba40b485958154815081) = box29675_3_gram15_run0 :=
  box29675_3_gram15_run0_eq

private def box29675_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram15_run0 0 0 0 8 (101892129421600) false).map Grid.toRows)
private def box29675_3_gram15_left : Option (Grid 12) := box29675_3_gram15_leftRows.map Grid.ofRows
private theorem box29675_3_gram15_left_eq : splitChild? row29675Orientation.signs box29675_3_gram15_run0 0 0 0 8 (101892129421600) false = box29675_3_gram15_left := by decide +kernel

private def box29675_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram15_run0 0 0 0 8 (101892129421600) true).map Grid.toRows)
private def box29675_3_gram15_right : Option (Grid 12) := box29675_3_gram15_rightRows.map Grid.ofRows
private theorem box29675_3_gram15_right_eq : splitChild? row29675Orientation.signs box29675_3_gram15_run0 0 0 0 8 (101892129421600) true = box29675_3_gram15_right := by decide +kernel

private def box29675_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram15_left.bind (run row29675Orientation.signs 31 0x95b7b7a6758497a37352b7819781b8715341a98076807380a870ba408740754087206087b7a6b09475847184508470824381408176803280874087208310))).map Grid.toRows)
private def box29675_3_gram16_run0 : Option (Grid 12) := box29675_3_gram16_run0Rows.map Grid.ofRows
private theorem box29675_3_gram16_run0_eq : (box29675_3_gram15_left.bind (run row29675Orientation.signs 31 0x95b7b7a6758497a37352b7819781b8715341a98076807380a870ba408740754087206087b7a6b09475847184508470824381408176803280874087208310)) = box29675_3_gram16_run0 := by decide +kernel

private theorem box29675_3_gram16_run : box29675_3_gram15_left.bind (run row29675Orientation.signs 31 0x95b7b7a6758497a37352b7819781b8715341a98076807380a870ba408740754087206087b7a6b09475847184508470824381408176803280874087208310) = box29675_3_gram16_run0 :=
  box29675_3_gram16_run0_eq

def box29675_3_gram16 : Tree 12 := .close 31 0x95b7b7a6758497a37352b7819781b8715341a98076807380a870ba408740754087206087b7a6b09475847184508470824381408176803280874087208310
private theorem box29675_3_gram16_checked : box29675_3_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram16_run (by decide +kernel)

private def box29675_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram15_right.bind (run row29675Orientation.signs 30 0xb0a4b074b781b081b485b185b891b871b1857184b871a4708740b7a6b18571847082b87176808740b7a64031ba40b094718443819081768087408310))).map Grid.toRows)
private def box29675_3_gram17_run0 : Option (Grid 12) := box29675_3_gram17_run0Rows.map Grid.ofRows
private theorem box29675_3_gram17_run0_eq : (box29675_3_gram15_right.bind (run row29675Orientation.signs 30 0xb0a4b074b781b081b485b185b891b871b1857184b871a4708740b7a6b18571847082b87176808740b7a64031ba40b094718443819081768087408310)) = box29675_3_gram17_run0 := by decide +kernel

private theorem box29675_3_gram17_run : box29675_3_gram15_right.bind (run row29675Orientation.signs 30 0xb0a4b074b781b081b485b185b891b871b1857184b871a4708740b7a6b18571847082b87176808740b7a64031ba40b094718443819081768087408310) = box29675_3_gram17_run0 :=
  box29675_3_gram17_run0_eq

def box29675_3_gram17 : Tree 12 := .close 30 0xb0a4b074b781b081b485b185b891b871b1857184b871a4708740b7a6b18571847082b87176808740b7a64031ba40b094718443819081768087408310
private theorem box29675_3_gram17_checked : box29675_3_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram17_run (by decide +kernel)

def box29675_3_gram15 : Tree 12 := .split 6 0x4350ba40b485958154815081 0 8 (101892129421600) box29675_3_gram16 box29675_3_gram17
private theorem box29675_3_gram15_checked : box29675_3_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram15_run box29675_3_gram15_left_eq box29675_3_gram15_right_eq box29675_3_gram16_checked box29675_3_gram17_checked

def box29675_3_gram13 : Tree 12 := .split 1 0x7680 1 8 (-99269610860844) box29675_3_gram14 box29675_3_gram15
private theorem box29675_3_gram13_checked : box29675_3_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram13_run box29675_3_gram13_left_eq box29675_3_gram13_right_eq box29675_3_gram14_checked box29675_3_gram15_checked

def box29675_3_gram11 : Tree 12 := .split 9 0xba40b0949541b485b1859782b89154819281 0 8 (90406185272195) box29675_3_gram12 box29675_3_gram13
private theorem box29675_3_gram11_checked : box29675_3_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram11_run box29675_3_gram11_left_eq box29675_3_gram11_right_eq box29675_3_gram12_checked box29675_3_gram13_checked

private theorem box29675_3_gram18_run : box29675_3_gram10_right.bind (run row29675Orientation.signs 0 0x0) = box29675_3_gram10_right :=
  run_from_zero row29675Orientation.signs 0 box29675_3_gram10_right

private def box29675_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram10_right 0 0 0 8 (90406185272195) false).map Grid.toRows)
private def box29675_3_gram18_left : Option (Grid 12) := box29675_3_gram18_leftRows.map Grid.ofRows
private theorem box29675_3_gram18_left_eq : splitChild? row29675Orientation.signs box29675_3_gram10_right 0 0 0 8 (90406185272195) false = box29675_3_gram18_left := by decide +kernel

private def box29675_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram10_right 0 0 0 8 (90406185272195) true).map Grid.toRows)
private def box29675_3_gram18_right : Option (Grid 12) := box29675_3_gram18_rightRows.map Grid.ofRows
private theorem box29675_3_gram18_right_eq : splitChild? row29675Orientation.signs box29675_3_gram10_right 0 0 0 8 (90406185272195) true = box29675_3_gram18_right := by decide +kernel

private def box29675_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram18_left.bind (run row29675Orientation.signs 18 0xa890a870871080a990a8a09871849081a980a87087408720a89390837082408187408310))).map Grid.toRows)
private def box29675_3_gram19_run0 : Option (Grid 12) := box29675_3_gram19_run0Rows.map Grid.ofRows
private theorem box29675_3_gram19_run0_eq : (box29675_3_gram18_left.bind (run row29675Orientation.signs 18 0xa890a870871080a990a8a09871849081a980a87087408720a89390837082408187408310)) = box29675_3_gram19_run0 := by decide +kernel

private theorem box29675_3_gram19_run : box29675_3_gram18_left.bind (run row29675Orientation.signs 18 0xa890a870871080a990a8a09871849081a980a87087408720a89390837082408187408310) = box29675_3_gram19_run0 :=
  box29675_3_gram19_run0_eq

def box29675_3_gram19 : Tree 12 := .close 18 0xa890a870871080a990a8a09871849081a980a87087408720a89390837082408187408310
private theorem box29675_3_gram19_checked : box29675_3_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram19_run (by decide +kernel)

private theorem box29675_3_gram20_run : box29675_3_gram18_right.bind (run row29675Orientation.signs 0 0x0) = box29675_3_gram18_right :=
  run_from_zero row29675Orientation.signs 0 box29675_3_gram18_right

private def box29675_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram18_right 0 0 1 8 (-75714940659644) false).map Grid.toRows)
private def box29675_3_gram20_left : Option (Grid 12) := box29675_3_gram20_leftRows.map Grid.ofRows
private theorem box29675_3_gram20_left_eq : splitChild? row29675Orientation.signs box29675_3_gram18_right 0 0 1 8 (-75714940659644) false = box29675_3_gram20_left := by decide +kernel

private def box29675_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram18_right 0 0 1 8 (-75714940659644) true).map Grid.toRows)
private def box29675_3_gram20_right : Option (Grid 12) := box29675_3_gram20_rightRows.map Grid.ofRows
private theorem box29675_3_gram20_right_eq : splitChild? row29675Orientation.signs box29675_3_gram18_right 0 0 1 8 (-75714940659644) true = box29675_3_gram20_right := by decide +kernel

private def box29675_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram20_left.bind (run row29675Orientation.signs 4 0xb4856182b8915481))).map Grid.toRows)
private def box29675_3_gram21_run0 : Option (Grid 12) := box29675_3_gram21_run0Rows.map Grid.ofRows
private theorem box29675_3_gram21_run0_eq : (box29675_3_gram20_left.bind (run row29675Orientation.signs 4 0xb4856182b8915481)) = box29675_3_gram21_run0 := by decide +kernel

private theorem box29675_3_gram21_run : box29675_3_gram20_left.bind (run row29675Orientation.signs 4 0xb4856182b8915481) = box29675_3_gram21_run0 :=
  box29675_3_gram21_run0_eq

private def box29675_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram21_run0 0 0 0 8 (101892129421600) false).map Grid.toRows)
private def box29675_3_gram21_left : Option (Grid 12) := box29675_3_gram21_leftRows.map Grid.ofRows
private theorem box29675_3_gram21_left_eq : splitChild? row29675Orientation.signs box29675_3_gram21_run0 0 0 0 8 (101892129421600) false = box29675_3_gram21_left := by decide +kernel

private def box29675_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram21_run0 0 0 0 8 (101892129421600) true).map Grid.toRows)
private def box29675_3_gram21_right : Option (Grid 12) := box29675_3_gram21_rightRows.map Grid.ofRows
private theorem box29675_3_gram21_right_eq : splitChild? row29675Orientation.signs box29675_3_gram21_run0 0 0 0 8 (101892129421600) true = box29675_3_gram21_right := by decide +kernel

private def box29675_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram21_left.bind (run row29675Orientation.signs 7 0xa480a470a084a8934081a8408310))).map Grid.toRows)
private def box29675_3_gram22_run0 : Option (Grid 12) := box29675_3_gram22_run0Rows.map Grid.ofRows
private theorem box29675_3_gram22_run0_eq : (box29675_3_gram21_left.bind (run row29675Orientation.signs 7 0xa480a470a084a8934081a8408310)) = box29675_3_gram22_run0 := by decide +kernel

private theorem box29675_3_gram22_run : box29675_3_gram21_left.bind (run row29675Orientation.signs 7 0xa480a470a084a8934081a8408310) = box29675_3_gram22_run0 :=
  box29675_3_gram22_run0_eq

def box29675_3_gram22 : Tree 12 := .close 7 0xa480a470a084a8934081a8408310
private theorem box29675_3_gram22_checked : box29675_3_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram22_run (by decide +kernel)

private def box29675_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram21_right.bind (run row29675Orientation.signs 32 0x21b6b2a5ba85a275b175758461848672b781b87187a075a076806480a280a54064a76087a5b6b7a6b185718470826572647287a07680a4804280a870a470ba408740b0947584a89340814251403187a04350a9402130a89361839083b253653243819081508132808310))).map Grid.toRows)
private def box29675_3_gram23_run0 : Option (Grid 12) := box29675_3_gram23_run0Rows.map Grid.ofRows
private theorem box29675_3_gram23_run0_eq : (box29675_3_gram21_right.bind (run row29675Orientation.signs 32 0x21b6b2a5ba85a275b175758461848672b781b87187a075a076806480a280a54064a76087a5b6b7a6b185718470826572647287a07680a4804280a870a470ba408740b0947584a89340814251403187a04350a9402130a89361839083b253653243819081508132808310)) = box29675_3_gram23_run0 := by decide +kernel

private def box29675_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram23_run0.bind (run row29675Orientation.signs 21 0x21b6b2a5ba85a275b175758461848672b781b87187a075a076806480a280a54064a76087a5b6b7a6b185))).map Grid.toRows)
private def box29675_3_gram23_run32 : Option (Grid 12) := box29675_3_gram23_run32Rows.map Grid.ofRows
private theorem box29675_3_gram23_run32_eq : (box29675_3_gram23_run0.bind (run row29675Orientation.signs 21 0x21b6b2a5ba85a275b175758461848672b781b87187a075a076806480a280a54064a76087a5b6b7a6b185)) = box29675_3_gram23_run32 := by decide +kernel

private theorem box29675_3_gram23_run : box29675_3_gram21_right.bind (run row29675Orientation.signs 53 0x21b6b2a5ba85a275b175758461848672b781b87187a075a076806480a280a54064a76087a5b6b7a6b185718470826572647287a07680a4804280a870a470ba408740b0947584a89340814251403187a04350a9402130a89361839083b253653243819081508132808310) = box29675_3_gram23_run32 :=
  run_from_eq row29675Orientation.signs 32 21 0x21b6b2a5ba85a275b175758461848672b781b87187a075a076806480a280a54064a76087a5b6b7a6b185718470826572647287a07680a4804280a870a470ba408740b0947584a89340814251403187a04350a9402130a89361839083b253653243819081508132808310 box29675_3_gram23_run0_eq (box29675_3_gram23_run32_eq)

def box29675_3_gram23 : Tree 12 := .close 53 0x21b6b2a5ba85a275b175758461848672b781b87187a075a076806480a280a54064a76087a5b6b7a6b185718470826572647287a07680a4804280a870a470ba408740b0947584a89340814251403187a04350a9402130a89361839083b253653243819081508132808310
private theorem box29675_3_gram23_checked : box29675_3_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram23_run (by decide +kernel)

def box29675_3_gram21 : Tree 12 := .split 4 0xb4856182b8915481 0 8 (101892129421600) box29675_3_gram22 box29675_3_gram23
private theorem box29675_3_gram21_checked : box29675_3_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram21_run box29675_3_gram21_left_eq box29675_3_gram21_right_eq box29675_3_gram22_checked box29675_3_gram23_checked

private def box29675_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram20_right.bind (run row29675Orientation.signs 17 0xa184a8938390a480a180a470a84090a4a893a0939081a470a94090a4908340818310))).map Grid.toRows)
private def box29675_3_gram24_run0 : Option (Grid 12) := box29675_3_gram24_run0Rows.map Grid.ofRows
private theorem box29675_3_gram24_run0_eq : (box29675_3_gram20_right.bind (run row29675Orientation.signs 17 0xa184a8938390a480a180a470a84090a4a893a0939081a470a94090a4908340818310)) = box29675_3_gram24_run0 := by decide +kernel

private theorem box29675_3_gram24_run : box29675_3_gram20_right.bind (run row29675Orientation.signs 17 0xa184a8938390a480a180a470a84090a4a893a0939081a470a94090a4908340818310) = box29675_3_gram24_run0 :=
  box29675_3_gram24_run0_eq

def box29675_3_gram24 : Tree 12 := .close 17 0xa184a8938390a480a180a470a84090a4a893a0939081a470a94090a4908340818310
private theorem box29675_3_gram24_checked : box29675_3_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram24_run (by decide +kernel)

def box29675_3_gram20 : Tree 12 := .split 0 0x0 1 8 (-75714940659644) box29675_3_gram21 box29675_3_gram24
private theorem box29675_3_gram20_checked : box29675_3_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram20_run box29675_3_gram20_left_eq box29675_3_gram20_right_eq box29675_3_gram21_checked box29675_3_gram24_checked

def box29675_3_gram18 : Tree 12 := .split 0 0x0 0 8 (90406185272195) box29675_3_gram19 box29675_3_gram20
private theorem box29675_3_gram18_checked : box29675_3_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram18_run box29675_3_gram18_left_eq box29675_3_gram18_right_eq box29675_3_gram19_checked box29675_3_gram20_checked

def box29675_3_gram10 : Tree 12 := .split 3 0xa87487408720 1 8 (-87492275760244) box29675_3_gram11 box29675_3_gram18
private theorem box29675_3_gram10_checked : box29675_3_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram10_run box29675_3_gram10_left_eq box29675_3_gram10_right_eq box29675_3_gram11_checked box29675_3_gram18_checked

def box29675_3_gram8 : Tree 12 := .split 0 0x0 0 8 (67434296973385) box29675_3_gram9 box29675_3_gram10
private theorem box29675_3_gram8_checked : box29675_3_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram8_run box29675_3_gram8_left_eq box29675_3_gram8_right_eq box29675_3_gram9_checked box29675_3_gram10_checked

private def box29675_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram7_right.bind (run row29675Orientation.signs 24 0xb895b485718481548054b891958154815021215087208154548181545481815454818154548181545481954181545481))).map Grid.toRows)
private def box29675_3_gram25_run0 : Option (Grid 12) := box29675_3_gram25_run0Rows.map Grid.ofRows
private theorem box29675_3_gram25_run0_eq : (box29675_3_gram7_right.bind (run row29675Orientation.signs 24 0xb895b485718481548054b891958154815021215087208154548181545481815454818154548181545481954181545481)) = box29675_3_gram25_run0 := by decide +kernel

private theorem box29675_3_gram25_run : box29675_3_gram7_right.bind (run row29675Orientation.signs 24 0xb895b485718481548054b891958154815021215087208154548181545481815454818154548181545481954181545481) = box29675_3_gram25_run0 :=
  box29675_3_gram25_run0_eq

private def box29675_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram25_run0 0 0 0 8 (70086883915482) false).map Grid.toRows)
private def box29675_3_gram25_left : Option (Grid 12) := box29675_3_gram25_leftRows.map Grid.ofRows
private theorem box29675_3_gram25_left_eq : splitChild? row29675Orientation.signs box29675_3_gram25_run0 0 0 0 8 (70086883915482) false = box29675_3_gram25_left := by decide +kernel

private def box29675_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram25_run0 0 0 0 8 (70086883915482) true).map Grid.toRows)
private def box29675_3_gram25_right : Option (Grid 12) := box29675_3_gram25_rightRows.map Grid.ofRows
private theorem box29675_3_gram25_right_eq : splitChild? row29675Orientation.signs box29675_3_gram25_run0 0 0 0 8 (70086883915482) true = box29675_3_gram25_right := by decide +kernel

private def box29675_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram25_left.bind (run row29675Orientation.signs 4 0x8741718087408720))).map Grid.toRows)
private def box29675_3_gram26_run0 : Option (Grid 12) := box29675_3_gram26_run0Rows.map Grid.ofRows
private theorem box29675_3_gram26_run0_eq : (box29675_3_gram25_left.bind (run row29675Orientation.signs 4 0x8741718087408720)) = box29675_3_gram26_run0 := by decide +kernel

private theorem box29675_3_gram26_run : box29675_3_gram25_left.bind (run row29675Orientation.signs 4 0x8741718087408720) = box29675_3_gram26_run0 :=
  box29675_3_gram26_run0_eq

def box29675_3_gram26 : Tree 12 := .close 4 0x8741718087408720
private theorem box29675_3_gram26_checked : box29675_3_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram26_run (by decide +kernel)

private def box29675_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram25_right.bind (run row29675Orientation.signs 32 0xb075b0a4b09475845084a093809390834051502187a08390a4802180a470a840874021303210b7a6b48590a4a893a09390837082508140817680a480a470ba40a940a840874021308310b895b48590a4b0945084a8748154a8939083b853958154814081328087408310))).map Grid.toRows)
private def box29675_3_gram27_run0 : Option (Grid 12) := box29675_3_gram27_run0Rows.map Grid.ofRows
private theorem box29675_3_gram27_run0_eq : (box29675_3_gram25_right.bind (run row29675Orientation.signs 32 0xb075b0a4b09475845084a093809390834051502187a08390a4802180a470a840874021303210b7a6b48590a4a893a09390837082508140817680a480a470ba40a940a840874021308310b895b48590a4b0945084a8748154a8939083b853958154814081328087408310)) = box29675_3_gram27_run0 := by decide +kernel

private def box29675_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram27_run0.bind (run row29675Orientation.signs 21 0xb075b0a4b09475845084a093809390834051502187a08390a4802180a470a840874021303210b7a6b485))).map Grid.toRows)
private def box29675_3_gram27_run32 : Option (Grid 12) := box29675_3_gram27_run32Rows.map Grid.ofRows
private theorem box29675_3_gram27_run32_eq : (box29675_3_gram27_run0.bind (run row29675Orientation.signs 21 0xb075b0a4b09475845084a093809390834051502187a08390a4802180a470a840874021303210b7a6b485)) = box29675_3_gram27_run32 := by decide +kernel

private theorem box29675_3_gram27_run : box29675_3_gram25_right.bind (run row29675Orientation.signs 53 0xb075b0a4b09475845084a093809390834051502187a08390a4802180a470a840874021303210b7a6b48590a4a893a09390837082508140817680a480a470ba40a940a840874021308310b895b48590a4b0945084a8748154a8939083b853958154814081328087408310) = box29675_3_gram27_run32 :=
  run_from_eq row29675Orientation.signs 32 21 0xb075b0a4b09475845084a093809390834051502187a08390a4802180a470a840874021303210b7a6b48590a4a893a09390837082508140817680a480a470ba40a940a840874021308310b895b48590a4b0945084a8748154a8939083b853958154814081328087408310 box29675_3_gram27_run0_eq (box29675_3_gram27_run32_eq)

def box29675_3_gram27 : Tree 12 := .close 53 0xb075b0a4b09475845084a093809390834051502187a08390a4802180a470a840874021303210b7a6b48590a4a893a09390837082508140817680a480a470ba40a940a840874021308310b895b48590a4b0945084a8748154a8939083b853958154814081328087408310
private theorem box29675_3_gram27_checked : box29675_3_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram27_run (by decide +kernel)

def box29675_3_gram25 : Tree 12 := .split 24 0xb895b485718481548054b891958154815021215087208154548181545481815454818154548181545481954181545481 0 8 (70086883915482) box29675_3_gram26 box29675_3_gram27
private theorem box29675_3_gram25_checked : box29675_3_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram25_run box29675_3_gram25_left_eq box29675_3_gram25_right_eq box29675_3_gram26_checked box29675_3_gram27_checked

def box29675_3_gram7 : Tree 12 := .split 1 0x6082 1 8 (-63937605559043) box29675_3_gram8 box29675_3_gram25
theorem box29675_3_gram7_checked : box29675_3_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram7_run box29675_3_gram7_left_eq box29675_3_gram7_right_eq box29675_3_gram8_checked box29675_3_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
