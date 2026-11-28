module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.Bounds

/-! # Gram checks for row 30502 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520))).map Grid.toRows)
private def box30502_14_gram10_run0 : Option (Grid 12) := box30502_14_gram10_run0Rows.map Grid.ofRows
private theorem box30502_14_gram10_run0_eq : (box30502_14_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520)) = box30502_14_gram10_run0 := by decide +kernel

private theorem box30502_14_gram10_run : box30502_14_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520) = box30502_14_gram10_run0 :=
  box30502_14_gram10_run0_eq

private def box30502_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram10_run0 0 0 2 3 (92612717514093) false).map Grid.toRows)
private def box30502_14_gram10_left : Option (Grid 12) := box30502_14_gram10_leftRows.map Grid.ofRows
private theorem box30502_14_gram10_left_eq : splitChild? row30502Orientation.signs box30502_14_gram10_run0 0 0 2 3 (92612717514093) false = box30502_14_gram10_left := by decide +kernel

private def box30502_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram10_run0 0 0 2 3 (92612717514093) true).map Grid.toRows)
private def box30502_14_gram10_right : Option (Grid 12) := box30502_14_gram10_rightRows.map Grid.ofRows
private theorem box30502_14_gram10_right_eq : splitChild? row30502Orientation.signs box30502_14_gram10_run0 0 0 2 3 (92612717514093) true = box30502_14_gram10_right := by decide +kernel

private theorem box30502_14_gram11_run : box30502_14_gram10_left.bind (run row30502Orientation.signs 0 0x0) = box30502_14_gram10_left :=
  run_from_zero row30502Orientation.signs 0 box30502_14_gram10_left

private def box30502_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram10_left 0 0 0 5 (152233888484568) false).map Grid.toRows)
private def box30502_14_gram11_left : Option (Grid 12) := box30502_14_gram11_leftRows.map Grid.ofRows
private theorem box30502_14_gram11_left_eq : splitChild? row30502Orientation.signs box30502_14_gram10_left 0 0 0 5 (152233888484568) false = box30502_14_gram11_left := by decide +kernel

private def box30502_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram10_left 0 0 0 5 (152233888484568) true).map Grid.toRows)
private def box30502_14_gram11_right : Option (Grid 12) := box30502_14_gram11_rightRows.map Grid.ofRows
private theorem box30502_14_gram11_right_eq : splitChild? row30502Orientation.signs box30502_14_gram10_left 0 0 0 5 (152233888484568) true = box30502_14_gram11_right := by decide +kernel

private def box30502_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram11_left.bind (run row30502Orientation.signs 16 0xb283b32032b8b265b682b680b280b320b082b0518260b1826052816061502150))).map Grid.toRows)
private def box30502_14_gram12_run0 : Option (Grid 12) := box30502_14_gram12_run0Rows.map Grid.ofRows
private theorem box30502_14_gram12_run0_eq : (box30502_14_gram11_left.bind (run row30502Orientation.signs 16 0xb283b32032b8b265b682b680b280b320b082b0518260b1826052816061502150)) = box30502_14_gram12_run0 := by decide +kernel

private theorem box30502_14_gram12_run : box30502_14_gram11_left.bind (run row30502Orientation.signs 16 0xb283b32032b8b265b682b680b280b320b082b0518260b1826052816061502150) = box30502_14_gram12_run0 :=
  box30502_14_gram12_run0_eq

def box30502_14_gram12 : Tree 12 := .close 16 0xb283b32032b8b265b682b680b280b320b082b0518260b1826052816061502150
private theorem box30502_14_gram12_checked : box30502_14_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box30502_14_gram12_run (by decide +kernel)

private def box30502_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram11_right.bind (run row30502Orientation.signs 12 0xb680b051b160b680b082b051b18263526052816021505320))).map Grid.toRows)
private def box30502_14_gram13_run0 : Option (Grid 12) := box30502_14_gram13_run0Rows.map Grid.ofRows
private theorem box30502_14_gram13_run0_eq : (box30502_14_gram11_right.bind (run row30502Orientation.signs 12 0xb680b051b160b680b082b051b18263526052816021505320)) = box30502_14_gram13_run0 := by decide +kernel

private theorem box30502_14_gram13_run : box30502_14_gram11_right.bind (run row30502Orientation.signs 12 0xb680b051b160b680b082b051b18263526052816021505320) = box30502_14_gram13_run0 :=
  box30502_14_gram13_run0_eq

private def box30502_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram13_run0 0 0 2 3 (81973658304862) false).map Grid.toRows)
private def box30502_14_gram13_left : Option (Grid 12) := box30502_14_gram13_leftRows.map Grid.ofRows
private theorem box30502_14_gram13_left_eq : splitChild? row30502Orientation.signs box30502_14_gram13_run0 0 0 2 3 (81973658304862) false = box30502_14_gram13_left := by decide +kernel

private def box30502_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram13_run0 0 0 2 3 (81973658304862) true).map Grid.toRows)
private def box30502_14_gram13_right : Option (Grid 12) := box30502_14_gram13_rightRows.map Grid.ofRows
private theorem box30502_14_gram13_right_eq : splitChild? row30502Orientation.signs box30502_14_gram13_run0 0 0 2 3 (81973658304862) true = box30502_14_gram13_right := by decide +kernel

private def box30502_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram13_left.bind (run row30502Orientation.signs 15 0xb32032b8b283b08380b2b3828032b230b32082b3b283b382b386b3206320))).map Grid.toRows)
private def box30502_14_gram14_run0 : Option (Grid 12) := box30502_14_gram14_run0Rows.map Grid.ofRows
private theorem box30502_14_gram14_run0_eq : (box30502_14_gram13_left.bind (run row30502Orientation.signs 15 0xb32032b8b283b08380b2b3828032b230b32082b3b283b382b386b3206320)) = box30502_14_gram14_run0 := by decide +kernel

private theorem box30502_14_gram14_run : box30502_14_gram13_left.bind (run row30502Orientation.signs 15 0xb32032b8b283b08380b2b3828032b230b32082b3b283b382b386b3206320) = box30502_14_gram14_run0 :=
  box30502_14_gram14_run0_eq

def box30502_14_gram14 : Tree 12 := .close 15 0xb32032b8b283b08380b2b3828032b230b32082b3b283b382b386b3206320
private theorem box30502_14_gram14_checked : box30502_14_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box30502_14_gram14_run (by decide +kernel)

private def box30502_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram13_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_14_gram15_run0 : Option (Grid 12) := box30502_14_gram15_run0Rows.map Grid.ofRows
private theorem box30502_14_gram15_run0_eq : (box30502_14_gram13_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_14_gram15_run0 := by decide +kernel

private theorem box30502_14_gram15_run : box30502_14_gram13_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_14_gram15_run0 :=
  box30502_14_gram15_run0_eq

private def box30502_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram15_run0 0 0 0 5 (161749810694224) false).map Grid.toRows)
private def box30502_14_gram15_left : Option (Grid 12) := box30502_14_gram15_leftRows.map Grid.ofRows
private theorem box30502_14_gram15_left_eq : splitChild? row30502Orientation.signs box30502_14_gram15_run0 0 0 0 5 (161749810694224) false = box30502_14_gram15_left := by decide +kernel

private def box30502_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram15_run0 0 0 0 5 (161749810694224) true).map Grid.toRows)
private def box30502_14_gram15_right : Option (Grid 12) := box30502_14_gram15_rightRows.map Grid.ofRows
private theorem box30502_14_gram15_right_eq : splitChild? row30502Orientation.signs box30502_14_gram15_run0 0 0 0 5 (161749810694224) true = box30502_14_gram15_right := by decide +kernel

private def box30502_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram15_left.bind (run row30502Orientation.signs 27 0x20b3b283b083807380b2b382b082873280328761826061507620b3207120b38681b5b26580b263526052b051b6218560b16021505320))).map Grid.toRows)
private def box30502_14_gram16_run0 : Option (Grid 12) := box30502_14_gram16_run0Rows.map Grid.ofRows
private theorem box30502_14_gram16_run0_eq : (box30502_14_gram15_left.bind (run row30502Orientation.signs 27 0x20b3b283b083807380b2b382b082873280328761826061507620b3207120b38681b5b26580b263526052b051b6218560b16021505320)) = box30502_14_gram16_run0 := by decide +kernel

private theorem box30502_14_gram16_run : box30502_14_gram15_left.bind (run row30502Orientation.signs 27 0x20b3b283b083807380b2b382b082873280328761826061507620b3207120b38681b5b26580b263526052b051b6218560b16021505320) = box30502_14_gram16_run0 :=
  box30502_14_gram16_run0_eq

def box30502_14_gram16 : Tree 12 := .close 27 0x20b3b283b083807380b2b382b082873280328761826061507620b3207120b38681b5b26580b263526052b051b6218560b16021505320
private theorem box30502_14_gram16_checked : box30502_14_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box30502_14_gram16_run (by decide +kernel)

private def box30502_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram15_right.bind (run row30502Orientation.signs 15 0xb32032b8b283b382b051b160b320b265b0656052b051b621b16061502150))).map Grid.toRows)
private def box30502_14_gram17_run0 : Option (Grid 12) := box30502_14_gram17_run0Rows.map Grid.ofRows
private theorem box30502_14_gram17_run0_eq : (box30502_14_gram15_right.bind (run row30502Orientation.signs 15 0xb32032b8b283b382b051b160b320b265b0656052b051b621b16061502150)) = box30502_14_gram17_run0 := by decide +kernel

private theorem box30502_14_gram17_run : box30502_14_gram15_right.bind (run row30502Orientation.signs 15 0xb32032b8b283b382b051b160b320b265b0656052b051b621b16061502150) = box30502_14_gram17_run0 :=
  box30502_14_gram17_run0_eq

def box30502_14_gram17 : Tree 12 := .close 15 0xb32032b8b283b382b051b160b320b265b0656052b051b621b16061502150
private theorem box30502_14_gram17_checked : box30502_14_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box30502_14_gram17_run (by decide +kernel)

def box30502_14_gram15 : Tree 12 := .split 1 0x7032 0 5 (161749810694224) box30502_14_gram16 box30502_14_gram17
private theorem box30502_14_gram15_checked : box30502_14_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram15_run box30502_14_gram15_left_eq box30502_14_gram15_right_eq box30502_14_gram16_checked box30502_14_gram17_checked

def box30502_14_gram13 : Tree 12 := .split 12 0xb680b051b160b680b082b051b18263526052816021505320 2 3 (81973658304862) box30502_14_gram14 box30502_14_gram15
private theorem box30502_14_gram13_checked : box30502_14_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram13_run box30502_14_gram13_left_eq box30502_14_gram13_right_eq box30502_14_gram14_checked box30502_14_gram15_checked

def box30502_14_gram11 : Tree 12 := .split 0 0x0 0 5 (152233888484568) box30502_14_gram12 box30502_14_gram13
private theorem box30502_14_gram11_checked : box30502_14_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box30502_14_gram11_run box30502_14_gram11_left_eq box30502_14_gram11_right_eq box30502_14_gram12_checked box30502_14_gram13_checked

private def box30502_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram10_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_14_gram18_run0 : Option (Grid 12) := box30502_14_gram18_run0Rows.map Grid.ofRows
private theorem box30502_14_gram18_run0_eq : (box30502_14_gram10_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_14_gram18_run0 := by decide +kernel

private theorem box30502_14_gram18_run : box30502_14_gram10_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_14_gram18_run0 :=
  box30502_14_gram18_run0_eq

private def box30502_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram18_run0 0 0 0 5 (152233888484568) false).map Grid.toRows)
private def box30502_14_gram18_left : Option (Grid 12) := box30502_14_gram18_leftRows.map Grid.ofRows
private theorem box30502_14_gram18_left_eq : splitChild? row30502Orientation.signs box30502_14_gram18_run0 0 0 0 5 (152233888484568) false = box30502_14_gram18_left := by decide +kernel

private def box30502_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram18_run0 0 0 0 5 (152233888484568) true).map Grid.toRows)
private def box30502_14_gram18_right : Option (Grid 12) := box30502_14_gram18_rightRows.map Grid.ofRows
private theorem box30502_14_gram18_right_eq : splitChild? row30502Orientation.signs box30502_14_gram18_run0 0 0 0 5 (152233888484568) true = box30502_14_gram18_right := by decide +kernel

private def box30502_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram18_left.bind (run row30502Orientation.signs 32 0xb3828230b32032b880939083986390b280b2b9826380b2808230b32092b68093986380b2b982b082b9326381b680b2808260b320908681b58093986380b2b0826381b05185608260816063203120b98681b56395b68590759253b18261529052605285608160615021505320))).map Grid.toRows)
private def box30502_14_gram19_run0 : Option (Grid 12) := box30502_14_gram19_run0Rows.map Grid.ofRows
private theorem box30502_14_gram19_run0_eq : (box30502_14_gram18_left.bind (run row30502Orientation.signs 32 0xb3828230b32032b880939083986390b280b2b9826380b2808230b32092b68093986380b2b982b082b9326381b680b2808260b320908681b58093986380b2b0826381b05185608260816063203120b98681b56395b68590759253b18261529052605285608160615021505320)) = box30502_14_gram19_run0 := by decide +kernel

private def box30502_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram19_run0.bind (run row30502Orientation.signs 22 0xb3828230b32032b880939083986390b280b2b9826380b2808230b32092b68093986380b2b982b082b9326381))).map Grid.toRows)
private def box30502_14_gram19_run32 : Option (Grid 12) := box30502_14_gram19_run32Rows.map Grid.ofRows
private theorem box30502_14_gram19_run32_eq : (box30502_14_gram19_run0.bind (run row30502Orientation.signs 22 0xb3828230b32032b880939083986390b280b2b9826380b2808230b32092b68093986380b2b982b082b9326381)) = box30502_14_gram19_run32 := by decide +kernel

private theorem box30502_14_gram19_run : box30502_14_gram18_left.bind (run row30502Orientation.signs 54 0xb3828230b32032b880939083986390b280b2b9826380b2808230b32092b68093986380b2b982b082b9326381b680b2808260b320908681b58093986380b2b0826381b05185608260816063203120b98681b56395b68590759253b18261529052605285608160615021505320) = box30502_14_gram19_run32 :=
  run_from_eq row30502Orientation.signs 32 22 0xb3828230b32032b880939083986390b280b2b9826380b2808230b32092b68093986380b2b982b082b9326381b680b2808260b320908681b58093986380b2b0826381b05185608260816063203120b98681b56395b68590759253b18261529052605285608160615021505320 box30502_14_gram19_run0_eq (box30502_14_gram19_run32_eq)

def box30502_14_gram19 : Tree 12 := .close 54 0xb3828230b32032b880939083986390b280b2b9826380b2808230b32092b68093986380b2b982b082b9326381b680b2808260b320908681b58093986380b2b0826381b05185608260816063203120b98681b56395b68590759253b18261529052605285608160615021505320
private theorem box30502_14_gram19_checked : box30502_14_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box30502_14_gram19_run (by decide +kernel)

private def box30502_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram18_right.bind (run row30502Orientation.signs 17 0xb680b051b160b680b08261529052b0512160549743759253b1826052816021505320))).map Grid.toRows)
private def box30502_14_gram20_run0 : Option (Grid 12) := box30502_14_gram20_run0Rows.map Grid.ofRows
private theorem box30502_14_gram20_run0_eq : (box30502_14_gram18_right.bind (run row30502Orientation.signs 17 0xb680b051b160b680b08261529052b0512160549743759253b1826052816021505320)) = box30502_14_gram20_run0 := by decide +kernel

private theorem box30502_14_gram20_run : box30502_14_gram18_right.bind (run row30502Orientation.signs 17 0xb680b051b160b680b08261529052b0512160549743759253b1826052816021505320) = box30502_14_gram20_run0 :=
  box30502_14_gram20_run0_eq

private def box30502_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram20_run0 0 0 2 3 (103251776723324) false).map Grid.toRows)
private def box30502_14_gram20_left : Option (Grid 12) := box30502_14_gram20_leftRows.map Grid.ofRows
private theorem box30502_14_gram20_left_eq : splitChild? row30502Orientation.signs box30502_14_gram20_run0 0 0 2 3 (103251776723324) false = box30502_14_gram20_left := by decide +kernel

private def box30502_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram20_run0 0 0 2 3 (103251776723324) true).map Grid.toRows)
private def box30502_14_gram20_right : Option (Grid 12) := box30502_14_gram20_rightRows.map Grid.ofRows
private theorem box30502_14_gram20_right_eq : splitChild? row30502Orientation.signs box30502_14_gram20_run0 0 0 2 3 (103251776723324) true = box30502_14_gram20_right := by decide +kernel

private theorem box30502_14_gram21_run : box30502_14_gram20_left.bind (run row30502Orientation.signs 0 0x0) = box30502_14_gram20_left :=
  run_from_zero row30502Orientation.signs 0 box30502_14_gram20_left

private def box30502_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram20_left 0 0 0 5 (161749810694224) false).map Grid.toRows)
private def box30502_14_gram21_left : Option (Grid 12) := box30502_14_gram21_leftRows.map Grid.ofRows
private theorem box30502_14_gram21_left_eq : splitChild? row30502Orientation.signs box30502_14_gram20_left 0 0 0 5 (161749810694224) false = box30502_14_gram21_left := by decide +kernel

private def box30502_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram20_left 0 0 0 5 (161749810694224) true).map Grid.toRows)
private def box30502_14_gram21_right : Option (Grid 12) := box30502_14_gram21_rightRows.map Grid.ofRows
private theorem box30502_14_gram21_right_eq : splitChild? row30502Orientation.signs box30502_14_gram20_left 0 0 0 5 (161749810694224) true = box30502_14_gram21_right := by decide +kernel

private def box30502_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram21_left.bind (run row30502Orientation.signs 12 0xb382b32032b8b386b265b6808260b650b32063206052b051))).map Grid.toRows)
private def box30502_14_gram22_run0 : Option (Grid 12) := box30502_14_gram22_run0Rows.map Grid.ofRows
private theorem box30502_14_gram22_run0_eq : (box30502_14_gram21_left.bind (run row30502Orientation.signs 12 0xb382b32032b8b386b265b6808260b650b32063206052b051)) = box30502_14_gram22_run0 := by decide +kernel

private theorem box30502_14_gram22_run : box30502_14_gram21_left.bind (run row30502Orientation.signs 12 0xb382b32032b8b386b265b6808260b650b32063206052b051) = box30502_14_gram22_run0 :=
  box30502_14_gram22_run0_eq

def box30502_14_gram22 : Tree 12 := .close 12 0xb382b32032b8b386b265b6808260b650b32063206052b051
private theorem box30502_14_gram22_checked : box30502_14_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box30502_14_gram22_run (by decide +kernel)

private def box30502_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram21_right.bind (run row30502Orientation.signs 23 0xb38232b0b230b32032b8b06582b3b683b283b382b051b1606150b3206320b386b265b06563526052b62121505320))).map Grid.toRows)
private def box30502_14_gram23_run0 : Option (Grid 12) := box30502_14_gram23_run0Rows.map Grid.ofRows
private theorem box30502_14_gram23_run0_eq : (box30502_14_gram21_right.bind (run row30502Orientation.signs 23 0xb38232b0b230b32032b8b06582b3b683b283b382b051b1606150b3206320b386b265b06563526052b62121505320)) = box30502_14_gram23_run0 := by decide +kernel

private theorem box30502_14_gram23_run : box30502_14_gram21_right.bind (run row30502Orientation.signs 23 0xb38232b0b230b32032b8b06582b3b683b283b382b051b1606150b3206320b386b265b06563526052b62121505320) = box30502_14_gram23_run0 :=
  box30502_14_gram23_run0_eq

def box30502_14_gram23 : Tree 12 := .close 23 0xb38232b0b230b32032b8b06582b3b683b283b382b051b1606150b3206320b386b265b06563526052b62121505320
private theorem box30502_14_gram23_checked : box30502_14_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box30502_14_gram23_run (by decide +kernel)

def box30502_14_gram21 : Tree 12 := .split 0 0x0 0 5 (161749810694224) box30502_14_gram22 box30502_14_gram23
private theorem box30502_14_gram21_checked : box30502_14_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box30502_14_gram21_run box30502_14_gram21_left_eq box30502_14_gram21_right_eq box30502_14_gram22_checked box30502_14_gram23_checked

private def box30502_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram20_right.bind (run row30502Orientation.signs 32 0x917571949174975374537532547175205320712074ba53b832b891b5b983b453b382b932543182b0b720b3204395b082b051543182b0b280b16043958093b08290525431b680439580939863925370325431632053203120))).map Grid.toRows)
private def box30502_14_gram24_run0 : Option (Grid 12) := box30502_14_gram24_run0Rows.map Grid.ofRows
private theorem box30502_14_gram24_run0_eq : (box30502_14_gram20_right.bind (run row30502Orientation.signs 32 0x917571949174975374537532547175205320712074ba53b832b891b5b983b453b382b932543182b0b720b3204395b082b051543182b0b280b16043958093b08290525431b680439580939863925370325431632053203120)) = box30502_14_gram24_run0 := by decide +kernel

private def box30502_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram24_run0.bind (run row30502Orientation.signs 12 0x917571949174975374537532547175205320712074ba53b8))).map Grid.toRows)
private def box30502_14_gram24_run32 : Option (Grid 12) := box30502_14_gram24_run32Rows.map Grid.ofRows
private theorem box30502_14_gram24_run32_eq : (box30502_14_gram24_run0.bind (run row30502Orientation.signs 12 0x917571949174975374537532547175205320712074ba53b8)) = box30502_14_gram24_run32 := by decide +kernel

private theorem box30502_14_gram24_run : box30502_14_gram20_right.bind (run row30502Orientation.signs 44 0x917571949174975374537532547175205320712074ba53b832b891b5b983b453b382b932543182b0b720b3204395b082b051543182b0b280b16043958093b08290525431b680439580939863925370325431632053203120) = box30502_14_gram24_run32 :=
  run_from_eq row30502Orientation.signs 32 12 0x917571949174975374537532547175205320712074ba53b832b891b5b983b453b382b932543182b0b720b3204395b082b051543182b0b280b16043958093b08290525431b680439580939863925370325431632053203120 box30502_14_gram24_run0_eq (box30502_14_gram24_run32_eq)

def box30502_14_gram24 : Tree 12 := .close 44 0x917571949174975374537532547175205320712074ba53b832b891b5b983b453b382b932543182b0b720b3204395b082b051543182b0b280b16043958093b08290525431b680439580939863925370325431632053203120
private theorem box30502_14_gram24_checked : box30502_14_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box30502_14_gram24_run (by decide +kernel)

def box30502_14_gram20 : Tree 12 := .split 17 0xb680b051b160b680b08261529052b0512160549743759253b1826052816021505320 2 3 (103251776723324) box30502_14_gram21 box30502_14_gram24
private theorem box30502_14_gram20_checked : box30502_14_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram20_run box30502_14_gram20_left_eq box30502_14_gram20_right_eq box30502_14_gram21_checked box30502_14_gram24_checked

def box30502_14_gram18 : Tree 12 := .split 1 0x7032 0 5 (152233888484568) box30502_14_gram19 box30502_14_gram20
private theorem box30502_14_gram18_checked : box30502_14_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram18_run box30502_14_gram18_left_eq box30502_14_gram18_right_eq box30502_14_gram19_checked box30502_14_gram20_checked

def box30502_14_gram10 : Tree 12 := .split 6 0x812081528560605221508520 2 3 (92612717514093) box30502_14_gram11 box30502_14_gram18
theorem box30502_14_gram10_checked : box30502_14_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box30502_14_gram10_run box30502_14_gram10_left_eq box30502_14_gram10_right_eq box30502_14_gram11_checked box30502_14_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
