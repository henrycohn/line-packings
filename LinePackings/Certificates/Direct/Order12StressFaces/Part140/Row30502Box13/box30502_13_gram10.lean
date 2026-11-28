module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

/-! # Gram checks for row 30502 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520))).map Grid.toRows)
private def box30502_13_gram10_run0 : Option (Grid 12) := box30502_13_gram10_run0Rows.map Grid.ofRows
private theorem box30502_13_gram10_run0_eq : (box30502_13_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520)) = box30502_13_gram10_run0 := by decide +kernel

private theorem box30502_13_gram10_run : box30502_13_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520) = box30502_13_gram10_run0 :=
  box30502_13_gram10_run0_eq

private def box30502_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram10_run0 0 0 2 3 (92276533657368) false).map Grid.toRows)
private def box30502_13_gram10_left : Option (Grid 12) := box30502_13_gram10_leftRows.map Grid.ofRows
private theorem box30502_13_gram10_left_eq : splitChild? row30502Orientation.signs box30502_13_gram10_run0 0 0 2 3 (92276533657368) false = box30502_13_gram10_left := by decide +kernel

private def box30502_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram10_run0 0 0 2 3 (92276533657368) true).map Grid.toRows)
private def box30502_13_gram10_right : Option (Grid 12) := box30502_13_gram10_rightRows.map Grid.ofRows
private theorem box30502_13_gram10_right_eq : splitChild? row30502Orientation.signs box30502_13_gram10_run0 0 0 2 3 (92276533657368) true = box30502_13_gram10_right := by decide +kernel

private theorem box30502_13_gram11_run : box30502_13_gram10_left.bind (run row30502Orientation.signs 0 0x0) = box30502_13_gram10_left :=
  run_from_zero row30502Orientation.signs 0 box30502_13_gram10_left

private def box30502_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram10_left 0 0 0 5 (151660403630702) false).map Grid.toRows)
private def box30502_13_gram11_left : Option (Grid 12) := box30502_13_gram11_leftRows.map Grid.ofRows
private theorem box30502_13_gram11_left_eq : splitChild? row30502Orientation.signs box30502_13_gram10_left 0 0 0 5 (151660403630702) false = box30502_13_gram11_left := by decide +kernel

private def box30502_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram10_left 0 0 0 5 (151660403630702) true).map Grid.toRows)
private def box30502_13_gram11_right : Option (Grid 12) := box30502_13_gram11_rightRows.map Grid.ofRows
private theorem box30502_13_gram11_right_eq : splitChild? row30502Orientation.signs box30502_13_gram10_left 0 0 0 5 (151660403630702) true = box30502_13_gram11_right := by decide +kernel

private def box30502_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram11_left.bind (run row30502Orientation.signs 16 0xb0828032823032b880b2b2808260b320b082b051b18280626052816061502150))).map Grid.toRows)
private def box30502_13_gram12_run0 : Option (Grid 12) := box30502_13_gram12_run0Rows.map Grid.ofRows
private theorem box30502_13_gram12_run0_eq : (box30502_13_gram11_left.bind (run row30502Orientation.signs 16 0xb0828032823032b880b2b2808260b320b082b051b18280626052816061502150)) = box30502_13_gram12_run0 := by decide +kernel

private theorem box30502_13_gram12_run : box30502_13_gram11_left.bind (run row30502Orientation.signs 16 0xb0828032823032b880b2b2808260b320b082b051b18280626052816061502150) = box30502_13_gram12_run0 :=
  box30502_13_gram12_run0_eq

def box30502_13_gram12 : Tree 12 := .close 16 0xb0828032823032b880b2b2808260b320b082b051b18280626052816061502150
private theorem box30502_13_gram12_checked : box30502_13_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram12_run (by decide +kernel)

private def box30502_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram11_right.bind (run row30502Orientation.signs 10 0xb051b160b680b082b051b1826052816061502150))).map Grid.toRows)
private def box30502_13_gram13_run0 : Option (Grid 12) := box30502_13_gram13_run0Rows.map Grid.ofRows
private theorem box30502_13_gram13_run0_eq : (box30502_13_gram11_right.bind (run row30502Orientation.signs 10 0xb051b160b680b082b051b1826052816061502150)) = box30502_13_gram13_run0 := by decide +kernel

private theorem box30502_13_gram13_run : box30502_13_gram11_right.bind (run row30502Orientation.signs 10 0xb051b160b680b082b051b1826052816061502150) = box30502_13_gram13_run0 :=
  box30502_13_gram13_run0_eq

private def box30502_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram13_run0 0 0 2 3 (81510826731528) false).map Grid.toRows)
private def box30502_13_gram13_left : Option (Grid 12) := box30502_13_gram13_leftRows.map Grid.ofRows
private theorem box30502_13_gram13_left_eq : splitChild? row30502Orientation.signs box30502_13_gram13_run0 0 0 2 3 (81510826731528) false = box30502_13_gram13_left := by decide +kernel

private def box30502_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram13_run0 0 0 2 3 (81510826731528) true).map Grid.toRows)
private def box30502_13_gram13_right : Option (Grid 12) := box30502_13_gram13_rightRows.map Grid.ofRows
private theorem box30502_13_gram13_right_eq : splitChild? row30502Orientation.signs box30502_13_gram13_run0 0 0 2 3 (81510826731528) true = box30502_13_gram13_right := by decide +kernel

private def box30502_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram13_left.bind (run row30502Orientation.signs 5 0xb283b32032b8b283b320))).map Grid.toRows)
private def box30502_13_gram14_run0 : Option (Grid 12) := box30502_13_gram14_run0Rows.map Grid.ofRows
private theorem box30502_13_gram14_run0_eq : (box30502_13_gram13_left.bind (run row30502Orientation.signs 5 0xb283b32032b8b283b320)) = box30502_13_gram14_run0 := by decide +kernel

private theorem box30502_13_gram14_run : box30502_13_gram13_left.bind (run row30502Orientation.signs 5 0xb283b32032b8b283b320) = box30502_13_gram14_run0 :=
  box30502_13_gram14_run0_eq

def box30502_13_gram14 : Tree 12 := .close 5 0xb283b32032b8b283b320
private theorem box30502_13_gram14_checked : box30502_13_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram14_run (by decide +kernel)

private def box30502_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram13_right.bind (run row30502Orientation.signs 1 0xb320))).map Grid.toRows)
private def box30502_13_gram15_run0 : Option (Grid 12) := box30502_13_gram15_run0Rows.map Grid.ofRows
private theorem box30502_13_gram15_run0_eq : (box30502_13_gram13_right.bind (run row30502Orientation.signs 1 0xb320)) = box30502_13_gram15_run0 := by decide +kernel

private theorem box30502_13_gram15_run : box30502_13_gram13_right.bind (run row30502Orientation.signs 1 0xb320) = box30502_13_gram15_run0 :=
  box30502_13_gram15_run0_eq

private def box30502_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram15_run0 0 0 0 5 (161210333998180) false).map Grid.toRows)
private def box30502_13_gram15_left : Option (Grid 12) := box30502_13_gram15_leftRows.map Grid.ofRows
private theorem box30502_13_gram15_left_eq : splitChild? row30502Orientation.signs box30502_13_gram15_run0 0 0 0 5 (161210333998180) false = box30502_13_gram15_left := by decide +kernel

private def box30502_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram15_run0 0 0 0 5 (161210333998180) true).map Grid.toRows)
private def box30502_13_gram15_right : Option (Grid 12) := box30502_13_gram15_rightRows.map Grid.ofRows
private theorem box30502_13_gram15_right_eq : splitChild? row30502Orientation.signs box30502_13_gram15_run0 0 0 0 5 (161210333998180) true = box30502_13_gram15_right := by decide +kernel

private def box30502_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram15_left.bind (run row30502Orientation.signs 10 0xb382b32032b8b386b2656352b051b62121505320))).map Grid.toRows)
private def box30502_13_gram16_run0 : Option (Grid 12) := box30502_13_gram16_run0Rows.map Grid.ofRows
private theorem box30502_13_gram16_run0_eq : (box30502_13_gram15_left.bind (run row30502Orientation.signs 10 0xb382b32032b8b386b2656352b051b62121505320)) = box30502_13_gram16_run0 := by decide +kernel

private theorem box30502_13_gram16_run : box30502_13_gram15_left.bind (run row30502Orientation.signs 10 0xb382b32032b8b386b2656352b051b62121505320) = box30502_13_gram16_run0 :=
  box30502_13_gram16_run0_eq

def box30502_13_gram16 : Tree 12 := .close 10 0xb382b32032b8b386b2656352b051b62121505320
private theorem box30502_13_gram16_checked : box30502_13_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram16_run (by decide +kernel)

private def box30502_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram15_right.bind (run row30502Orientation.signs 17 0xb3828260b32032b8b386b265b06580b263526052b051b621b160b650615021505320))).map Grid.toRows)
private def box30502_13_gram17_run0 : Option (Grid 12) := box30502_13_gram17_run0Rows.map Grid.ofRows
private theorem box30502_13_gram17_run0_eq : (box30502_13_gram15_right.bind (run row30502Orientation.signs 17 0xb3828260b32032b8b386b265b06580b263526052b051b621b160b650615021505320)) = box30502_13_gram17_run0 := by decide +kernel

private theorem box30502_13_gram17_run : box30502_13_gram15_right.bind (run row30502Orientation.signs 17 0xb3828260b32032b8b386b265b06580b263526052b051b621b160b650615021505320) = box30502_13_gram17_run0 :=
  box30502_13_gram17_run0_eq

def box30502_13_gram17 : Tree 12 := .close 17 0xb3828260b32032b8b386b265b06580b263526052b051b621b160b650615021505320
private theorem box30502_13_gram17_checked : box30502_13_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram17_run (by decide +kernel)

def box30502_13_gram15 : Tree 12 := .split 1 0xb320 0 5 (161210333998180) box30502_13_gram16 box30502_13_gram17
private theorem box30502_13_gram15_checked : box30502_13_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram15_run box30502_13_gram15_left_eq box30502_13_gram15_right_eq box30502_13_gram16_checked box30502_13_gram17_checked

def box30502_13_gram13 : Tree 12 := .split 10 0xb051b160b680b082b051b1826052816061502150 2 3 (81510826731528) box30502_13_gram14 box30502_13_gram15
private theorem box30502_13_gram13_checked : box30502_13_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram13_run box30502_13_gram13_left_eq box30502_13_gram13_right_eq box30502_13_gram14_checked box30502_13_gram15_checked

def box30502_13_gram11 : Tree 12 := .split 0 0x0 0 5 (151660403630702) box30502_13_gram12 box30502_13_gram13
private theorem box30502_13_gram11_checked : box30502_13_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram11_run box30502_13_gram11_left_eq box30502_13_gram11_right_eq box30502_13_gram12_checked box30502_13_gram13_checked

private def box30502_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram10_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_13_gram18_run0 : Option (Grid 12) := box30502_13_gram18_run0Rows.map Grid.ofRows
private theorem box30502_13_gram18_run0_eq : (box30502_13_gram10_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_13_gram18_run0 := by decide +kernel

private theorem box30502_13_gram18_run : box30502_13_gram10_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_13_gram18_run0 :=
  box30502_13_gram18_run0_eq

private def box30502_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram18_run0 0 0 0 5 (151660403630702) false).map Grid.toRows)
private def box30502_13_gram18_left : Option (Grid 12) := box30502_13_gram18_leftRows.map Grid.ofRows
private theorem box30502_13_gram18_left_eq : splitChild? row30502Orientation.signs box30502_13_gram18_run0 0 0 0 5 (151660403630702) false = box30502_13_gram18_left := by decide +kernel

private def box30502_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram18_run0 0 0 0 5 (151660403630702) true).map Grid.toRows)
private def box30502_13_gram18_right : Option (Grid 12) := box30502_13_gram18_rightRows.map Grid.ofRows
private theorem box30502_13_gram18_right_eq : splitChild? row30502Orientation.signs box30502_13_gram18_run0 0 0 0 5 (151660403630702) true = box30502_13_gram18_right := by decide +kernel

private def box30502_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram18_left.bind (run row30502Orientation.signs 32 0x91209083986380b2b0826381b2803120908681b5809398636381b051856082608160216061506320312081b563959075b1828062905260528560816021505320))).map Grid.toRows)
private def box30502_13_gram19_run0 : Option (Grid 12) := box30502_13_gram19_run0Rows.map Grid.ofRows
private theorem box30502_13_gram19_run0_eq : (box30502_13_gram18_left.bind (run row30502Orientation.signs 32 0x91209083986380b2b0826381b2803120908681b5809398636381b051856082608160216061506320312081b563959075b1828062905260528560816021505320)) = box30502_13_gram19_run0 := by decide +kernel

private theorem box30502_13_gram19_run : box30502_13_gram18_left.bind (run row30502Orientation.signs 32 0x91209083986380b2b0826381b2803120908681b5809398636381b051856082608160216061506320312081b563959075b1828062905260528560816021505320) = box30502_13_gram19_run0 :=
  box30502_13_gram19_run0_eq

def box30502_13_gram19 : Tree 12 := .close 32 0x91209083986380b2b0826381b2803120908681b5809398636381b051856082608160216061506320312081b563959075b1828062905260528560816021505320
private theorem box30502_13_gram19_checked : box30502_13_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram19_run (by decide +kernel)

private def box30502_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram18_right.bind (run row30502Orientation.signs 13 0xb051b160b680b08261529052b0519253b1826052816021505320))).map Grid.toRows)
private def box30502_13_gram20_run0 : Option (Grid 12) := box30502_13_gram20_run0Rows.map Grid.ofRows
private theorem box30502_13_gram20_run0_eq : (box30502_13_gram18_right.bind (run row30502Orientation.signs 13 0xb051b160b680b08261529052b0519253b1826052816021505320)) = box30502_13_gram20_run0 := by decide +kernel

private theorem box30502_13_gram20_run : box30502_13_gram18_right.bind (run row30502Orientation.signs 13 0xb051b160b680b08261529052b0519253b1826052816021505320) = box30502_13_gram20_run0 :=
  box30502_13_gram20_run0_eq

private def box30502_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram20_run0 0 0 2 3 (103042240583208) false).map Grid.toRows)
private def box30502_13_gram20_left : Option (Grid 12) := box30502_13_gram20_leftRows.map Grid.ofRows
private theorem box30502_13_gram20_left_eq : splitChild? row30502Orientation.signs box30502_13_gram20_run0 0 0 2 3 (103042240583208) false = box30502_13_gram20_left := by decide +kernel

private def box30502_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram20_run0 0 0 2 3 (103042240583208) true).map Grid.toRows)
private def box30502_13_gram20_right : Option (Grid 12) := box30502_13_gram20_rightRows.map Grid.ofRows
private theorem box30502_13_gram20_right_eq : splitChild? row30502Orientation.signs box30502_13_gram20_run0 0 0 2 3 (103042240583208) true = box30502_13_gram20_right := by decide +kernel

private def box30502_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram20_left.bind (run row30502Orientation.signs 5 0xb68092537032b3205320))).map Grid.toRows)
private def box30502_13_gram21_run0 : Option (Grid 12) := box30502_13_gram21_run0Rows.map Grid.ofRows
private theorem box30502_13_gram21_run0_eq : (box30502_13_gram20_left.bind (run row30502Orientation.signs 5 0xb68092537032b3205320)) = box30502_13_gram21_run0 := by decide +kernel

private theorem box30502_13_gram21_run : box30502_13_gram20_left.bind (run row30502Orientation.signs 5 0xb68092537032b3205320) = box30502_13_gram21_run0 :=
  box30502_13_gram21_run0_eq

private def box30502_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram21_run0 0 0 0 5 (161210333998180) false).map Grid.toRows)
private def box30502_13_gram21_left : Option (Grid 12) := box30502_13_gram21_leftRows.map Grid.ofRows
private theorem box30502_13_gram21_left_eq : splitChild? row30502Orientation.signs box30502_13_gram21_run0 0 0 0 5 (161210333998180) false = box30502_13_gram21_left := by decide +kernel

private def box30502_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram21_run0 0 0 0 5 (161210333998180) true).map Grid.toRows)
private def box30502_13_gram21_right : Option (Grid 12) := box30502_13_gram21_rightRows.map Grid.ofRows
private theorem box30502_13_gram21_right_eq : splitChild? row30502Orientation.signs box30502_13_gram21_run0 0 0 0 5 (161210333998180) true = box30502_13_gram21_right := by decide +kernel

private def box30502_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram21_left.bind (run row30502Orientation.signs 26 0xb063b382b08280326381b680b2808260b3206320312081b5b2658093986380b2635290526052b051b6218560b160615021505320))).map Grid.toRows)
private def box30502_13_gram22_run0 : Option (Grid 12) := box30502_13_gram22_run0Rows.map Grid.ofRows
private theorem box30502_13_gram22_run0_eq : (box30502_13_gram21_left.bind (run row30502Orientation.signs 26 0xb063b382b08280326381b680b2808260b3206320312081b5b2658093986380b2635290526052b051b6218560b160615021505320)) = box30502_13_gram22_run0 := by decide +kernel

private theorem box30502_13_gram22_run : box30502_13_gram21_left.bind (run row30502Orientation.signs 26 0xb063b382b08280326381b680b2808260b3206320312081b5b2658093986380b2635290526052b051b6218560b160615021505320) = box30502_13_gram22_run0 :=
  box30502_13_gram22_run0_eq

def box30502_13_gram22 : Tree 12 := .close 26 0xb063b382b08280326381b680b2808260b3206320312081b5b2658093986380b2635290526052b051b6218560b160615021505320
private theorem box30502_13_gram22_checked : box30502_13_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram22_run (by decide +kernel)

private def box30502_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram21_right.bind (run row30502Orientation.signs 28 0xb083807380b2b382b082873270328761b051873187608260b1607160316061507620b32063b832b8b386b26581b263526052b62121505320))).map Grid.toRows)
private def box30502_13_gram23_run0 : Option (Grid 12) := box30502_13_gram23_run0Rows.map Grid.ofRows
private theorem box30502_13_gram23_run0_eq : (box30502_13_gram21_right.bind (run row30502Orientation.signs 28 0xb083807380b2b382b082873270328761b051873187608260b1607160316061507620b32063b832b8b386b26581b263526052b62121505320)) = box30502_13_gram23_run0 := by decide +kernel

private theorem box30502_13_gram23_run : box30502_13_gram21_right.bind (run row30502Orientation.signs 28 0xb083807380b2b382b082873270328761b051873187608260b1607160316061507620b32063b832b8b386b26581b263526052b62121505320) = box30502_13_gram23_run0 :=
  box30502_13_gram23_run0_eq

def box30502_13_gram23 : Tree 12 := .close 28 0xb083807380b2b382b082873270328761b051873187608260b1607160316061507620b32063b832b8b386b26581b263526052b62121505320
private theorem box30502_13_gram23_checked : box30502_13_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram23_run (by decide +kernel)

def box30502_13_gram21 : Tree 12 := .split 5 0xb68092537032b3205320 0 5 (161210333998180) box30502_13_gram22 box30502_13_gram23
private theorem box30502_13_gram21_checked : box30502_13_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram21_run box30502_13_gram21_left_eq box30502_13_gram21_right_eq box30502_13_gram22_checked box30502_13_gram23_checked

private def box30502_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram20_right.bind (run row30502Orientation.signs 30 0x2083807380b287327032b05182b0b280b160872032b8b365b082b05182b0b680b280b160b3208093b0829052b6808260809398639253703263205320))).map Grid.toRows)
private def box30502_13_gram24_run0 : Option (Grid 12) := box30502_13_gram24_run0Rows.map Grid.ofRows
private theorem box30502_13_gram24_run0_eq : (box30502_13_gram20_right.bind (run row30502Orientation.signs 30 0x2083807380b287327032b05182b0b280b160872032b8b365b082b05182b0b680b280b160b3208093b0829052b6808260809398639253703263205320)) = box30502_13_gram24_run0 := by decide +kernel

private theorem box30502_13_gram24_run : box30502_13_gram20_right.bind (run row30502Orientation.signs 30 0x2083807380b287327032b05182b0b280b160872032b8b365b082b05182b0b680b280b160b3208093b0829052b6808260809398639253703263205320) = box30502_13_gram24_run0 :=
  box30502_13_gram24_run0_eq

def box30502_13_gram24 : Tree 12 := .close 30 0x2083807380b287327032b05182b0b280b160872032b8b365b082b05182b0b680b280b160b3208093b0829052b6808260809398639253703263205320
private theorem box30502_13_gram24_checked : box30502_13_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram24_run (by decide +kernel)

def box30502_13_gram20 : Tree 12 := .split 13 0xb051b160b680b08261529052b0519253b1826052816021505320 2 3 (103042240583208) box30502_13_gram21 box30502_13_gram24
private theorem box30502_13_gram20_checked : box30502_13_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram20_run box30502_13_gram20_left_eq box30502_13_gram20_right_eq box30502_13_gram21_checked box30502_13_gram24_checked

def box30502_13_gram18 : Tree 12 := .split 1 0x7032 0 5 (151660403630702) box30502_13_gram19 box30502_13_gram20
private theorem box30502_13_gram18_checked : box30502_13_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram18_run box30502_13_gram18_left_eq box30502_13_gram18_right_eq box30502_13_gram19_checked box30502_13_gram20_checked

def box30502_13_gram10 : Tree 12 := .split 6 0x812081528560605221508520 2 3 (92276533657368) box30502_13_gram11 box30502_13_gram18
theorem box30502_13_gram10_checked : box30502_13_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram10_run box30502_13_gram10_left_eq box30502_13_gram10_right_eq box30502_13_gram11_checked box30502_13_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
