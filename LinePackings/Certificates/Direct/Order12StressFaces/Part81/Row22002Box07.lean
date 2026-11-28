module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box22002_7_start : Option (Grid 12) := box22002_7_startRows.map Grid.ofRows
private theorem box22002_7_start_eq : (some (angleStart row22002Pattern row22002Cuts (207851678114774, 208221114021707))) = box22002_7_start := by decide +kernel

private def box22002_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_start.bind (run row22002Orientation.signs 19 0x213073b9a3b8b3a873a882a787b9a3b898b3b3a821533210a3b8b3a84351b3a9a3b8b3a85481))).map Grid.toRows)
private def box22002_7_gram0_run0 : Option (Grid 12) := box22002_7_gram0_run0Rows.map Grid.ofRows
private theorem box22002_7_gram0_run0_eq : (box22002_7_start.bind (run row22002Orientation.signs 19 0x213073b9a3b8b3a873a882a787b9a3b898b3b3a821533210a3b8b3a84351b3a9a3b8b3a85481)) = box22002_7_gram0_run0 := by decide +kernel

private theorem box22002_7_gram0_run : box22002_7_start.bind (run row22002Orientation.signs 19 0x213073b9a3b8b3a873a882a787b9a3b898b3b3a821533210a3b8b3a84351b3a9a3b8b3a85481) = box22002_7_gram0_run0 :=
  box22002_7_gram0_run0_eq

private def box22002_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram0_run0 0 0 1 6 (-116858542213403) false).map Grid.toRows)
private def box22002_7_gram0_left : Option (Grid 12) := box22002_7_gram0_leftRows.map Grid.ofRows
private theorem box22002_7_gram0_left_eq : splitChild? row22002Orientation.signs box22002_7_gram0_run0 0 0 1 6 (-116858542213403) false = box22002_7_gram0_left := by decide +kernel

private def box22002_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram0_run0 0 0 1 6 (-116858542213403) true).map Grid.toRows)
private def box22002_7_gram0_right : Option (Grid 12) := box22002_7_gram0_rightRows.map Grid.ofRows
private theorem box22002_7_gram0_right_eq : splitChild? row22002Orientation.signs box22002_7_gram0_run0 0 0 1 6 (-116858542213403) true = box22002_7_gram0_right := by decide +kernel

private def box22002_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram0_left.bind (run row22002Orientation.signs 20 0x21303210869321532130321021532130321021532130321021532130321098b32153634121303210))).map Grid.toRows)
private def box22002_7_gram1_run0 : Option (Grid 12) := box22002_7_gram1_run0Rows.map Grid.ofRows
private theorem box22002_7_gram1_run0_eq : (box22002_7_gram0_left.bind (run row22002Orientation.signs 20 0x21303210869321532130321021532130321021532130321021532130321098b32153634121303210)) = box22002_7_gram1_run0 := by decide +kernel

private theorem box22002_7_gram1_run : box22002_7_gram0_left.bind (run row22002Orientation.signs 20 0x21303210869321532130321021532130321021532130321021532130321098b32153634121303210) = box22002_7_gram1_run0 :=
  box22002_7_gram1_run0_eq

private def box22002_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram1_run0 0 0 1 6 (-162539828117555) false).map Grid.toRows)
private def box22002_7_gram1_left : Option (Grid 12) := box22002_7_gram1_leftRows.map Grid.ofRows
private theorem box22002_7_gram1_left_eq : splitChild? row22002Orientation.signs box22002_7_gram1_run0 0 0 1 6 (-162539828117555) false = box22002_7_gram1_left := by decide +kernel

private def box22002_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram1_run0 0 0 1 6 (-162539828117555) true).map Grid.toRows)
private def box22002_7_gram1_right : Option (Grid 12) := box22002_7_gram1_rightRows.map Grid.ofRows
private theorem box22002_7_gram1_right_eq : splitChild? row22002Orientation.signs box22002_7_gram1_run0 0 0 1 6 (-162539828117555) true = box22002_7_gram1_right := by decide +kernel

private def box22002_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram1_left.bind (run row22002Orientation.signs 1 0x6021))).map Grid.toRows)
private def box22002_7_gram2_run0 : Option (Grid 12) := box22002_7_gram2_run0Rows.map Grid.ofRows
private theorem box22002_7_gram2_run0_eq : (box22002_7_gram1_left.bind (run row22002Orientation.signs 1 0x6021)) = box22002_7_gram2_run0 := by decide +kernel

private theorem box22002_7_gram2_run : box22002_7_gram1_left.bind (run row22002Orientation.signs 1 0x6021) = box22002_7_gram2_run0 :=
  box22002_7_gram2_run0_eq

def box22002_7_gram2 : Tree 12 := .close 1 0x6021
private theorem box22002_7_gram2_checked : box22002_7_gram2.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box22002_7_gram2_run (by decide +kernel)

private def box22002_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram1_right.bind (run row22002Orientation.signs 2 0x82648641))).map Grid.toRows)
private def box22002_7_gram3_run0 : Option (Grid 12) := box22002_7_gram3_run0Rows.map Grid.ofRows
private theorem box22002_7_gram3_run0_eq : (box22002_7_gram1_right.bind (run row22002Orientation.signs 2 0x82648641)) = box22002_7_gram3_run0 := by decide +kernel

private theorem box22002_7_gram3_run : box22002_7_gram1_right.bind (run row22002Orientation.signs 2 0x82648641) = box22002_7_gram3_run0 :=
  box22002_7_gram3_run0_eq

private def box22002_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram3_run0 0 0 1 2 (85062988380822) false).map Grid.toRows)
private def box22002_7_gram3_left : Option (Grid 12) := box22002_7_gram3_leftRows.map Grid.ofRows
private theorem box22002_7_gram3_left_eq : splitChild? row22002Orientation.signs box22002_7_gram3_run0 0 0 1 2 (85062988380822) false = box22002_7_gram3_left := by decide +kernel

private def box22002_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram3_run0 0 0 1 2 (85062988380822) true).map Grid.toRows)
private def box22002_7_gram3_right : Option (Grid 12) := box22002_7_gram3_rightRows.map Grid.ofRows
private theorem box22002_7_gram3_right_eq : splitChild? row22002Orientation.signs box22002_7_gram3_run0 0 0 1 2 (85062988380822) true = box22002_7_gram3_right := by decide +kernel

private def box22002_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram3_left.bind (run row22002Orientation.signs 6 0x825385438243325154314321))).map Grid.toRows)
private def box22002_7_gram4_run0 : Option (Grid 12) := box22002_7_gram4_run0Rows.map Grid.ofRows
private theorem box22002_7_gram4_run0_eq : (box22002_7_gram3_left.bind (run row22002Orientation.signs 6 0x825385438243325154314321)) = box22002_7_gram4_run0 := by decide +kernel

private theorem box22002_7_gram4_run : box22002_7_gram3_left.bind (run row22002Orientation.signs 6 0x825385438243325154314321) = box22002_7_gram4_run0 :=
  box22002_7_gram4_run0_eq

def box22002_7_gram4 : Tree 12 := .close 6 0x825385438243325154314321
private theorem box22002_7_gram4_checked : box22002_7_gram4.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box22002_7_gram4_run (by decide +kernel)

private def box22002_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram3_right.bind (run row22002Orientation.signs 29 0x21a882a4a184a164816442a3a6938693a27343826372736284324281634182417321432121303210825343827162825153418241432121303210))).map Grid.toRows)
private def box22002_7_gram5_run0 : Option (Grid 12) := box22002_7_gram5_run0Rows.map Grid.ofRows
private theorem box22002_7_gram5_run0_eq : (box22002_7_gram3_right.bind (run row22002Orientation.signs 29 0x21a882a4a184a164816442a3a6938693a27343826372736284324281634182417321432121303210825343827162825153418241432121303210)) = box22002_7_gram5_run0 := by decide +kernel

private theorem box22002_7_gram5_run : box22002_7_gram3_right.bind (run row22002Orientation.signs 29 0x21a882a4a184a164816442a3a6938693a27343826372736284324281634182417321432121303210825343827162825153418241432121303210) = box22002_7_gram5_run0 :=
  box22002_7_gram5_run0_eq

def box22002_7_gram5 : Tree 12 := .close 29 0x21a882a4a184a164816442a3a6938693a27343826372736284324281634182417321432121303210825343827162825153418241432121303210
private theorem box22002_7_gram5_checked : box22002_7_gram5.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box22002_7_gram5_run (by decide +kernel)

def box22002_7_gram3 : Tree 12 := .split 2 0x82648641 1 2 (85062988380822) box22002_7_gram4 box22002_7_gram5
private theorem box22002_7_gram3_checked : box22002_7_gram3.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box22002_7_gram3_run box22002_7_gram3_left_eq box22002_7_gram3_right_eq box22002_7_gram4_checked box22002_7_gram5_checked

def box22002_7_gram1 : Tree 12 := .split 20 0x21303210869321532130321021532130321021532130321021532130321098b32153634121303210 1 6 (-162539828117555) box22002_7_gram2 box22002_7_gram3
private theorem box22002_7_gram1_checked : box22002_7_gram1.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22002_7_gram1_run box22002_7_gram1_left_eq box22002_7_gram1_right_eq box22002_7_gram2_checked box22002_7_gram3_checked

private def box22002_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram0_right.bind (run row22002Orientation.signs 9 0x213032102153213032102153321021303210))).map Grid.toRows)
private def box22002_7_gram6_run0 : Option (Grid 12) := box22002_7_gram6_run0Rows.map Grid.ofRows
private theorem box22002_7_gram6_run0_eq : (box22002_7_gram0_right.bind (run row22002Orientation.signs 9 0x213032102153213032102153321021303210)) = box22002_7_gram6_run0 := by decide +kernel

private theorem box22002_7_gram6_run : box22002_7_gram0_right.bind (run row22002Orientation.signs 9 0x213032102153213032102153321021303210) = box22002_7_gram6_run0 :=
  box22002_7_gram6_run0_eq

private def box22002_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram6_run0 0 0 1 6 (-71177256309251) false).map Grid.toRows)
private def box22002_7_gram6_left : Option (Grid 12) := box22002_7_gram6_leftRows.map Grid.ofRows
private theorem box22002_7_gram6_left_eq : splitChild? row22002Orientation.signs box22002_7_gram6_run0 0 0 1 6 (-71177256309251) false = box22002_7_gram6_left := by decide +kernel

private def box22002_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram6_run0 0 0 1 6 (-71177256309251) true).map Grid.toRows)
private def box22002_7_gram6_right : Option (Grid 12) := box22002_7_gram6_rightRows.map Grid.ofRows
private theorem box22002_7_gram6_right_eq : splitChild? row22002Orientation.signs box22002_7_gram6_run0 0 0 1 6 (-71177256309251) true = box22002_7_gram6_right := by decide +kernel

private theorem box22002_7_gram7_run : box22002_7_gram6_left.bind (run row22002Orientation.signs 0 0x0) = box22002_7_gram6_left :=
  run_from_zero row22002Orientation.signs 0 box22002_7_gram6_left

private def box22002_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram6_left 0 0 1 2 (85062988380822) false).map Grid.toRows)
private def box22002_7_gram7_left : Option (Grid 12) := box22002_7_gram7_leftRows.map Grid.ofRows
private theorem box22002_7_gram7_left_eq : splitChild? row22002Orientation.signs box22002_7_gram6_left 0 0 1 2 (85062988380822) false = box22002_7_gram7_left := by decide +kernel

private def box22002_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram6_left 0 0 1 2 (85062988380822) true).map Grid.toRows)
private def box22002_7_gram7_right : Option (Grid 12) := box22002_7_gram7_rightRows.map Grid.ofRows
private theorem box22002_7_gram7_right_eq : splitChild? row22002Orientation.signs box22002_7_gram6_left 0 0 1 2 (85062988380822) true = box22002_7_gram7_right := by decide +kernel

private def box22002_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram7_left.bind (run row22002Orientation.signs 7 0xa253a543a2435431532143213210))).map Grid.toRows)
private def box22002_7_gram8_run0 : Option (Grid 12) := box22002_7_gram8_run0Rows.map Grid.ofRows
private theorem box22002_7_gram8_run0_eq : (box22002_7_gram7_left.bind (run row22002Orientation.signs 7 0xa253a543a2435431532143213210)) = box22002_7_gram8_run0 := by decide +kernel

private theorem box22002_7_gram8_run : box22002_7_gram7_left.bind (run row22002Orientation.signs 7 0xa253a543a2435431532143213210) = box22002_7_gram8_run0 :=
  box22002_7_gram8_run0_eq

def box22002_7_gram8 : Tree 12 := .close 7 0xa253a543a2435431532143213210
private theorem box22002_7_gram8_checked : box22002_7_gram8.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box22002_7_gram8_run (by decide +kernel)

private def box22002_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram7_right.bind (run row22002Orientation.signs 32 0xa382a34242a882a4a2737362843282414231432163402130321073a97364438274628241423140314321213074203210706443824051634182415421432150212130321082537432543282515341432121303210))).map Grid.toRows)
private def box22002_7_gram9_run0 : Option (Grid 12) := box22002_7_gram9_run0Rows.map Grid.ofRows
private theorem box22002_7_gram9_run0_eq : (box22002_7_gram7_right.bind (run row22002Orientation.signs 32 0xa382a34242a882a4a2737362843282414231432163402130321073a97364438274628241423140314321213074203210706443824051634182415421432150212130321082537432543282515341432121303210)) = box22002_7_gram9_run0 := by decide +kernel

private def box22002_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram9_run0.bind (run row22002Orientation.signs 10 0xa382a34242a882a4a27373628432824142314321))).map Grid.toRows)
private def box22002_7_gram9_run32 : Option (Grid 12) := box22002_7_gram9_run32Rows.map Grid.ofRows
private theorem box22002_7_gram9_run32_eq : (box22002_7_gram9_run0.bind (run row22002Orientation.signs 10 0xa382a34242a882a4a27373628432824142314321)) = box22002_7_gram9_run32 := by decide +kernel

private theorem box22002_7_gram9_run : box22002_7_gram7_right.bind (run row22002Orientation.signs 42 0xa382a34242a882a4a2737362843282414231432163402130321073a97364438274628241423140314321213074203210706443824051634182415421432150212130321082537432543282515341432121303210) = box22002_7_gram9_run32 :=
  run_from_eq row22002Orientation.signs 32 10 0xa382a34242a882a4a2737362843282414231432163402130321073a97364438274628241423140314321213074203210706443824051634182415421432150212130321082537432543282515341432121303210 box22002_7_gram9_run0_eq (box22002_7_gram9_run32_eq)

def box22002_7_gram9 : Tree 12 := .close 42 0xa382a34242a882a4a2737362843282414231432163402130321073a97364438274628241423140314321213074203210706443824051634182415421432150212130321082537432543282515341432121303210
private theorem box22002_7_gram9_checked : box22002_7_gram9.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box22002_7_gram9_run (by decide +kernel)

def box22002_7_gram7 : Tree 12 := .split 0 0x0 1 2 (85062988380822) box22002_7_gram8 box22002_7_gram9
private theorem box22002_7_gram7_checked : box22002_7_gram7.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box22002_7_gram7_run box22002_7_gram7_left_eq box22002_7_gram7_right_eq box22002_7_gram8_checked box22002_7_gram9_checked

private def box22002_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram6_right.bind (run row22002Orientation.signs 2 0x43616310))).map Grid.toRows)
private def box22002_7_gram10_run0 : Option (Grid 12) := box22002_7_gram10_run0Rows.map Grid.ofRows
private theorem box22002_7_gram10_run0_eq : (box22002_7_gram6_right.bind (run row22002Orientation.signs 2 0x43616310)) = box22002_7_gram10_run0 := by decide +kernel

private theorem box22002_7_gram10_run : box22002_7_gram6_right.bind (run row22002Orientation.signs 2 0x43616310) = box22002_7_gram10_run0 :=
  box22002_7_gram10_run0_eq

private def box22002_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram10_run0 0 0 1 2 (85062988380822) false).map Grid.toRows)
private def box22002_7_gram10_left : Option (Grid 12) := box22002_7_gram10_leftRows.map Grid.ofRows
private theorem box22002_7_gram10_left_eq : splitChild? row22002Orientation.signs box22002_7_gram10_run0 0 0 1 2 (85062988380822) false = box22002_7_gram10_left := by decide +kernel

private def box22002_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_7_gram10_run0 0 0 1 2 (85062988380822) true).map Grid.toRows)
private def box22002_7_gram10_right : Option (Grid 12) := box22002_7_gram10_rightRows.map Grid.ofRows
private theorem box22002_7_gram10_right_eq : splitChild? row22002Orientation.signs box22002_7_gram10_run0 0 0 1 2 (85062988380822) true = box22002_7_gram10_right := by decide +kernel

private def box22002_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram10_left.bind (run row22002Orientation.signs 2 0x43213210))).map Grid.toRows)
private def box22002_7_gram11_run0 : Option (Grid 12) := box22002_7_gram11_run0Rows.map Grid.ofRows
private theorem box22002_7_gram11_run0_eq : (box22002_7_gram10_left.bind (run row22002Orientation.signs 2 0x43213210)) = box22002_7_gram11_run0 := by decide +kernel

private theorem box22002_7_gram11_run : box22002_7_gram10_left.bind (run row22002Orientation.signs 2 0x43213210) = box22002_7_gram11_run0 :=
  box22002_7_gram11_run0_eq

def box22002_7_gram11 : Tree 12 := .close 2 0x43213210
private theorem box22002_7_gram11_checked : box22002_7_gram11.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box22002_7_gram11_run (by decide +kernel)

private def box22002_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_7_gram10_right.bind (run row22002Orientation.signs 13 0x63213210219692a3a27391637362613263416321432121303210))).map Grid.toRows)
private def box22002_7_gram12_run0 : Option (Grid 12) := box22002_7_gram12_run0Rows.map Grid.ofRows
private theorem box22002_7_gram12_run0_eq : (box22002_7_gram10_right.bind (run row22002Orientation.signs 13 0x63213210219692a3a27391637362613263416321432121303210)) = box22002_7_gram12_run0 := by decide +kernel

private theorem box22002_7_gram12_run : box22002_7_gram10_right.bind (run row22002Orientation.signs 13 0x63213210219692a3a27391637362613263416321432121303210) = box22002_7_gram12_run0 :=
  box22002_7_gram12_run0_eq

def box22002_7_gram12 : Tree 12 := .close 13 0x63213210219692a3a27391637362613263416321432121303210
private theorem box22002_7_gram12_checked : box22002_7_gram12.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box22002_7_gram12_run (by decide +kernel)

def box22002_7_gram10 : Tree 12 := .split 2 0x43616310 1 2 (85062988380822) box22002_7_gram11 box22002_7_gram12
private theorem box22002_7_gram10_checked : box22002_7_gram10.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box22002_7_gram10_run box22002_7_gram10_left_eq box22002_7_gram10_right_eq box22002_7_gram11_checked box22002_7_gram12_checked

def box22002_7_gram6 : Tree 12 := .split 9 0x213032102153213032102153321021303210 1 6 (-71177256309251) box22002_7_gram7 box22002_7_gram10
private theorem box22002_7_gram6_checked : box22002_7_gram6.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22002_7_gram6_run box22002_7_gram6_left_eq box22002_7_gram6_right_eq box22002_7_gram7_checked box22002_7_gram10_checked

def box22002_7_gram0 : Tree 12 := .split 19 0x213073b9a3b8b3a873a882a787b9a3b898b3b3a821533210a3b8b3a84351b3a9a3b8b3a85481 1 6 (-116858542213403) box22002_7_gram1 box22002_7_gram6
private theorem box22002_7_gram0_checked : box22002_7_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_7_start = true :=
  Tree.checkToFrom_split_eq box22002_7_gram0_run box22002_7_gram0_left_eq box22002_7_gram0_right_eq box22002_7_gram1_checked box22002_7_gram6_checked

def box22002_7 : CoherenceTree 12 := .box box22002_7_gram0

theorem box22002_7_checked : box22002_7.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22002_7_gram0)
    box22002_7_start_eq box22002_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
