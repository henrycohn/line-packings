module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box06.Bounds

/-! # Gram checks for row 21891 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram0_left.bind (run row21891Orientation.signs 4 0x2130321021302153))).map Grid.toRows)
private def box21891_6_gram1_run0 : Option (Grid 12) := box21891_6_gram1_run0Rows.map Grid.ofRows
private theorem box21891_6_gram1_run0_eq : (box21891_6_gram0_left.bind (run row21891Orientation.signs 4 0x2130321021302153)) = box21891_6_gram1_run0 := by decide +kernel

private theorem box21891_6_gram1_run : box21891_6_gram0_left.bind (run row21891Orientation.signs 4 0x2130321021302153) = box21891_6_gram1_run0 :=
  box21891_6_gram1_run0_eq

private def box21891_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram1_run0 0 0 1 2 (81234017000083) false).map Grid.toRows)
private def box21891_6_gram1_left : Option (Grid 12) := box21891_6_gram1_leftRows.map Grid.ofRows
private theorem box21891_6_gram1_left_eq : splitChild? row21891Orientation.signs box21891_6_gram1_run0 0 0 1 2 (81234017000083) false = box21891_6_gram1_left := by decide +kernel

private def box21891_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram1_run0 0 0 1 2 (81234017000083) true).map Grid.toRows)
private def box21891_6_gram1_right : Option (Grid 12) := box21891_6_gram1_rightRows.map Grid.ofRows
private theorem box21891_6_gram1_right_eq : splitChild? row21891Orientation.signs box21891_6_gram1_run0 0 0 1 2 (81234017000083) true = box21891_6_gram1_right := by decide +kernel

private def box21891_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram1_left.bind (run row21891Orientation.signs 15 0xa240a142a0512153a1425321321021537051532150213210215332102153))).map Grid.toRows)
private def box21891_6_gram2_run0 : Option (Grid 12) := box21891_6_gram2_run0Rows.map Grid.ofRows
private theorem box21891_6_gram2_run0_eq : (box21891_6_gram1_left.bind (run row21891Orientation.signs 15 0xa240a142a0512153a1425321321021537051532150213210215332102153)) = box21891_6_gram2_run0 := by decide +kernel

private theorem box21891_6_gram2_run : box21891_6_gram1_left.bind (run row21891Orientation.signs 15 0xa240a142a0512153a1425321321021537051532150213210215332102153) = box21891_6_gram2_run0 :=
  box21891_6_gram2_run0_eq

private def box21891_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram2_run0 0 0 2 4 (-136888650284867) false).map Grid.toRows)
private def box21891_6_gram2_left : Option (Grid 12) := box21891_6_gram2_leftRows.map Grid.ofRows
private theorem box21891_6_gram2_left_eq : splitChild? row21891Orientation.signs box21891_6_gram2_run0 0 0 2 4 (-136888650284867) false = box21891_6_gram2_left := by decide +kernel

private def box21891_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram2_run0 0 0 2 4 (-136888650284867) true).map Grid.toRows)
private def box21891_6_gram2_right : Option (Grid 12) := box21891_6_gram2_rightRows.map Grid.ofRows
private theorem box21891_6_gram2_right_eq : splitChild? row21891Orientation.signs box21891_6_gram2_run0 0 0 2 4 (-136888650284867) true = box21891_6_gram2_right := by decide +kernel

private def box21891_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram2_left.bind (run row21891Orientation.signs 7 0x10a55042543143a2a042a321a240))).map Grid.toRows)
private def box21891_6_gram3_run0 : Option (Grid 12) := box21891_6_gram3_run0Rows.map Grid.ofRows
private theorem box21891_6_gram3_run0_eq : (box21891_6_gram2_left.bind (run row21891Orientation.signs 7 0x10a55042543143a2a042a321a240)) = box21891_6_gram3_run0 := by decide +kernel

private theorem box21891_6_gram3_run : box21891_6_gram2_left.bind (run row21891Orientation.signs 7 0x10a55042543143a2a042a321a240) = box21891_6_gram3_run0 :=
  box21891_6_gram3_run0_eq

def box21891_6_gram3 : Tree 12 := .close 7 0x10a55042543143a2a042a321a240
private theorem box21891_6_gram3_checked : box21891_6_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram3_run (by decide +kernel)

private def box21891_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram2_right.bind (run row21891Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21891_6_gram4_run0 : Option (Grid 12) := box21891_6_gram4_run0Rows.map Grid.ofRows
private theorem box21891_6_gram4_run0_eq : (box21891_6_gram2_right.bind (run row21891Orientation.signs 1 0x7642)) = box21891_6_gram4_run0 := by decide +kernel

private theorem box21891_6_gram4_run : box21891_6_gram2_right.bind (run row21891Orientation.signs 1 0x7642) = box21891_6_gram4_run0 :=
  box21891_6_gram4_run0_eq

private def box21891_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram4_run0 0 0 1 2 (65765476617126) false).map Grid.toRows)
private def box21891_6_gram4_left : Option (Grid 12) := box21891_6_gram4_leftRows.map Grid.ofRows
private theorem box21891_6_gram4_left_eq : splitChild? row21891Orientation.signs box21891_6_gram4_run0 0 0 1 2 (65765476617126) false = box21891_6_gram4_left := by decide +kernel

private def box21891_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram4_run0 0 0 1 2 (65765476617126) true).map Grid.toRows)
private def box21891_6_gram4_right : Option (Grid 12) := box21891_6_gram4_rightRows.map Grid.ofRows
private theorem box21891_6_gram4_right_eq : splitChild? row21891Orientation.signs box21891_6_gram4_run0 0 0 1 2 (65765476617126) true = box21891_6_gram4_right := by decide +kernel

private def box21891_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram4_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_6_gram5_run0 : Option (Grid 12) := box21891_6_gram5_run0Rows.map Grid.ofRows
private theorem box21891_6_gram5_run0_eq : (box21891_6_gram4_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_6_gram5_run0 := by decide +kernel

private theorem box21891_6_gram5_run : box21891_6_gram4_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_6_gram5_run0 :=
  box21891_6_gram5_run0_eq

def box21891_6_gram5 : Tree 12 := .close 2 0x31203251
private theorem box21891_6_gram5_checked : box21891_6_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram5_run (by decide +kernel)

private def box21891_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram4_right.bind (run row21891Orientation.signs 32 0xb6a9a732a960a940a674a2536072a732a821a32194607064a253403143a26072a3217064a253a0514031a32143726072a1428271732153214321702150213210))).map Grid.toRows)
private def box21891_6_gram6_run0 : Option (Grid 12) := box21891_6_gram6_run0Rows.map Grid.ofRows
private theorem box21891_6_gram6_run0_eq : (box21891_6_gram4_right.bind (run row21891Orientation.signs 32 0xb6a9a732a960a940a674a2536072a732a821a32194607064a253403143a26072a3217064a253a0514031a32143726072a1428271732153214321702150213210)) = box21891_6_gram6_run0 := by decide +kernel

private theorem box21891_6_gram6_run : box21891_6_gram4_right.bind (run row21891Orientation.signs 32 0xb6a9a732a960a940a674a2536072a732a821a32194607064a253403143a26072a3217064a253a0514031a32143726072a1428271732153214321702150213210) = box21891_6_gram6_run0 :=
  box21891_6_gram6_run0_eq

private def box21891_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram6_run0 0 0 2 4 (-121560923287353) false).map Grid.toRows)
private def box21891_6_gram6_left : Option (Grid 12) := box21891_6_gram6_leftRows.map Grid.ofRows
private theorem box21891_6_gram6_left_eq : splitChild? row21891Orientation.signs box21891_6_gram6_run0 0 0 2 4 (-121560923287353) false = box21891_6_gram6_left := by decide +kernel

private def box21891_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram6_run0 0 0 2 4 (-121560923287353) true).map Grid.toRows)
private def box21891_6_gram6_right : Option (Grid 12) := box21891_6_gram6_rightRows.map Grid.ofRows
private theorem box21891_6_gram6_right_eq : splitChild? row21891Orientation.signs box21891_6_gram6_run0 0 0 2 4 (-121560923287353) true = box21891_6_gram6_right := by decide +kernel

private def box21891_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram6_left.bind (run row21891Orientation.signs 32 0xb6a0b69090bab0a6b086a6748693b083b3a263a263726072a732803298718671a051983173217021a96097609160b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a241a3214321a240))).map Grid.toRows)
private def box21891_6_gram7_run0 : Option (Grid 12) := box21891_6_gram7_run0Rows.map Grid.ofRows
private theorem box21891_6_gram7_run0_eq : (box21891_6_gram6_left.bind (run row21891Orientation.signs 32 0xb6a0b69090bab0a6b086a6748693b083b3a263a263726072a732803298718671a051983173217021a96097609160b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a241a3214321a240)) = box21891_6_gram7_run0 := by decide +kernel

private def box21891_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram7_run0.bind (run row21891Orientation.signs 16 0xb6a0b69090bab0a6b086a6748693b083b3a263a263726072a732803298718671))).map Grid.toRows)
private def box21891_6_gram7_run32 : Option (Grid 12) := box21891_6_gram7_run32Rows.map Grid.ofRows
private theorem box21891_6_gram7_run32_eq : (box21891_6_gram7_run0.bind (run row21891Orientation.signs 16 0xb6a0b69090bab0a6b086a6748693b083b3a263a263726072a732803298718671)) = box21891_6_gram7_run32 := by decide +kernel

private theorem box21891_6_gram7_run : box21891_6_gram6_left.bind (run row21891Orientation.signs 48 0xb6a0b69090bab0a6b086a6748693b083b3a263a263726072a732803298718671a051983173217021a96097609160b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a241a3214321a240) = box21891_6_gram7_run32 :=
  run_from_eq row21891Orientation.signs 32 16 0xb6a0b69090bab0a6b086a6748693b083b3a263a263726072a732803298718671a051983173217021a96097609160b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a241a3214321a240 box21891_6_gram7_run0_eq (box21891_6_gram7_run32_eq)

def box21891_6_gram7 : Tree 12 := .close 48 0xb6a0b69090bab0a6b086a6748693b083b3a263a263726072a732803298718671a051983173217021a96097609160b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a241a3214321a240
private theorem box21891_6_gram7_checked : box21891_6_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram7_run (by decide +kernel)

private def box21891_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram6_right.bind (run row21891Orientation.signs 32 0x907697819871916098baa8b9a9b8918390839781a8219721a960986098baa8b9869392839163617260728032987186718271a8217021a960976098baa8b971a4706461726072a7629871827198617021a960976071a4a6749764706491638672637261726072a7627642a0427042))).map Grid.toRows)
private def box21891_6_gram8_run0 : Option (Grid 12) := box21891_6_gram8_run0Rows.map Grid.ofRows
private theorem box21891_6_gram8_run0_eq : (box21891_6_gram6_right.bind (run row21891Orientation.signs 32 0x907697819871916098baa8b9a9b8918390839781a8219721a960986098baa8b9869392839163617260728032987186718271a8217021a960976098baa8b971a4706461726072a7629871827198617021a960976071a4a6749764706491638672637261726072a7627642a0427042)) = box21891_6_gram8_run0 := by decide +kernel

private def box21891_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram8_run0.bind (run row21891Orientation.signs 23 0x907697819871916098baa8b9a9b8918390839781a8219721a960986098baa8b98693928391636172607280329871))).map Grid.toRows)
private def box21891_6_gram8_run32 : Option (Grid 12) := box21891_6_gram8_run32Rows.map Grid.ofRows
private theorem box21891_6_gram8_run32_eq : (box21891_6_gram8_run0.bind (run row21891Orientation.signs 23 0x907697819871916098baa8b9a9b8918390839781a8219721a960986098baa8b98693928391636172607280329871)) = box21891_6_gram8_run32 := by decide +kernel

private theorem box21891_6_gram8_run : box21891_6_gram6_right.bind (run row21891Orientation.signs 55 0x907697819871916098baa8b9a9b8918390839781a8219721a960986098baa8b9869392839163617260728032987186718271a8217021a960976098baa8b971a4706461726072a7629871827198617021a960976071a4a6749764706491638672637261726072a7627642a0427042) = box21891_6_gram8_run32 :=
  run_from_eq row21891Orientation.signs 32 23 0x907697819871916098baa8b9a9b8918390839781a8219721a960986098baa8b9869392839163617260728032987186718271a8217021a960976098baa8b971a4706461726072a7629871827198617021a960976071a4a6749764706491638672637261726072a7627642a0427042 box21891_6_gram8_run0_eq (box21891_6_gram8_run32_eq)

def box21891_6_gram8 : Tree 12 := .close 55 0x907697819871916098baa8b9a9b8918390839781a8219721a960986098baa8b9869392839163617260728032987186718271a8217021a960976098baa8b971a4706461726072a7629871827198617021a960976071a4a6749764706491638672637261726072a7627642a0427042
private theorem box21891_6_gram8_checked : box21891_6_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_6_gram8_run (by decide +kernel)

def box21891_6_gram6 : Tree 12 := .split 32 0xb6a9a732a960a940a674a2536072a732a821a32194607064a253403143a26072a3217064a253a0514031a32143726072a1428271732153214321702150213210 2 4 (-121560923287353) box21891_6_gram7 box21891_6_gram8
private theorem box21891_6_gram6_checked : box21891_6_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram6_run box21891_6_gram6_left_eq box21891_6_gram6_right_eq box21891_6_gram7_checked box21891_6_gram8_checked

def box21891_6_gram4 : Tree 12 := .split 1 0x7642 1 2 (65765476617126) box21891_6_gram5 box21891_6_gram6
private theorem box21891_6_gram4_checked : box21891_6_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram4_run box21891_6_gram4_left_eq box21891_6_gram4_right_eq box21891_6_gram5_checked box21891_6_gram6_checked

def box21891_6_gram2 : Tree 12 := .split 15 0xa240a142a0512153a1425321321021537051532150213210215332102153 2 4 (-136888650284867) box21891_6_gram3 box21891_6_gram4
private theorem box21891_6_gram2_checked : box21891_6_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box21891_6_gram2_run box21891_6_gram2_left_eq box21891_6_gram2_right_eq box21891_6_gram3_checked box21891_6_gram4_checked

private def box21891_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram1_right.bind (run row21891Orientation.signs 32 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a470a4a674a253437260727642a042a7328132a34182314231a321732153214321a96021303210b6a97064a2538672437260727642a0427032a051a34142314031a3217321532143215021a960213032104372a142a0428271a24121303210))).map Grid.toRows)
private def box21891_6_gram9_run0 : Option (Grid 12) := box21891_6_gram9_run0Rows.map Grid.ofRows
private theorem box21891_6_gram9_run0_eq : (box21891_6_gram1_right.bind (run row21891Orientation.signs 32 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a470a4a674a253437260727642a042a7328132a34182314231a321732153214321a96021303210b6a97064a2538672437260727642a0427032a051a34142314031a3217321532143215021a960213032104372a142a0428271a24121303210)) = box21891_6_gram9_run0 := by decide +kernel

private def box21891_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram9_run0.bind (run row21891Orientation.signs 32 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a470a4a674a253437260727642a042a7328132a34182314231a32173215321))).map Grid.toRows)
private def box21891_6_gram9_run32 : Option (Grid 12) := box21891_6_gram9_run32Rows.map Grid.ofRows
private theorem box21891_6_gram9_run32_eq : (box21891_6_gram9_run0.bind (run row21891Orientation.signs 32 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a470a4a674a253437260727642a042a7328132a34182314231a32173215321)) = box21891_6_gram9_run32 := by decide +kernel

private def box21891_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram9_run32.bind (run row21891Orientation.signs 32 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732))).map Grid.toRows)
private def box21891_6_gram9_run64 : Option (Grid 12) := box21891_6_gram9_run64Rows.map Grid.ofRows
private theorem box21891_6_gram9_run64_eq : (box21891_6_gram9_run32.bind (run row21891Orientation.signs 32 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732)) = box21891_6_gram9_run64 := by decide +kernel

private def box21891_6_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram9_run64.bind (run row21891Orientation.signs 6 0xa8b6b690b0a6a674b083b3a2))).map Grid.toRows)
private def box21891_6_gram9_run96 : Option (Grid 12) := box21891_6_gram9_run96Rows.map Grid.ofRows
private theorem box21891_6_gram9_run96_eq : (box21891_6_gram9_run64.bind (run row21891Orientation.signs 6 0xa8b6b690b0a6a674b083b3a2)) = box21891_6_gram9_run96 := by decide +kernel

private theorem box21891_6_gram9_run : box21891_6_gram1_right.bind (run row21891Orientation.signs 102 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a470a4a674a253437260727642a042a7328132a34182314231a321732153214321a96021303210b6a97064a2538672437260727642a0427032a051a34142314031a3217321532143215021a960213032104372a142a0428271a24121303210) = box21891_6_gram9_run96 :=
  run_from_eq row21891Orientation.signs 32 70 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a470a4a674a253437260727642a042a7328132a34182314231a321732153214321a96021303210b6a97064a2538672437260727642a0427032a051a34142314031a3217321532143215021a960213032104372a142a0428271a24121303210 box21891_6_gram9_run0_eq (run_from_eq row21891Orientation.signs 32 38 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a470a4a674a253437260727642a042a7328132a34182314231a32173215321 box21891_6_gram9_run32_eq (run_from_eq row21891Orientation.signs 32 6 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732 box21891_6_gram9_run64_eq (box21891_6_gram9_run96_eq)))

def box21891_6_gram9 : Tree 12 := .close 102 0xa8b6b690b0a6a674b083b3a260727642a042a732803286718271a34182314231a821a3217321432170212130321086bab6a9b2a671a4a6747064b283a253b3a261a24372617260727642a732a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a470a4a674a253437260727642a042a7328132a34182314231a321732153214321a96021303210b6a97064a2538672437260727642a0427032a051a34142314031a3217321532143215021a960213032104372a142a0428271a24121303210
private theorem box21891_6_gram9_checked : box21891_6_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21891_6_gram9_run (by decide +kernel)

def box21891_6_gram1 : Tree 12 := .split 4 0x2130321021302153 1 2 (81234017000083) box21891_6_gram2 box21891_6_gram9
theorem box21891_6_gram1_checked : box21891_6_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_6_gram1_run box21891_6_gram1_left_eq box21891_6_gram1_right_eq box21891_6_gram2_checked box21891_6_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
