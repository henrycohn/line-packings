module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.Bounds

/-! # Gram checks for row 21891 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram0_left.bind (run row21891Orientation.signs 23 0xa240213032102153a142a05150212130321021303210b6a92153a142a341a960213032102153a142a04221303210))).map Grid.toRows)
private def box21891_8_gram1_run0 : Option (Grid 12) := box21891_8_gram1_run0Rows.map Grid.ofRows
private theorem box21891_8_gram1_run0_eq : (box21891_8_gram0_left.bind (run row21891Orientation.signs 23 0xa240213032102153a142a05150212130321021303210b6a92153a142a341a960213032102153a142a04221303210)) = box21891_8_gram1_run0 := by decide +kernel

private theorem box21891_8_gram1_run : box21891_8_gram0_left.bind (run row21891Orientation.signs 23 0xa240213032102153a142a05150212130321021303210b6a92153a142a341a960213032102153a142a04221303210) = box21891_8_gram1_run0 :=
  box21891_8_gram1_run0_eq

private def box21891_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram1_run0 0 0 1 2 (82823728028914) false).map Grid.toRows)
private def box21891_8_gram1_left : Option (Grid 12) := box21891_8_gram1_leftRows.map Grid.ofRows
private theorem box21891_8_gram1_left_eq : splitChild? row21891Orientation.signs box21891_8_gram1_run0 0 0 1 2 (82823728028914) false = box21891_8_gram1_left := by decide +kernel

private def box21891_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram1_run0 0 0 1 2 (82823728028914) true).map Grid.toRows)
private def box21891_8_gram1_right : Option (Grid 12) := box21891_8_gram1_rightRows.map Grid.ofRows
private theorem box21891_8_gram1_right_eq : splitChild? row21891Orientation.signs box21891_8_gram1_run0 0 0 1 2 (82823728028914) true = box21891_8_gram1_right := by decide +kernel

private def box21891_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram1_left.bind (run row21891Orientation.signs 3 0x705150212153))).map Grid.toRows)
private def box21891_8_gram2_run0 : Option (Grid 12) := box21891_8_gram2_run0Rows.map Grid.ofRows
private theorem box21891_8_gram2_run0_eq : (box21891_8_gram1_left.bind (run row21891Orientation.signs 3 0x705150212153)) = box21891_8_gram2_run0 := by decide +kernel

private theorem box21891_8_gram2_run : box21891_8_gram1_left.bind (run row21891Orientation.signs 3 0x705150212153) = box21891_8_gram2_run0 :=
  box21891_8_gram2_run0_eq

private def box21891_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram2_run0 0 0 2 4 (-135202803203154) false).map Grid.toRows)
private def box21891_8_gram2_left : Option (Grid 12) := box21891_8_gram2_leftRows.map Grid.ofRows
private theorem box21891_8_gram2_left_eq : splitChild? row21891Orientation.signs box21891_8_gram2_run0 0 0 2 4 (-135202803203154) false = box21891_8_gram2_left := by decide +kernel

private def box21891_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram2_run0 0 0 2 4 (-135202803203154) true).map Grid.toRows)
private def box21891_8_gram2_right : Option (Grid 12) := box21891_8_gram2_rightRows.map Grid.ofRows
private theorem box21891_8_gram2_right_eq : splitChild? row21891Orientation.signs box21891_8_gram2_run0 0 0 2 4 (-135202803203154) true = box21891_8_gram2_right := by decide +kernel

private def box21891_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042))).map Grid.toRows)
private def box21891_8_gram3_run0 : Option (Grid 12) := box21891_8_gram3_run0Rows.map Grid.ofRows
private theorem box21891_8_gram3_run0_eq : (box21891_8_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042)) = box21891_8_gram3_run0 := by decide +kernel

private theorem box21891_8_gram3_run : box21891_8_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042) = box21891_8_gram3_run0 :=
  box21891_8_gram3_run0_eq

def box21891_8_gram3 : Tree 12 := .close 3 0xa051a142a042
private theorem box21891_8_gram3_checked : box21891_8_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram3_run (by decide +kernel)

private def box21891_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram2_right.bind (run row21891Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21891_8_gram4_run0 : Option (Grid 12) := box21891_8_gram4_run0Rows.map Grid.ofRows
private theorem box21891_8_gram4_run0_eq : (box21891_8_gram2_right.bind (run row21891Orientation.signs 1 0x7642)) = box21891_8_gram4_run0 := by decide +kernel

private theorem box21891_8_gram4_run : box21891_8_gram2_right.bind (run row21891Orientation.signs 1 0x7642) = box21891_8_gram4_run0 :=
  box21891_8_gram4_run0_eq

private def box21891_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram4_run0 0 0 1 2 (67445619664259) false).map Grid.toRows)
private def box21891_8_gram4_left : Option (Grid 12) := box21891_8_gram4_leftRows.map Grid.ofRows
private theorem box21891_8_gram4_left_eq : splitChild? row21891Orientation.signs box21891_8_gram4_run0 0 0 1 2 (67445619664259) false = box21891_8_gram4_left := by decide +kernel

private def box21891_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram4_run0 0 0 1 2 (67445619664259) true).map Grid.toRows)
private def box21891_8_gram4_right : Option (Grid 12) := box21891_8_gram4_rightRows.map Grid.ofRows
private theorem box21891_8_gram4_right_eq : splitChild? row21891Orientation.signs box21891_8_gram4_run0 0 0 1 2 (67445619664259) true = box21891_8_gram4_right := by decide +kernel

private def box21891_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram4_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_8_gram5_run0 : Option (Grid 12) := box21891_8_gram5_run0Rows.map Grid.ofRows
private theorem box21891_8_gram5_run0_eq : (box21891_8_gram4_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_8_gram5_run0 := by decide +kernel

private theorem box21891_8_gram5_run : box21891_8_gram4_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_8_gram5_run0 :=
  box21891_8_gram5_run0_eq

def box21891_8_gram5 : Tree 12 := .close 2 0x31203251
private theorem box21891_8_gram5_checked : box21891_8_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram5_run (by decide +kernel)

private def box21891_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram4_right.bind (run row21891Orientation.signs 29 0xa82170219460b6a971a4a762a73282714031a960a674a25343a26072a732a3217021a253a051a3217064a253a342a142a3217321532143213210))).map Grid.toRows)
private def box21891_8_gram6_run0 : Option (Grid 12) := box21891_8_gram6_run0Rows.map Grid.ofRows
private theorem box21891_8_gram6_run0_eq : (box21891_8_gram4_right.bind (run row21891Orientation.signs 29 0xa82170219460b6a971a4a762a73282714031a960a674a25343a26072a732a3217021a253a051a3217064a253a342a142a3217321532143213210)) = box21891_8_gram6_run0 := by decide +kernel

private theorem box21891_8_gram6_run : box21891_8_gram4_right.bind (run row21891Orientation.signs 29 0xa82170219460b6a971a4a762a73282714031a960a674a25343a26072a732a3217021a253a051a3217064a253a342a142a3217321532143213210) = box21891_8_gram6_run0 :=
  box21891_8_gram6_run0_eq

private def box21891_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram6_run0 0 0 2 4 (-120861812931013) false).map Grid.toRows)
private def box21891_8_gram6_left : Option (Grid 12) := box21891_8_gram6_leftRows.map Grid.ofRows
private theorem box21891_8_gram6_left_eq : splitChild? row21891Orientation.signs box21891_8_gram6_run0 0 0 2 4 (-120861812931013) false = box21891_8_gram6_left := by decide +kernel

private def box21891_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram6_run0 0 0 2 4 (-120861812931013) true).map Grid.toRows)
private def box21891_8_gram6_right : Option (Grid 12) := box21891_8_gram6_rightRows.map Grid.ofRows
private theorem box21891_8_gram6_right_eq : splitChild? row21891Orientation.signs box21891_8_gram6_run0 0 0 2 4 (-120861812931013) true = box21891_8_gram6_right := by decide +kernel

private def box21891_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram6_left.bind (run row21891Orientation.signs 32 0x9781987197219760916098ba92ba90baa8b9b2a6b0a6b08671a470a4a67470648693b283b083b3a263a2637261726072a832a73280329871867182719861a0514031972173217021a960976091609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321))).map Grid.toRows)
private def box21891_8_gram7_run0 : Option (Grid 12) := box21891_8_gram7_run0Rows.map Grid.ofRows
private theorem box21891_8_gram7_run0_eq : (box21891_8_gram6_left.bind (run row21891Orientation.signs 32 0x9781987197219760916098ba92ba90baa8b9b2a6b0a6b08671a470a4a67470648693b283b083b3a263a2637261726072a832a73280329871867182719861a0514031972173217021a960976091609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321)) = box21891_8_gram7_run0 := by decide +kernel

private def box21891_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram7_run0.bind (run row21891Orientation.signs 31 0x9781987197219760916098ba92ba90baa8b9b2a6b0a6b08671a470a4a67470648693b283b083b3a263a2637261726072a832a73280329871867182719861))).map Grid.toRows)
private def box21891_8_gram7_run32 : Option (Grid 12) := box21891_8_gram7_run32Rows.map Grid.ofRows
private theorem box21891_8_gram7_run32_eq : (box21891_8_gram7_run0.bind (run row21891Orientation.signs 31 0x9781987197219760916098ba92ba90baa8b9b2a6b0a6b08671a470a4a67470648693b283b083b3a263a2637261726072a832a73280329871867182719861)) = box21891_8_gram7_run32 := by decide +kernel

private theorem box21891_8_gram7_run : box21891_8_gram6_left.bind (run row21891Orientation.signs 63 0x9781987197219760916098ba92ba90baa8b9b2a6b0a6b08671a470a4a67470648693b283b083b3a263a2637261726072a832a73280329871867182719861a0514031972173217021a960976091609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321) = box21891_8_gram7_run32 :=
  run_from_eq row21891Orientation.signs 32 31 0x9781987197219760916098ba92ba90baa8b9b2a6b0a6b08671a470a4a67470648693b283b083b3a263a2637261726072a832a73280329871867182719861a0514031972173217021a960976091609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321 box21891_8_gram7_run0_eq (box21891_8_gram7_run32_eq)

def box21891_8_gram7 : Tree 12 := .close 63 0x9781987197219760916098ba92ba90baa8b9b2a6b0a6b08671a470a4a67470648693b283b083b3a263a2637261726072a832a73280329871867182719861a0514031972173217021a960976091609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321
private theorem box21891_8_gram7_checked : box21891_8_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram7_run (by decide +kernel)

private def box21891_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram6_right.bind (run row21891Orientation.signs 32 0xb0a6b086869398718671b690976098baa8b9b0a6b0868693b083b3a298baa8b9b6a971a4b283b3a261726072a762803298718671827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042))).map Grid.toRows)
private def box21891_8_gram8_run0 : Option (Grid 12) := box21891_8_gram8_run0Rows.map Grid.ofRows
private theorem box21891_8_gram8_run0_eq : (box21891_8_gram6_right.bind (run row21891Orientation.signs 32 0xb0a6b086869398718671b690976098baa8b9b0a6b0868693b083b3a298baa8b9b6a971a4b283b3a261726072a762803298718671827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042)) = box21891_8_gram8_run0 := by decide +kernel

private def box21891_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram8_run0.bind (run row21891Orientation.signs 12 0xb0a6b086869398718671b690976098baa8b9b0a6b0868693))).map Grid.toRows)
private def box21891_8_gram8_run32 : Option (Grid 12) := box21891_8_gram8_run32Rows.map Grid.ofRows
private theorem box21891_8_gram8_run32_eq : (box21891_8_gram8_run0.bind (run row21891Orientation.signs 12 0xb0a6b086869398718671b690976098baa8b9b0a6b0868693)) = box21891_8_gram8_run32 := by decide +kernel

private theorem box21891_8_gram8_run : box21891_8_gram6_right.bind (run row21891Orientation.signs 44 0xb0a6b086869398718671b690976098baa8b9b0a6b0868693b083b3a298baa8b9b6a971a4b283b3a261726072a762803298718671827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042) = box21891_8_gram8_run32 :=
  run_from_eq row21891Orientation.signs 32 12 0xb0a6b086869398718671b690976098baa8b9b0a6b0868693b083b3a298baa8b9b6a971a4b283b3a261726072a762803298718671827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042 box21891_8_gram8_run0_eq (box21891_8_gram8_run32_eq)

def box21891_8_gram8 : Tree 12 := .close 44 0xb0a6b086869398718671b690976098baa8b9b0a6b0868693b083b3a298baa8b9b6a971a4b283b3a261726072a762803298718671827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042
private theorem box21891_8_gram8_checked : box21891_8_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_8_gram8_run (by decide +kernel)

def box21891_8_gram6 : Tree 12 := .split 29 0xa82170219460b6a971a4a762a73282714031a960a674a25343a26072a732a3217021a253a051a3217064a253a342a142a3217321532143213210 2 4 (-120861812931013) box21891_8_gram7 box21891_8_gram8
private theorem box21891_8_gram6_checked : box21891_8_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram6_run box21891_8_gram6_left_eq box21891_8_gram6_right_eq box21891_8_gram7_checked box21891_8_gram8_checked

def box21891_8_gram4 : Tree 12 := .split 1 0x7642 1 2 (67445619664259) box21891_8_gram5 box21891_8_gram6
private theorem box21891_8_gram4_checked : box21891_8_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram4_run box21891_8_gram4_left_eq box21891_8_gram4_right_eq box21891_8_gram5_checked box21891_8_gram6_checked

def box21891_8_gram2 : Tree 12 := .split 3 0x705150212153 2 4 (-135202803203154) box21891_8_gram3 box21891_8_gram4
private theorem box21891_8_gram2_checked : box21891_8_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box21891_8_gram2_run box21891_8_gram2_left_eq box21891_8_gram2_right_eq box21891_8_gram3_checked box21891_8_gram4_checked

private def box21891_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram1_right.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064b283a2539143b3a2437260727642a832a732813253718271a051a341823142314031a821a3217321432170215021a960946021303210b6a9b2a671a4a6747064a2538672437260727642a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210))).map Grid.toRows)
private def box21891_8_gram9_run0 : Option (Grid 12) := box21891_8_gram9_run0Rows.map Grid.ofRows
private theorem box21891_8_gram9_run0_eq : (box21891_8_gram1_right.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064b283a2539143b3a2437260727642a832a732813253718271a051a341823142314031a821a3217321432170215021a960946021303210b6a9b2a671a4a6747064a2538672437260727642a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210)) = box21891_8_gram9_run0 := by decide +kernel

private def box21891_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram9_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064b283a2539143b3a2437260727642a832a732813253718271a051a341823142314031a821a3217321432170215021a960946021303210b6a9b2a671a4a6747064))).map Grid.toRows)
private def box21891_8_gram9_run32 : Option (Grid 12) := box21891_8_gram9_run32Rows.map Grid.ofRows
private theorem box21891_8_gram9_run32_eq : (box21891_8_gram9_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064b283a2539143b3a2437260727642a832a732813253718271a051a341823142314031a821a3217321432170215021a960946021303210b6a9b2a671a4a6747064)) = box21891_8_gram9_run32 := by decide +kernel

private def box21891_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram9_run32.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064))).map Grid.toRows)
private def box21891_8_gram9_run64 : Option (Grid 12) := box21891_8_gram9_run64Rows.map Grid.ofRows
private theorem box21891_8_gram9_run64_eq : (box21891_8_gram9_run32.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064)) = box21891_8_gram9_run64 := by decide +kernel

private def box21891_8_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram9_run64.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a2437261726072))).map Grid.toRows)
private def box21891_8_gram9_run96 : Option (Grid 12) := box21891_8_gram9_run96Rows.map Grid.ofRows
private theorem box21891_8_gram9_run96_eq : (box21891_8_gram9_run64.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a2437261726072)) = box21891_8_gram9_run96 := by decide +kernel

private def box21891_8_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram9_run96.bind (run row21891Orientation.signs 1 0xb0a6))).map Grid.toRows)
private def box21891_8_gram9_run128 : Option (Grid 12) := box21891_8_gram9_run128Rows.map Grid.ofRows
private theorem box21891_8_gram9_run128_eq : (box21891_8_gram9_run96.bind (run row21891Orientation.signs 1 0xb0a6)) = box21891_8_gram9_run128 := by decide +kernel

private theorem box21891_8_gram9_run : box21891_8_gram1_right.bind (run row21891Orientation.signs 129 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064b283a2539143b3a2437260727642a832a732813253718271a051a341823142314031a821a3217321432170215021a960946021303210b6a9b2a671a4a6747064a2538672437260727642a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210) = box21891_8_gram9_run128 :=
  run_from_eq row21891Orientation.signs 32 97 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064b283a2539143b3a2437260727642a832a732813253718271a051a341823142314031a821a3217321432170215021a960946021303210b6a9b2a671a4a6747064a2538672437260727642a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210 box21891_8_gram9_run0_eq (run_from_eq row21891Orientation.signs 32 65 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064b283a2539143b3a2437260727642a832a732813253718271a051a341823142314031a821a3217321432170215021a960946021303210b6a9b2a671a4a6747064 box21891_8_gram9_run32_eq (run_from_eq row21891Orientation.signs 32 33 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064 box21891_8_gram9_run64_eq (run_from_eq row21891Orientation.signs 32 1 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a2437261726072 box21891_8_gram9_run96_eq (box21891_8_gram9_run128_eq))))

def box21891_8_gram9 : Tree 12 := .close 129 0xb0a6b086a674869363a2637260727642a7329871867142319721b690976098ba92baa8b9b2a6b0a671a470a4a6747064b283b083a2539143b3a261a24372617260727642a73281328032987153718271a051a341823142314031a8219721a321732143215021a9609760946021309210321098bab6a9b2a671a470a4a67497647064b283a2539143b3a2437260727642a832a732813253718271a051a341823142314031a821a3217321432170215021a960946021303210b6a9b2a671a4a6747064a2538672437260727642a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210
private theorem box21891_8_gram9_checked : box21891_8_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box21891_8_gram9_run (by decide +kernel)

def box21891_8_gram1 : Tree 12 := .split 23 0xa240213032102153a142a05150212130321021303210b6a92153a142a341a960213032102153a142a04221303210 1 2 (82823728028914) box21891_8_gram2 box21891_8_gram9
theorem box21891_8_gram1_checked : box21891_8_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_8_gram1_run box21891_8_gram1_left_eq box21891_8_gram1_right_eq box21891_8_gram2_checked box21891_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
