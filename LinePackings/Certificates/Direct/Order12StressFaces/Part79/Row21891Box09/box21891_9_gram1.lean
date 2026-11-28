module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.Bounds

/-! # Gram checks for row 21891 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram0_left.bind (run row21891Orientation.signs 7 0x213032102153213032102153a042))).map Grid.toRows)
private def box21891_9_gram1_run0 : Option (Grid 12) := box21891_9_gram1_run0Rows.map Grid.ofRows
private theorem box21891_9_gram1_run0_eq : (box21891_9_gram0_left.bind (run row21891Orientation.signs 7 0x213032102153213032102153a042)) = box21891_9_gram1_run0 := by decide +kernel

private theorem box21891_9_gram1_run : box21891_9_gram0_left.bind (run row21891Orientation.signs 7 0x213032102153213032102153a042) = box21891_9_gram1_run0 :=
  box21891_9_gram1_run0_eq

private def box21891_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram1_run0 0 0 1 2 (83628593936031) false).map Grid.toRows)
private def box21891_9_gram1_left : Option (Grid 12) := box21891_9_gram1_leftRows.map Grid.ofRows
private theorem box21891_9_gram1_left_eq : splitChild? row21891Orientation.signs box21891_9_gram1_run0 0 0 1 2 (83628593936031) false = box21891_9_gram1_left := by decide +kernel

private def box21891_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram1_run0 0 0 1 2 (83628593936031) true).map Grid.toRows)
private def box21891_9_gram1_right : Option (Grid 12) := box21891_9_gram1_rightRows.map Grid.ofRows
private theorem box21891_9_gram1_right_eq : splitChild? row21891Orientation.signs box21891_9_gram1_run0 0 0 1 2 (83628593936031) true = box21891_9_gram1_right := by decide +kernel

private def box21891_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram1_left.bind (run row21891Orientation.signs 6 0xa240a0512153a14253215021))).map Grid.toRows)
private def box21891_9_gram2_run0 : Option (Grid 12) := box21891_9_gram2_run0Rows.map Grid.ofRows
private theorem box21891_9_gram2_run0_eq : (box21891_9_gram1_left.bind (run row21891Orientation.signs 6 0xa240a0512153a14253215021)) = box21891_9_gram2_run0 := by decide +kernel

private theorem box21891_9_gram2_run : box21891_9_gram1_left.bind (run row21891Orientation.signs 6 0xa240a0512153a14253215021) = box21891_9_gram2_run0 :=
  box21891_9_gram2_run0_eq

private def box21891_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram2_run0 0 0 2 4 (-134073801222193) false).map Grid.toRows)
private def box21891_9_gram2_left : Option (Grid 12) := box21891_9_gram2_leftRows.map Grid.ofRows
private theorem box21891_9_gram2_left_eq : splitChild? row21891Orientation.signs box21891_9_gram2_run0 0 0 2 4 (-134073801222193) false = box21891_9_gram2_left := by decide +kernel

private def box21891_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram2_run0 0 0 2 4 (-134073801222193) true).map Grid.toRows)
private def box21891_9_gram2_right : Option (Grid 12) := box21891_9_gram2_rightRows.map Grid.ofRows
private theorem box21891_9_gram2_right_eq : splitChild? row21891Orientation.signs box21891_9_gram2_run0 0 0 2 4 (-134073801222193) true = box21891_9_gram2_right := by decide +kernel

private def box21891_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042))).map Grid.toRows)
private def box21891_9_gram3_run0 : Option (Grid 12) := box21891_9_gram3_run0Rows.map Grid.ofRows
private theorem box21891_9_gram3_run0_eq : (box21891_9_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042)) = box21891_9_gram3_run0 := by decide +kernel

private theorem box21891_9_gram3_run : box21891_9_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042) = box21891_9_gram3_run0 :=
  box21891_9_gram3_run0_eq

def box21891_9_gram3 : Tree 12 := .close 3 0xa051a142a042
private theorem box21891_9_gram3_checked : box21891_9_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram3_run (by decide +kernel)

private def box21891_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram2_right.bind (run row21891Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21891_9_gram4_run0 : Option (Grid 12) := box21891_9_gram4_run0Rows.map Grid.ofRows
private theorem box21891_9_gram4_run0_eq : (box21891_9_gram2_right.bind (run row21891Orientation.signs 1 0x7642)) = box21891_9_gram4_run0 := by decide +kernel

private theorem box21891_9_gram4_run : box21891_9_gram2_right.bind (run row21891Orientation.signs 1 0x7642) = box21891_9_gram4_run0 :=
  box21891_9_gram4_run0_eq

private def box21891_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram4_run0 0 0 1 2 (68291037184777) false).map Grid.toRows)
private def box21891_9_gram4_left : Option (Grid 12) := box21891_9_gram4_leftRows.map Grid.ofRows
private theorem box21891_9_gram4_left_eq : splitChild? row21891Orientation.signs box21891_9_gram4_run0 0 0 1 2 (68291037184777) false = box21891_9_gram4_left := by decide +kernel

private def box21891_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram4_run0 0 0 1 2 (68291037184777) true).map Grid.toRows)
private def box21891_9_gram4_right : Option (Grid 12) := box21891_9_gram4_rightRows.map Grid.ofRows
private theorem box21891_9_gram4_right_eq : splitChild? row21891Orientation.signs box21891_9_gram4_run0 0 0 1 2 (68291037184777) true = box21891_9_gram4_right := by decide +kernel

private def box21891_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram4_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_9_gram5_run0 : Option (Grid 12) := box21891_9_gram5_run0Rows.map Grid.ofRows
private theorem box21891_9_gram5_run0_eq : (box21891_9_gram4_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_9_gram5_run0 := by decide +kernel

private theorem box21891_9_gram5_run : box21891_9_gram4_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_9_gram5_run0 :=
  box21891_9_gram5_run0_eq

def box21891_9_gram5 : Tree 12 := .close 2 0x31203251
private theorem box21891_9_gram5_checked : box21891_9_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram5_run (by decide +kernel)

private def box21891_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram4_right.bind (run row21891Orientation.signs 30 0xa732a82170219460b6a971a4a2536072a762a73282714031a3217021a96071a4a67443a26072a7327064a253a051a321a14270327321532143213210))).map Grid.toRows)
private def box21891_9_gram6_run0 : Option (Grid 12) := box21891_9_gram6_run0Rows.map Grid.ofRows
private theorem box21891_9_gram6_run0_eq : (box21891_9_gram4_right.bind (run row21891Orientation.signs 30 0xa732a82170219460b6a971a4a2536072a762a73282714031a3217021a96071a4a67443a26072a7327064a253a051a321a14270327321532143213210)) = box21891_9_gram6_run0 := by decide +kernel

private theorem box21891_9_gram6_run : box21891_9_gram4_right.bind (run row21891Orientation.signs 30 0xa732a82170219460b6a971a4a2536072a762a73282714031a3217021a96071a4a67443a26072a7327064a253a051a321a14270327321532143213210) = box21891_9_gram6_run0 :=
  box21891_9_gram6_run0_eq

private def box21891_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram6_run0 0 0 2 4 (-120335693833563) false).map Grid.toRows)
private def box21891_9_gram6_left : Option (Grid 12) := box21891_9_gram6_leftRows.map Grid.ofRows
private theorem box21891_9_gram6_left_eq : splitChild? row21891Orientation.signs box21891_9_gram6_run0 0 0 2 4 (-120335693833563) false = box21891_9_gram6_left := by decide +kernel

private def box21891_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram6_run0 0 0 2 4 (-120335693833563) true).map Grid.toRows)
private def box21891_9_gram6_right : Option (Grid 12) := box21891_9_gram6_rightRows.map Grid.ofRows
private theorem box21891_9_gram6_right_eq : splitChild? row21891Orientation.signs box21891_9_gram6_run0 0 0 2 4 (-120335693833563) true = box21891_9_gram6_right := by decide +kernel

private def box21891_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram6_left.bind (run row21891Orientation.signs 32 0x9264928398718271972194b0b4a0b49097609460916098ba92baa8b9b2a6b0a6b08671a470a4a6748693b283b083b3a263a263726072a762a832a7328032987186718271a0514031972173217021a96097609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321))).map Grid.toRows)
private def box21891_9_gram7_run0 : Option (Grid 12) := box21891_9_gram7_run0Rows.map Grid.ofRows
private theorem box21891_9_gram7_run0_eq : (box21891_9_gram6_left.bind (run row21891Orientation.signs 32 0x9264928398718271972194b0b4a0b49097609460916098ba92baa8b9b2a6b0a6b08671a470a4a6748693b283b083b3a263a263726072a762a832a7328032987186718271a0514031972173217021a96097609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321)) = box21891_9_gram7_run0 := by decide +kernel

private def box21891_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram7_run0.bind (run row21891Orientation.signs 32 0x9264928398718271972194b0b4a0b49097609460916098ba92baa8b9b2a6b0a6b08671a470a4a6748693b283b083b3a263a263726072a762a832a732803298718671))).map Grid.toRows)
private def box21891_9_gram7_run32 : Option (Grid 12) := box21891_9_gram7_run32Rows.map Grid.ofRows
private theorem box21891_9_gram7_run32_eq : (box21891_9_gram7_run0.bind (run row21891Orientation.signs 32 0x9264928398718271972194b0b4a0b49097609460916098ba92baa8b9b2a6b0a6b08671a470a4a6748693b283b083b3a263a263726072a762a832a732803298718671)) = box21891_9_gram7_run32 := by decide +kernel

private def box21891_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram7_run32.bind (run row21891Orientation.signs 1 0x9264))).map Grid.toRows)
private def box21891_9_gram7_run64 : Option (Grid 12) := box21891_9_gram7_run64Rows.map Grid.ofRows
private theorem box21891_9_gram7_run64_eq : (box21891_9_gram7_run32.bind (run row21891Orientation.signs 1 0x9264)) = box21891_9_gram7_run64 := by decide +kernel

private theorem box21891_9_gram7_run : box21891_9_gram6_left.bind (run row21891Orientation.signs 65 0x9264928398718271972194b0b4a0b49097609460916098ba92baa8b9b2a6b0a6b08671a470a4a6748693b283b083b3a263a263726072a762a832a7328032987186718271a0514031972173217021a96097609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321) = box21891_9_gram7_run64 :=
  run_from_eq row21891Orientation.signs 32 33 0x9264928398718271972194b0b4a0b49097609460916098ba92baa8b9b2a6b0a6b08671a470a4a6748693b283b083b3a263a263726072a762a832a7328032987186718271a0514031972173217021a96097609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321 box21891_9_gram7_run0_eq (run_from_eq row21891Orientation.signs 32 1 0x9264928398718271972194b0b4a0b49097609460916098ba92baa8b9b2a6b0a6b08671a470a4a6748693b283b083b3a263a263726072a762a832a732803298718671 box21891_9_gram7_run32_eq (box21891_9_gram7_run64_eq))

def box21891_9_gram7 : Tree 12 := .close 65 0x9264928398718271972194b0b4a0b49097609460916098ba92baa8b9b2a6b0a6b08671a470a4a6748693b283b083b3a263a263726072a762a832a7328032987186718271a0514031972173217021a96097609210b2a671a4a674976471647064a253914343a261a2867261726072a7627642a342a142a0427042a732a341a2414321
private theorem box21891_9_gram7_checked : box21891_9_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram7_run (by decide +kernel)

private def box21891_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram6_right.bind (run row21891Orientation.signs 32 0xb0a6b08686939871b690976098baa8b9b0a6b0868693b0839083b3a298718671a821a960976098baa8b9b6a971a4b283b3a261726072a76280329871827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042))).map Grid.toRows)
private def box21891_9_gram8_run0 : Option (Grid 12) := box21891_9_gram8_run0Rows.map Grid.ofRows
private theorem box21891_9_gram8_run0_eq : (box21891_9_gram6_right.bind (run row21891Orientation.signs 32 0xb0a6b08686939871b690976098baa8b9b0a6b0868693b0839083b3a298718671a821a960976098baa8b9b6a971a4b283b3a261726072a76280329871827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042)) = box21891_9_gram8_run0 := by decide +kernel

private def box21891_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram8_run0.bind (run row21891Orientation.signs 16 0xb0a6b08686939871b690976098baa8b9b0a6b0868693b0839083b3a298718671))).map Grid.toRows)
private def box21891_9_gram8_run32 : Option (Grid 12) := box21891_9_gram8_run32Rows.map Grid.ofRows
private theorem box21891_9_gram8_run32_eq : (box21891_9_gram8_run0.bind (run row21891Orientation.signs 16 0xb0a6b08686939871b690976098baa8b9b0a6b0868693b0839083b3a298718671)) = box21891_9_gram8_run32 := by decide +kernel

private theorem box21891_9_gram8_run : box21891_9_gram6_right.bind (run row21891Orientation.signs 48 0xb0a6b08686939871b690976098baa8b9b0a6b0868693b0839083b3a298718671a821a960976098baa8b9b6a971a4b283b3a261726072a76280329871827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042) = box21891_9_gram8_run32 :=
  run_from_eq row21891Orientation.signs 32 16 0xb0a6b08686939871b690976098baa8b9b0a6b0868693b0839083b3a298718671a821a960976098baa8b9b6a971a4b283b3a261726072a76280329871827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042 box21891_9_gram8_run0_eq (box21891_9_gram8_run32_eq)

def box21891_9_gram8 : Tree 12 := .close 48 0xb0a6b08686939871b690976098baa8b9b0a6b0868693b0839083b3a298718671a821a960976098baa8b9b6a971a4b283b3a261726072a76280329871827198617021a9609760b2a671a4a6749764706491638672637261726072a76276427042
private theorem box21891_9_gram8_checked : box21891_9_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_9_gram8_run (by decide +kernel)

def box21891_9_gram6 : Tree 12 := .split 30 0xa732a82170219460b6a971a4a2536072a762a73282714031a3217021a96071a4a67443a26072a7327064a253a051a321a14270327321532143213210 2 4 (-120335693833563) box21891_9_gram7 box21891_9_gram8
private theorem box21891_9_gram6_checked : box21891_9_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_9_gram6_run box21891_9_gram6_left_eq box21891_9_gram6_right_eq box21891_9_gram7_checked box21891_9_gram8_checked

def box21891_9_gram4 : Tree 12 := .split 1 0x7642 1 2 (68291037184777) box21891_9_gram5 box21891_9_gram6
private theorem box21891_9_gram4_checked : box21891_9_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box21891_9_gram4_run box21891_9_gram4_left_eq box21891_9_gram4_right_eq box21891_9_gram5_checked box21891_9_gram6_checked

def box21891_9_gram2 : Tree 12 := .split 6 0xa240a0512153a14253215021 2 4 (-134073801222193) box21891_9_gram3 box21891_9_gram4
private theorem box21891_9_gram2_checked : box21891_9_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box21891_9_gram2_run box21891_9_gram2_left_eq box21891_9_gram2_right_eq box21891_9_gram3_checked box21891_9_gram4_checked

private def box21891_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram1_right.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721a321732143215021a960213092103210b6a9b2a671a470a4a67497647064a25391436372437260727642a732813253718271a051a341823142314031a321732143215021a960946021303210b6a9a674a253437260727642a732713270325371a051a34142314031a321732143215021a960213032104372a142a24121303210))).map Grid.toRows)
private def box21891_9_gram9_run0 : Option (Grid 12) := box21891_9_gram9_run0Rows.map Grid.ofRows
private theorem box21891_9_gram9_run0_eq : (box21891_9_gram1_right.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721a321732143215021a960213092103210b6a9b2a671a470a4a67497647064a25391436372437260727642a732813253718271a051a341823142314031a321732143215021a960946021303210b6a9a674a253437260727642a732713270325371a051a34142314031a321732143215021a960213032104372a142a24121303210)) = box21891_9_gram9_run0 := by decide +kernel

private def box21891_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram9_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721a321732143215021a960213092103210b6a9b2a671a470a4a67497647064a25391436372437260727642a732813253718271a051a341823142314031a3217321))).map Grid.toRows)
private def box21891_9_gram9_run32 : Option (Grid 12) := box21891_9_gram9_run32Rows.map Grid.ofRows
private theorem box21891_9_gram9_run32_eq : (box21891_9_gram9_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721a321732143215021a960213092103210b6a9b2a671a470a4a67497647064a25391436372437260727642a732813253718271a051a341823142314031a3217321)) = box21891_9_gram9_run32 := by decide +kernel

private def box21891_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram9_run32.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721))).map Grid.toRows)
private def box21891_9_gram9_run64 : Option (Grid 12) := box21891_9_gram9_run64Rows.map Grid.ofRows
private theorem box21891_9_gram9_run64_eq : (box21891_9_gram9_run32.bind (run row21891Orientation.signs 32 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721)) = box21891_9_gram9_run64 := by decide +kernel

private def box21891_9_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram9_run64.bind (run row21891Orientation.signs 12 0xb0a6b086a674869363a2637260727642a732987186714231))).map Grid.toRows)
private def box21891_9_gram9_run96 : Option (Grid 12) := box21891_9_gram9_run96Rows.map Grid.ofRows
private theorem box21891_9_gram9_run96_eq : (box21891_9_gram9_run64.bind (run row21891Orientation.signs 12 0xb0a6b086a674869363a2637260727642a732987186714231)) = box21891_9_gram9_run96 := by decide +kernel

private theorem box21891_9_gram9_run : box21891_9_gram1_right.bind (run row21891Orientation.signs 108 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721a321732143215021a960213092103210b6a9b2a671a470a4a67497647064a25391436372437260727642a732813253718271a051a341823142314031a321732143215021a960946021303210b6a9a674a253437260727642a732713270325371a051a34142314031a321732143215021a960213032104372a142a24121303210) = box21891_9_gram9_run96 :=
  run_from_eq row21891Orientation.signs 32 76 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721a321732143215021a960213092103210b6a9b2a671a470a4a67497647064a25391436372437260727642a732813253718271a051a341823142314031a321732143215021a960946021303210b6a9a674a253437260727642a732713270325371a051a34142314031a321732143215021a960213032104372a142a24121303210 box21891_9_gram9_run0_eq (run_from_eq row21891Orientation.signs 32 44 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721a321732143215021a960213092103210b6a9b2a671a470a4a67497647064a25391436372437260727642a732813253718271a051a341823142314031a3217321 box21891_9_gram9_run32_eq (run_from_eq row21891Orientation.signs 32 12 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721 box21891_9_gram9_run64_eq (box21891_9_gram9_run96_eq)))

def box21891_9_gram9 : Tree 12 := .close 108 0xb0a6b086a674869363a2637260727642a732987186714231b69097609160321098bab0a671a470a4a674617470648693b083a2539143b3a24372617260727642a832a7328132803253718271a051a34142314031a8219721a321732143215021a960213092103210b6a9b2a671a470a4a67497647064a25391436372437260727642a732813253718271a051a341823142314031a321732143215021a960946021303210b6a9a674a253437260727642a732713270325371a051a34142314031a321732143215021a960213032104372a142a24121303210
private theorem box21891_9_gram9_checked : box21891_9_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box21891_9_gram9_run (by decide +kernel)

def box21891_9_gram1 : Tree 12 := .split 7 0x213032102153213032102153a042 1 2 (83628593936031) box21891_9_gram2 box21891_9_gram9
theorem box21891_9_gram1_checked : box21891_9_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_9_gram1_run box21891_9_gram1_left_eq box21891_9_gram1_right_eq box21891_9_gram2_checked box21891_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
