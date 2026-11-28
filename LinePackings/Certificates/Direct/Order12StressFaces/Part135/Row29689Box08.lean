module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box29689_8_start : Option (Grid 12) := box29689_8_startRows.map Grid.ofRows
private theorem box29689_8_start_eq : (some (angleStart row29689Pattern row29689Cuts (207482242207841, 207851678114774))) = box29689_8_start := by decide +kernel

private def box29689_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_start.bind (run row29689Orientation.signs 11 0x3210216061a4a470706260a2b2a760a7965381a2a862))).map Grid.toRows)
private def box29689_8_gram0_run0 : Option (Grid 12) := box29689_8_gram0_run0Rows.map Grid.ofRows
private theorem box29689_8_gram0_run0_eq : (box29689_8_start.bind (run row29689Orientation.signs 11 0x3210216061a4a470706260a2b2a760a7965381a2a862)) = box29689_8_gram0_run0 := by decide +kernel

private theorem box29689_8_gram0_run : box29689_8_start.bind (run row29689Orientation.signs 11 0x3210216061a4a470706260a2b2a760a7965381a2a862) = box29689_8_gram0_run0 :=
  box29689_8_gram0_run0_eq

private def box29689_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_8_gram0_run0 0 0 2 3 (87517198599945) false).map Grid.toRows)
private def box29689_8_gram0_left : Option (Grid 12) := box29689_8_gram0_leftRows.map Grid.ofRows
private theorem box29689_8_gram0_left_eq : splitChild? row29689Orientation.signs box29689_8_gram0_run0 0 0 2 3 (87517198599945) false = box29689_8_gram0_left := by decide +kernel

private def box29689_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_8_gram0_run0 0 0 2 3 (87517198599945) true).map Grid.toRows)
private def box29689_8_gram0_right : Option (Grid 12) := box29689_8_gram0_rightRows.map Grid.ofRows
private theorem box29689_8_gram0_right_eq : splitChild? row29689Orientation.signs box29689_8_gram0_run0 0 0 2 3 (87517198599945) true = box29689_8_gram0_right := by decide +kernel

private def box29689_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram0_left.bind (run row29689Orientation.signs 2 0xa1865263))).map Grid.toRows)
private def box29689_8_gram1_run0 : Option (Grid 12) := box29689_8_gram1_run0Rows.map Grid.ofRows
private theorem box29689_8_gram1_run0_eq : (box29689_8_gram0_left.bind (run row29689Orientation.signs 2 0xa1865263)) = box29689_8_gram1_run0 := by decide +kernel

private theorem box29689_8_gram1_run : box29689_8_gram0_left.bind (run row29689Orientation.signs 2 0xa1865263) = box29689_8_gram1_run0 :=
  box29689_8_gram1_run0_eq

private def box29689_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_8_gram1_run0 0 0 2 3 (55961458732097) false).map Grid.toRows)
private def box29689_8_gram1_left : Option (Grid 12) := box29689_8_gram1_leftRows.map Grid.ofRows
private theorem box29689_8_gram1_left_eq : splitChild? row29689Orientation.signs box29689_8_gram1_run0 0 0 2 3 (55961458732097) false = box29689_8_gram1_left := by decide +kernel

private def box29689_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_8_gram1_run0 0 0 2 3 (55961458732097) true).map Grid.toRows)
private def box29689_8_gram1_right : Option (Grid 12) := box29689_8_gram1_rightRows.map Grid.ofRows
private theorem box29689_8_gram1_right_eq : splitChild? row29689Orientation.signs box29689_8_gram1_run0 0 0 2 3 (55961458732097) true = box29689_8_gram1_right := by decide +kernel

private def box29689_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram1_left.bind (run row29689Orientation.signs 32 0x95b775a683965263a53240a1532152635321a47052639653532197a340a152639651a931532121a095b797a392a35263975361a2a132a9318321532121a0526373a263a273629532a13292302130))).map Grid.toRows)
private def box29689_8_gram2_run0 : Option (Grid 12) := box29689_8_gram2_run0Rows.map Grid.ofRows
private theorem box29689_8_gram2_run0_eq : (box29689_8_gram1_left.bind (run row29689Orientation.signs 32 0x95b775a683965263a53240a1532152635321a47052639653532197a340a152639651a931532121a095b797a392a35263975361a2a132a9318321532121a0526373a263a273629532a13292302130)) = box29689_8_gram2_run0 := by decide +kernel

private def box29689_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram2_run0.bind (run row29689Orientation.signs 7 0x95b775a683965263a53240a15321))).map Grid.toRows)
private def box29689_8_gram2_run32 : Option (Grid 12) := box29689_8_gram2_run32Rows.map Grid.ofRows
private theorem box29689_8_gram2_run32_eq : (box29689_8_gram2_run0.bind (run row29689Orientation.signs 7 0x95b775a683965263a53240a15321)) = box29689_8_gram2_run32 := by decide +kernel

private theorem box29689_8_gram2_run : box29689_8_gram1_left.bind (run row29689Orientation.signs 39 0x95b775a683965263a53240a1532152635321a47052639653532197a340a152639651a931532121a095b797a392a35263975361a2a132a9318321532121a0526373a263a273629532a13292302130) = box29689_8_gram2_run32 :=
  run_from_eq row29689Orientation.signs 32 7 0x95b775a683965263a53240a1532152635321a47052639653532197a340a152639651a931532121a095b797a392a35263975361a2a132a9318321532121a0526373a263a273629532a13292302130 box29689_8_gram2_run0_eq (box29689_8_gram2_run32_eq)

private def box29689_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_8_gram2_run32 0 0 2 3 (40183588798173) false).map Grid.toRows)
private def box29689_8_gram2_left : Option (Grid 12) := box29689_8_gram2_leftRows.map Grid.ofRows
private theorem box29689_8_gram2_left_eq : splitChild? row29689Orientation.signs box29689_8_gram2_run32 0 0 2 3 (40183588798173) false = box29689_8_gram2_left := by decide +kernel

private def box29689_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_8_gram2_run32 0 0 2 3 (40183588798173) true).map Grid.toRows)
private def box29689_8_gram2_right : Option (Grid 12) := box29689_8_gram2_rightRows.map Grid.ofRows
private theorem box29689_8_gram2_right_eq : splitChild? row29689Orientation.signs box29689_8_gram2_run32 0 0 2 3 (40183588798173) true = box29689_8_gram2_right := by decide +kernel

private def box29689_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram2_left.bind (run row29689Orientation.signs 25 0xa051502121a0a5b995b750b7b09775a6a9b5b07597a3a563526373a263a270a2a932a532a132a03290329521532192302130))).map Grid.toRows)
private def box29689_8_gram3_run0 : Option (Grid 12) := box29689_8_gram3_run0Rows.map Grid.ofRows
private theorem box29689_8_gram3_run0_eq : (box29689_8_gram2_left.bind (run row29689Orientation.signs 25 0xa051502121a0a5b995b750b7b09775a6a9b5b07597a3a563526373a263a270a2a932a532a132a03290329521532192302130)) = box29689_8_gram3_run0 := by decide +kernel

private theorem box29689_8_gram3_run : box29689_8_gram2_left.bind (run row29689Orientation.signs 25 0xa051502121a0a5b995b750b7b09775a6a9b5b07597a3a563526373a263a270a2a932a532a132a03290329521532192302130) = box29689_8_gram3_run0 :=
  box29689_8_gram3_run0_eq

def box29689_8_gram3 : Tree 12 := .close 25 0xa051502121a0a5b995b750b7b09775a6a9b5b07597a3a563526373a263a270a2a932a532a132a03290329521532192302130
private theorem box29689_8_gram3_checked : box29689_8_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box29689_8_gram3_run (by decide +kernel)

private def box29689_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram2_right.bind (run row29689Orientation.signs 32 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321b7a09740b29895b7b09775a6839681969486b375b275b07597a35093526397539653b3a27062b83296328632a53240a1a931963150315321b2a0b870a47095b7b09775a68396b375b275b075807497a392a3b093a5635263965387a273a263a271a261a260a2a932a832a532a132a0329032803240a1503153215021a4702130))).map Grid.toRows)
private def box29689_8_gram4_run0 : Option (Grid 12) := box29689_8_gram4_run0Rows.map Grid.ofRows
private theorem box29689_8_gram4_run0_eq : (box29689_8_gram2_right.bind (run row29689Orientation.signs 32 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321b7a09740b29895b7b09775a6839681969486b375b275b07597a35093526397539653b3a27062b83296328632a53240a1a931963150315321b2a0b870a47095b7b09775a68396b375b275b075807497a392a3b093a5635263965387a273a263a271a261a260a2a932a832a532a132a0329032803240a1503153215021a4702130)) = box29689_8_gram4_run0 := by decide +kernel

private def box29689_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram4_run0.bind (run row29689Orientation.signs 32 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321b7a09740b29895b7b09775a6839681969486b375b275b07597a35093526397539653b3a27062b83296328632a53240a1a931963150315321b2a0b870a47095b7))).map Grid.toRows)
private def box29689_8_gram4_run32 : Option (Grid 12) := box29689_8_gram4_run32Rows.map Grid.ofRows
private theorem box29689_8_gram4_run32_eq : (box29689_8_gram4_run0.bind (run row29689Orientation.signs 32 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321b7a09740b29895b7b09775a6839681969486b375b275b07597a35093526397539653b3a27062b83296328632a53240a1a931963150315321b2a0b870a47095b7)) = box29689_8_gram4_run32 := by decide +kernel

private def box29689_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram4_run32.bind (run row29689Orientation.signs 21 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321))).map Grid.toRows)
private def box29689_8_gram4_run64 : Option (Grid 12) := box29689_8_gram4_run64Rows.map Grid.ofRows
private theorem box29689_8_gram4_run64_eq : (box29689_8_gram4_run32.bind (run row29689Orientation.signs 21 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321)) = box29689_8_gram4_run64 := by decide +kernel

private theorem box29689_8_gram4_run : box29689_8_gram2_right.bind (run row29689Orientation.signs 85 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321b7a09740b29895b7b09775a6839681969486b375b275b07597a35093526397539653b3a27062b83296328632a53240a1a931963150315321b2a0b870a47095b7b09775a68396b375b275b075807497a392a3b093a5635263965387a273a263a271a261a260a2a932a832a532a132a0329032803240a1503153215021a4702130) = box29689_8_gram4_run64 :=
  run_from_eq row29689Orientation.signs 32 53 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321b7a09740b29895b7b09775a6839681969486b375b275b07597a35093526397539653b3a27062b83296328632a53240a1a931963150315321b2a0b870a47095b7b09775a68396b375b275b075807497a392a3b093a5635263965387a273a263a271a261a260a2a932a832a532a132a0329032803240a1503153215021a4702130 box29689_8_gram4_run0_eq (run_from_eq row29689Orientation.signs 32 21 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321b7a09740b29895b7b09775a6839681969486b375b275b07597a35093526397539653b3a27062b83296328632a53240a1a931963150315321b2a0b870a47095b7 box29689_8_gram4_run32_eq (box29689_8_gram4_run64_eq))

def box29689_8_gram4 : Tree 12 := .close 85 0x83528591529192819251532183b995b775a69186b37581745263975387a2b832a8328632a53287215321b7a09740b29895b7b09775a6839681969486b375b275b07597a35093526397539653b3a27062b83296328632a53240a1a931963150315321b2a0b870a47095b7b09775a68396b375b275b075807497a392a3b093a5635263965387a273a263a271a261a260a2a932a832a532a132a0329032803240a1503153215021a4702130
private theorem box29689_8_gram4_checked : box29689_8_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box29689_8_gram4_run (by decide +kernel)

def box29689_8_gram2 : Tree 12 := .split 39 0x95b775a683965263a53240a1532152635321a47052639653532197a340a152639651a931532121a095b797a392a35263975361a2a132a9318321532121a0526373a263a273629532a13292302130 2 3 (40183588798173) box29689_8_gram3 box29689_8_gram4
private theorem box29689_8_gram2_checked : box29689_8_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box29689_8_gram2_run box29689_8_gram2_left_eq box29689_8_gram2_right_eq box29689_8_gram3_checked box29689_8_gram4_checked

private def box29689_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram1_right.bind (run row29689Orientation.signs 4 0x92a1a13295212130))).map Grid.toRows)
private def box29689_8_gram5_run0 : Option (Grid 12) := box29689_8_gram5_run0Rows.map Grid.ofRows
private theorem box29689_8_gram5_run0_eq : (box29689_8_gram1_right.bind (run row29689Orientation.signs 4 0x92a1a13295212130)) = box29689_8_gram5_run0 := by decide +kernel

private theorem box29689_8_gram5_run : box29689_8_gram1_right.bind (run row29689Orientation.signs 4 0x92a1a13295212130) = box29689_8_gram5_run0 :=
  box29689_8_gram5_run0_eq

private def box29689_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_8_gram5_run0 0 0 2 3 (71739328666021) false).map Grid.toRows)
private def box29689_8_gram5_left : Option (Grid 12) := box29689_8_gram5_leftRows.map Grid.ofRows
private theorem box29689_8_gram5_left_eq : splitChild? row29689Orientation.signs box29689_8_gram5_run0 0 0 2 3 (71739328666021) false = box29689_8_gram5_left := by decide +kernel

private def box29689_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_8_gram5_run0 0 0 2 3 (71739328666021) true).map Grid.toRows)
private def box29689_8_gram5_right : Option (Grid 12) := box29689_8_gram5_rightRows.map Grid.ofRows
private theorem box29689_8_gram5_right_eq : splitChild? row29689Orientation.signs box29689_8_gram5_run0 0 0 2 3 (71739328666021) true = box29689_8_gram5_right := by decide +kernel

private def box29689_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram5_left.bind (run row29689Orientation.signs 32 0x43204298439694869684946396539253438264729632863243a142a140a192815321a470429895b775a68396948692848364816452639653863294a143a142a140a1a5215321a4706470427083969486526397539653706240a196819481962183215321a47095b7816497a392a35263975373a263a261a260a27362a132a03240a1a9212130))).map Grid.toRows)
private def box29689_8_gram6_run0 : Option (Grid 12) := box29689_8_gram6_run0Rows.map Grid.ofRows
private theorem box29689_8_gram6_run0_eq : (box29689_8_gram5_left.bind (run row29689Orientation.signs 32 0x43204298439694869684946396539253438264729632863243a142a140a192815321a470429895b775a68396948692848364816452639653863294a143a142a140a1a5215321a4706470427083969486526397539653706240a196819481962183215321a47095b7816497a392a35263975373a263a261a260a27362a132a03240a1a9212130)) = box29689_8_gram6_run0 := by decide +kernel

private def box29689_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram6_run0.bind (run row29689Orientation.signs 32 0x43204298439694869684946396539253438264729632863243a142a140a192815321a470429895b775a68396948692848364816452639653863294a143a142a140a1a5215321))).map Grid.toRows)
private def box29689_8_gram6_run32 : Option (Grid 12) := box29689_8_gram6_run32Rows.map Grid.ofRows
private theorem box29689_8_gram6_run32_eq : (box29689_8_gram6_run0.bind (run row29689Orientation.signs 32 0x43204298439694869684946396539253438264729632863243a142a140a192815321a470429895b775a68396948692848364816452639653863294a143a142a140a1a5215321)) = box29689_8_gram6_run32 := by decide +kernel

private def box29689_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram6_run32.bind (run row29689Orientation.signs 3 0x432042984396))).map Grid.toRows)
private def box29689_8_gram6_run64 : Option (Grid 12) := box29689_8_gram6_run64Rows.map Grid.ofRows
private theorem box29689_8_gram6_run64_eq : (box29689_8_gram6_run32.bind (run row29689Orientation.signs 3 0x432042984396)) = box29689_8_gram6_run64 := by decide +kernel

private theorem box29689_8_gram6_run : box29689_8_gram5_left.bind (run row29689Orientation.signs 67 0x43204298439694869684946396539253438264729632863243a142a140a192815321a470429895b775a68396948692848364816452639653863294a143a142a140a1a5215321a4706470427083969486526397539653706240a196819481962183215321a47095b7816497a392a35263975373a263a261a260a27362a132a03240a1a9212130) = box29689_8_gram6_run64 :=
  run_from_eq row29689Orientation.signs 32 35 0x43204298439694869684946396539253438264729632863243a142a140a192815321a470429895b775a68396948692848364816452639653863294a143a142a140a1a5215321a4706470427083969486526397539653706240a196819481962183215321a47095b7816497a392a35263975373a263a261a260a27362a132a03240a1a9212130 box29689_8_gram6_run0_eq (run_from_eq row29689Orientation.signs 32 3 0x43204298439694869684946396539253438264729632863243a142a140a192815321a470429895b775a68396948692848364816452639653863294a143a142a140a1a5215321 box29689_8_gram6_run32_eq (box29689_8_gram6_run64_eq))

def box29689_8_gram6 : Tree 12 := .close 67 0x43204298439694869684946396539253438264729632863243a142a140a192815321a470429895b775a68396948692848364816452639653863294a143a142a140a1a5215321a4706470427083969486526397539653706240a196819481962183215321a47095b7816497a392a35263975373a263a261a260a27362a132a03240a1a9212130
private theorem box29689_8_gram6_checked : box29689_8_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box29689_8_gram6_run (by decide +kernel)

private def box29689_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram5_right.bind (run row29689Orientation.signs 18 0x312021988174876383929132928186218321816492a373a263a271a261a2a132a9212130))).map Grid.toRows)
private def box29689_8_gram7_run0 : Option (Grid 12) := box29689_8_gram7_run0Rows.map Grid.ofRows
private theorem box29689_8_gram7_run0_eq : (box29689_8_gram5_right.bind (run row29689Orientation.signs 18 0x312021988174876383929132928186218321816492a373a263a271a261a2a132a9212130)) = box29689_8_gram7_run0 := by decide +kernel

private theorem box29689_8_gram7_run : box29689_8_gram5_right.bind (run row29689Orientation.signs 18 0x312021988174876383929132928186218321816492a373a263a271a261a2a132a9212130) = box29689_8_gram7_run0 :=
  box29689_8_gram7_run0_eq

def box29689_8_gram7 : Tree 12 := .close 18 0x312021988174876383929132928186218321816492a373a263a271a261a2a132a9212130
private theorem box29689_8_gram7_checked : box29689_8_gram7.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box29689_8_gram7_run (by decide +kernel)

def box29689_8_gram5 : Tree 12 := .split 4 0x92a1a13295212130 2 3 (71739328666021) box29689_8_gram6 box29689_8_gram7
private theorem box29689_8_gram5_checked : box29689_8_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_8_gram5_run box29689_8_gram5_left_eq box29689_8_gram5_right_eq box29689_8_gram6_checked box29689_8_gram7_checked

def box29689_8_gram1 : Tree 12 := .split 2 0xa1865263 2 3 (55961458732097) box29689_8_gram2 box29689_8_gram5
private theorem box29689_8_gram1_checked : box29689_8_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_8_gram1_run box29689_8_gram1_left_eq box29689_8_gram1_right_eq box29689_8_gram2_checked box29689_8_gram5_checked

private def box29689_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram0_right.bind (run row29689Orientation.signs 32 0x219892b7b29797b5817497a3b293a9639763756387a2b3a273a263a273627162963295329132613292a1968192815231a821872195215321213032108164526363a27162a132613253212130321052632130))).map Grid.toRows)
private def box29689_8_gram8_run0 : Option (Grid 12) := box29689_8_gram8_run0Rows.map Grid.ofRows
private theorem box29689_8_gram8_run0_eq : (box29689_8_gram0_right.bind (run row29689Orientation.signs 32 0x219892b7b29797b5817497a3b293a9639763756387a2b3a273a263a273627162963295329132613292a1968192815231a821872195215321213032108164526363a27162a132613253212130321052632130)) = box29689_8_gram8_run0 := by decide +kernel

private def box29689_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_8_gram8_run0.bind (run row29689Orientation.signs 9 0x219892b7b29797b5817497a3b293a9639763))).map Grid.toRows)
private def box29689_8_gram8_run32 : Option (Grid 12) := box29689_8_gram8_run32Rows.map Grid.ofRows
private theorem box29689_8_gram8_run32_eq : (box29689_8_gram8_run0.bind (run row29689Orientation.signs 9 0x219892b7b29797b5817497a3b293a9639763)) = box29689_8_gram8_run32 := by decide +kernel

private theorem box29689_8_gram8_run : box29689_8_gram0_right.bind (run row29689Orientation.signs 41 0x219892b7b29797b5817497a3b293a9639763756387a2b3a273a263a273627162963295329132613292a1968192815231a821872195215321213032108164526363a27162a132613253212130321052632130) = box29689_8_gram8_run32 :=
  run_from_eq row29689Orientation.signs 32 9 0x219892b7b29797b5817497a3b293a9639763756387a2b3a273a263a273627162963295329132613292a1968192815231a821872195215321213032108164526363a27162a132613253212130321052632130 box29689_8_gram8_run0_eq (box29689_8_gram8_run32_eq)

def box29689_8_gram8 : Tree 12 := .close 41 0x219892b7b29797b5817497a3b293a9639763756387a2b3a273a263a273627162963295329132613292a1968192815231a821872195215321213032108164526363a27162a132613253212130321052632130
private theorem box29689_8_gram8_checked : box29689_8_gram8.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_8_gram8_run (by decide +kernel)

def box29689_8_gram0 : Tree 12 := .split 11 0x3210216061a4a470706260a2b2a760a7965381a2a862 2 3 (87517198599945) box29689_8_gram1 box29689_8_gram8
private theorem box29689_8_gram0_checked : box29689_8_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_8_start = true :=
  Tree.checkToFrom_split_eq box29689_8_gram0_run box29689_8_gram0_left_eq box29689_8_gram0_right_eq box29689_8_gram1_checked box29689_8_gram8_checked

def box29689_8 : CoherenceTree 12 := .box box29689_8_gram0

theorem box29689_8_checked : box29689_8.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29689_8_gram0)
    box29689_8_start_eq box29689_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
