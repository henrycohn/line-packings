module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box05.Bounds

/-! # Gram checks for row 22706 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram0_left.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22706_5_gram1_run0 : Option (Grid 12) := box22706_5_gram1_run0Rows.map Grid.ofRows
private theorem box22706_5_gram1_run0_eq : (box22706_5_gram0_left.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box22706_5_gram1_run0 := by decide +kernel

private theorem box22706_5_gram1_run : box22706_5_gram0_left.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box22706_5_gram1_run0 :=
  box22706_5_gram1_run0_eq

private def box22706_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram1_run0 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box22706_5_gram1_left : Option (Grid 12) := box22706_5_gram1_leftRows.map Grid.ofRows
private theorem box22706_5_gram1_left_eq : splitChild? row22706Orientation.signs box22706_5_gram1_run0 0 0 4 5 (69132184190016) false = box22706_5_gram1_left := by decide +kernel

private def box22706_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram1_run0 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box22706_5_gram1_right : Option (Grid 12) := box22706_5_gram1_rightRows.map Grid.ofRows
private theorem box22706_5_gram1_right_eq : splitChild? row22706Orientation.signs box22706_5_gram1_run0 0 0 4 5 (69132184190016) true = box22706_5_gram1_right := by decide +kernel

private def box22706_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram1_left.bind (run row22706Orientation.signs 31 0x4395956292a3a253a341534132a0a9404395a15490a3a253956254a1a051a34192a032a0a940a15495a390a3a25354a1a051a34195645064a15443516540))).map Grid.toRows)
private def box22706_5_gram2_run0 : Option (Grid 12) := box22706_5_gram2_run0Rows.map Grid.ofRows
private theorem box22706_5_gram2_run0_eq : (box22706_5_gram1_left.bind (run row22706Orientation.signs 31 0x4395956292a3a253a341534132a0a9404395a15490a3a253956254a1a051a34192a032a0a940a15495a390a3a25354a1a051a34195645064a15443516540)) = box22706_5_gram2_run0 := by decide +kernel

private theorem box22706_5_gram2_run : box22706_5_gram1_left.bind (run row22706Orientation.signs 31 0x4395956292a3a253a341534132a0a9404395a15490a3a253956254a1a051a34192a032a0a940a15495a390a3a25354a1a051a34195645064a15443516540) = box22706_5_gram2_run0 :=
  box22706_5_gram2_run0_eq

def box22706_5_gram2 : Tree 12 := .close 31 0x4395956292a3a253a341534132a0a9404395a15490a3a253956254a1a051a34192a032a0a940a15495a390a3a25354a1a051a34195645064a15443516540
private theorem box22706_5_gram2_checked : box22706_5_gram2.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram2_run (by decide +kernel)

private def box22706_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram1_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
private def box22706_5_gram3_run0 : Option (Grid 12) := box22706_5_gram3_run0Rows.map Grid.ofRows
private theorem box22706_5_gram3_run0_eq : (box22706_5_gram1_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_5_gram3_run0 := by decide +kernel

private theorem box22706_5_gram3_run : box22706_5_gram1_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_5_gram3_run0 :=
  box22706_5_gram3_run0_eq

private def box22706_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram3_run0 0 0 0 5 (163003265537630) false).map Grid.toRows)
private def box22706_5_gram3_left : Option (Grid 12) := box22706_5_gram3_leftRows.map Grid.ofRows
private theorem box22706_5_gram3_left_eq : splitChild? row22706Orientation.signs box22706_5_gram3_run0 0 0 0 5 (163003265537630) false = box22706_5_gram3_left := by decide +kernel

private def box22706_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram3_run0 0 0 0 5 (163003265537630) true).map Grid.toRows)
private def box22706_5_gram3_right : Option (Grid 12) := box22706_5_gram3_rightRows.map Grid.ofRows
private theorem box22706_5_gram3_right_eq : splitChild? row22706Orientation.signs box22706_5_gram3_run0 0 0 0 5 (163003265537630) true = box22706_5_gram3_right := by decide +kernel

private def box22706_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram3_left.bind (run row22706Orientation.signs 32 0xa3523251a260a350a250a6402130532053103210a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a974a754a1549753a253a7327532537173514351a0514051a341a32150216490956054602150a640954065402130531032107385a253956260524351a0514051a34150216490215085302130532032106052435180515021215065405310))).map Grid.toRows)
private def box22706_5_gram4_run0 : Option (Grid 12) := box22706_5_gram4_run0Rows.map Grid.ofRows
private theorem box22706_5_gram4_run0_eq : (box22706_5_gram3_left.bind (run row22706Orientation.signs 32 0xa3523251a260a350a250a6402130532053103210a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a974a754a1549753a253a7327532537173514351a0514051a341a32150216490956054602150a640954065402130531032107385a253956260524351a0514051a34150216490215085302130532032106052435180515021215065405310)) = box22706_5_gram4_run0 := by decide +kernel

private def box22706_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram4_run0.bind (run row22706Orientation.signs 32 0xa3523251a260a350a250a6402130532053103210a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a974a754a1549753a253a7327532537173514351a0514051a341a3215021))).map Grid.toRows)
private def box22706_5_gram4_run32 : Option (Grid 12) := box22706_5_gram4_run32Rows.map Grid.ofRows
private theorem box22706_5_gram4_run32_eq : (box22706_5_gram4_run0.bind (run row22706Orientation.signs 32 0xa3523251a260a350a250a6402130532053103210a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a974a754a1549753a253a7327532537173514351a0514051a341a3215021)) = box22706_5_gram4_run32 := by decide +kernel

private def box22706_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram4_run32.bind (run row22706Orientation.signs 10 0xa3523251a260a350a250a6402130532053103210))).map Grid.toRows)
private def box22706_5_gram4_run64 : Option (Grid 12) := box22706_5_gram4_run64Rows.map Grid.ofRows
private theorem box22706_5_gram4_run64_eq : (box22706_5_gram4_run32.bind (run row22706Orientation.signs 10 0xa3523251a260a350a250a6402130532053103210)) = box22706_5_gram4_run64 := by decide +kernel

private theorem box22706_5_gram4_run : box22706_5_gram3_left.bind (run row22706Orientation.signs 74 0xa3523251a260a350a250a6402130532053103210a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a974a754a1549753a253a7327532537173514351a0514051a341a32150216490956054602150a640954065402130531032107385a253956260524351a0514051a34150216490215085302130532032106052435180515021215065405310) = box22706_5_gram4_run64 :=
  run_from_eq row22706Orientation.signs 32 42 0xa3523251a260a350a250a6402130532053103210a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a974a754a1549753a253a7327532537173514351a0514051a341a32150216490956054602150a640954065402130531032107385a253956260524351a0514051a34150216490215085302130532032106052435180515021215065405310 box22706_5_gram4_run0_eq (run_from_eq row22706Orientation.signs 32 10 0xa3523251a260a350a250a6402130532053103210a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a974a754a1549753a253a7327532537173514351a0514051a341a3215021 box22706_5_gram4_run32_eq (box22706_5_gram4_run64_eq))

def box22706_5_gram4 : Tree 12 := .close 74 0xa3523251a260a350a250a6402130532053103210a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a974a754a1549753a253a7327532537173514351a0514051a341a32150216490956054602150a640954065402130531032107385a253956260524351a0514051a34150216490215085302130532032106052435180515021215065405310
private theorem box22706_5_gram4_checked : box22706_5_gram4.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram4_run (by decide +kernel)

private theorem box22706_5_gram5_run : box22706_5_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_5_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_5_gram3_right

private def box22706_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram3_right 0 0 4 5 (91944236588365) false).map Grid.toRows)
private def box22706_5_gram5_left : Option (Grid 12) := box22706_5_gram5_leftRows.map Grid.ofRows
private theorem box22706_5_gram5_left_eq : splitChild? row22706Orientation.signs box22706_5_gram3_right 0 0 4 5 (91944236588365) false = box22706_5_gram5_left := by decide +kernel

private def box22706_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram3_right 0 0 4 5 (91944236588365) true).map Grid.toRows)
private def box22706_5_gram5_right : Option (Grid 12) := box22706_5_gram5_rightRows.map Grid.ofRows
private theorem box22706_5_gram5_right_eq : splitChild? row22706Orientation.signs box22706_5_gram3_right 0 0 4 5 (91944236588365) true = box22706_5_gram5_right := by decide +kernel

private def box22706_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram5_left.bind (run row22706Orientation.signs 5 0x9562a341a15443516540))).map Grid.toRows)
private def box22706_5_gram6_run0 : Option (Grid 12) := box22706_5_gram6_run0Rows.map Grid.ofRows
private theorem box22706_5_gram6_run0_eq : (box22706_5_gram5_left.bind (run row22706Orientation.signs 5 0x9562a341a15443516540)) = box22706_5_gram6_run0 := by decide +kernel

private theorem box22706_5_gram6_run : box22706_5_gram5_left.bind (run row22706Orientation.signs 5 0x9562a341a15443516540) = box22706_5_gram6_run0 :=
  box22706_5_gram6_run0_eq

private def box22706_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram6_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22706_5_gram6_left : Option (Grid 12) := box22706_5_gram6_leftRows.map Grid.ofRows
private theorem box22706_5_gram6_left_eq : splitChild? row22706Orientation.signs box22706_5_gram6_run0 0 0 0 5 (184503882058870) false = box22706_5_gram6_left := by decide +kernel

private def box22706_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram6_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22706_5_gram6_right : Option (Grid 12) := box22706_5_gram6_rightRows.map Grid.ofRows
private theorem box22706_5_gram6_right_eq : splitChild? row22706Orientation.signs box22706_5_gram6_run0 0 0 0 5 (184503882058870) true = box22706_5_gram6_right := by decide +kernel

private def box22706_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram6_left.bind (run row22706Orientation.signs 32 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a260527532a6b0b4a06490b460a64065403210b0a6b29692a3b083a2532153b9a2b3a2b0a2b0626052a341b2a64395a25395628051a34192a06490a6406540213032104395a253956260528571a341a32192a06490a94095406540843021303210847571a4a754a753a2536052a35173514351a0518051405185313250215065405310))).map Grid.toRows)
private def box22706_5_gram7_run0 : Option (Grid 12) := box22706_5_gram7_run0Rows.map Grid.ofRows
private theorem box22706_5_gram7_run0_eq : (box22706_5_gram6_left.bind (run row22706Orientation.signs 32 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a260527532a6b0b4a06490b460a64065403210b0a6b29692a3b083a2532153b9a2b3a2b0a2b0626052a341b2a64395a25395628051a34192a06490a6406540213032104395a253956260528571a341a32192a06490a94095406540843021303210847571a4a754a753a2536052a35173514351a0518051405185313250215065405310)) = box22706_5_gram7_run0 := by decide +kernel

private def box22706_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram7_run0.bind (run row22706Orientation.signs 32 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a260527532a6b0b4a06490b460a64065403210b0a6b29692a3b083a2532153b9a2b3a2b0a2b0626052a341b2a64395a25395628051a34192a06490a640654021303210))).map Grid.toRows)
private def box22706_5_gram7_run32 : Option (Grid 12) := box22706_5_gram7_run32Rows.map Grid.ofRows
private theorem box22706_5_gram7_run32_eq : (box22706_5_gram7_run0.bind (run row22706Orientation.signs 32 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a260527532a6b0b4a06490b460a64065403210b0a6b29692a3b083a2532153b9a2b3a2b0a2b0626052a341b2a64395a25395628051a34192a06490a640654021303210)) = box22706_5_gram7_run32 := by decide +kernel

private def box22706_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram7_run32.bind (run row22706Orientation.signs 15 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a26052))).map Grid.toRows)
private def box22706_5_gram7_run64 : Option (Grid 12) := box22706_5_gram7_run64Rows.map Grid.ofRows
private theorem box22706_5_gram7_run64_eq : (box22706_5_gram7_run32.bind (run row22706Orientation.signs 15 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a26052)) = box22706_5_gram7_run64 := by decide +kernel

private theorem box22706_5_gram7_run : box22706_5_gram6_left.bind (run row22706Orientation.signs 79 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a260527532a6b0b4a06490b460a64065403210b0a6b29692a3b083a2532153b9a2b3a2b0a2b0626052a341b2a64395a25395628051a34192a06490a6406540213032104395a253956260528571a341a32192a06490a94095406540843021303210847571a4a754a753a2536052a35173514351a0518051405185313250215065405310) = box22706_5_gram7_run64 :=
  run_from_eq row22706Orientation.signs 32 47 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a260527532a6b0b4a06490b460a64065403210b0a6b29692a3b083a2532153b9a2b3a2b0a2b0626052a341b2a64395a25395628051a34192a06490a6406540213032104395a253956260528571a341a32192a06490a94095406540843021303210847571a4a754a753a2536052a35173514351a0518051405185313250215065405310 box22706_5_gram7_run0_eq (run_from_eq row22706Orientation.signs 32 15 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a260527532a6b0b4a06490b460a64065403210b0a6b29692a3b083a2532153b9a2b3a2b0a2b0626052a341b2a64395a25395628051a34192a06490a640654021303210 box22706_5_gram7_run32_eq (box22706_5_gram7_run64_eq))

def box22706_5_gram7 : Tree 12 := .close 79 0xb485847585b4b564b4a06490b460b5408430a0b680b4b064b083b3a260527532a6b0b4a06490b460a64065403210b0a6b29692a3b083a2532153b9a2b3a2b0a2b0626052a341b2a64395a25395628051a34192a06490a6406540213032104395a253956260528571a341a32192a06490a94095406540843021303210847571a4a754a753a2536052a35173514351a0518051405185313250215065405310
private theorem box22706_5_gram7_checked : box22706_5_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram7_run (by decide +kernel)

private def box22706_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram6_right.bind (run row22706Orientation.signs 13 0x6490b5a26052a73265403210a2532153a351a051405121505310))).map Grid.toRows)
private def box22706_5_gram8_run0 : Option (Grid 12) := box22706_5_gram8_run0Rows.map Grid.ofRows
private theorem box22706_5_gram8_run0_eq : (box22706_5_gram6_right.bind (run row22706Orientation.signs 13 0x6490b5a26052a73265403210a2532153a351a051405121505310)) = box22706_5_gram8_run0 := by decide +kernel

private theorem box22706_5_gram8_run : box22706_5_gram6_right.bind (run row22706Orientation.signs 13 0x6490b5a26052a73265403210a2532153a351a051405121505310) = box22706_5_gram8_run0 :=
  box22706_5_gram8_run0_eq

private def box22706_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram8_run0 0 0 4 5 (80538210389190) false).map Grid.toRows)
private def box22706_5_gram8_left : Option (Grid 12) := box22706_5_gram8_leftRows.map Grid.ofRows
private theorem box22706_5_gram8_left_eq : splitChild? row22706Orientation.signs box22706_5_gram8_run0 0 0 4 5 (80538210389190) false = box22706_5_gram8_left := by decide +kernel

private def box22706_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram8_run0 0 0 4 5 (80538210389190) true).map Grid.toRows)
private def box22706_5_gram8_right : Option (Grid 12) := box22706_5_gram8_rightRows.map Grid.ofRows
private theorem box22706_5_gram8_right_eq : splitChild? row22706Orientation.signs box22706_5_gram8_run0 0 0 4 5 (80538210389190) true = box22706_5_gram8_right := by decide +kernel

private def box22706_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram8_left.bind (run row22706Orientation.signs 32 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341903182bab296439561757654915492a361939143b9a2b1a29562635260527642a8327532b781a34140316490a940b29643957354915492a390a3a25342539143b9a2b1a295628271a341b296439592a3a2532153b9a2956292a032a0a9406540b2a692a3a253a051a341a640954071a470a4a754a154a0546052435140516540))).map Grid.toRows)
private def box22706_5_gram9_run0 : Option (Grid 12) := box22706_5_gram9_run0Rows.map Grid.ofRows
private theorem box22706_5_gram9_run0_eq : (box22706_5_gram8_left.bind (run row22706Orientation.signs 32 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341903182bab296439561757654915492a361939143b9a2b1a29562635260527642a8327532b781a34140316490a940b29643957354915492a390a3a25342539143b9a2b1a295628271a341b296439592a3a2532153b9a2956292a032a0a9406540b2a692a3a253a051a341a640954071a470a4a754a154a0546052435140516540)) = box22706_5_gram9_run0 := by decide +kernel

private def box22706_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram9_run0.bind (run row22706Orientation.signs 32 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341903182bab296439561757654915492a361939143b9a2b1a29562635260527642a8327532b781a34140316490a940b29643957354915492a390a3a25342539143))).map Grid.toRows)
private def box22706_5_gram9_run32 : Option (Grid 12) := box22706_5_gram9_run32Rows.map Grid.ofRows
private theorem box22706_5_gram9_run32_eq : (box22706_5_gram9_run0.bind (run row22706Orientation.signs 32 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341903182bab296439561757654915492a361939143b9a2b1a29562635260527642a8327532b781a34140316490a940b29643957354915492a390a3a25342539143)) = box22706_5_gram9_run32 := by decide +kernel

private def box22706_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram9_run32.bind (run row22706Orientation.signs 24 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341))).map Grid.toRows)
private def box22706_5_gram9_run64 : Option (Grid 12) := box22706_5_gram9_run64Rows.map Grid.ofRows
private theorem box22706_5_gram9_run64_eq : (box22706_5_gram9_run32.bind (run row22706Orientation.signs 24 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341)) = box22706_5_gram9_run64 := by decide +kernel

private theorem box22706_5_gram9_run : box22706_5_gram8_left.bind (run row22706Orientation.signs 88 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341903182bab296439561757654915492a361939143b9a2b1a29562635260527642a8327532b781a34140316490a940b29643957354915492a390a3a25342539143b9a2b1a295628271a341b296439592a3a2532153b9a2956292a032a0a9406540b2a692a3a253a051a341a640954071a470a4a754a154a0546052435140516540) = box22706_5_gram9_run64 :=
  run_from_eq row22706Orientation.signs 32 56 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341903182bab296439561757654915492a361939143b9a2b1a29562635260527642a8327532b781a34140316490a940b29643957354915492a390a3a25342539143b9a2b1a295628271a341b296439592a3a2532153b9a2956292a032a0a9406540b2a692a3a253a051a341a640954071a470a4a754a154a0546052435140516540 box22706_5_gram9_run0_eq (run_from_eq row22706Orientation.signs 32 24 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341903182bab296439561757654915492a361939143b9a2b1a29562635260527642a8327532b781a34140316490a940b29643957354915492a390a3a25342539143 box22706_5_gram9_run32_eq (box22706_5_gram9_run64_eq))

def box22706_5_gram9 : Tree 12 := .close 88 0xb574b764b5647654b4727532b781b4a06490b46073b8b29692a3b083a2534253b9a2b5a2b3a2b1a28072b761a3415341903182bab296439561757654915492a361939143b9a2b1a29562635260527642a8327532b781a34140316490a940b29643957354915492a390a3a25342539143b9a2b1a295628271a341b296439592a3a2532153b9a2956292a032a0a9406540b2a692a3a253a051a341a640954071a470a4a754a154a0546052435140516540
private theorem box22706_5_gram9_checked : box22706_5_gram9.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram9_run (by decide +kernel)

private def box22706_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram8_right.bind (run row22706Orientation.signs 32 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4b5a4b064b083b3a2b4a0b4606540b2968064b083b9a2b3a2b1a2b0a2605286b1b781b2968064b9a2b1a286b1843086bab29661a5b9a2b1a2b062a8328032827192a032a06490a6406540b2966154a2532153b9a2605292a032a06490a9406540b2a661a592a3a2536052a051a341a6406540b1a571a4a754a154a05443514051))).map Grid.toRows)
private def box22706_5_gram10_run0 : Option (Grid 12) := box22706_5_gram10_run0Rows.map Grid.ofRows
private theorem box22706_5_gram10_run0_eq : (box22706_5_gram8_right.bind (run row22706Orientation.signs 32 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4b5a4b064b083b3a2b4a0b4606540b2968064b083b9a2b3a2b1a2b0a2605286b1b781b2968064b9a2b1a286b1843086bab29661a5b9a2b1a2b062a8328032827192a032a06490a6406540b2966154a2532153b9a2605292a032a06490a9406540b2a661a592a3a2536052a051a341a6406540b1a571a4a754a154a05443514051)) = box22706_5_gram10_run0 := by decide +kernel

private def box22706_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram10_run0.bind (run row22706Orientation.signs 32 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4b5a4b064b083b3a2b4a0b4606540b2968064b083b9a2b3a2b1a2b0a2605286b1b781b2968064b9a2b1a286b1843086bab29661a5b9a2b1a2b062a83280328271))).map Grid.toRows)
private def box22706_5_gram10_run32 : Option (Grid 12) := box22706_5_gram10_run32Rows.map Grid.ofRows
private theorem box22706_5_gram10_run32_eq : (box22706_5_gram10_run0.bind (run row22706Orientation.signs 32 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4b5a4b064b083b3a2b4a0b4606540b2968064b083b9a2b3a2b1a2b0a2605286b1b781b2968064b9a2b1a286b1843086bab29661a5b9a2b1a2b062a83280328271)) = box22706_5_gram10_run32 := by decide +kernel

private def box22706_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram10_run32.bind (run row22706Orientation.signs 19 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4))).map Grid.toRows)
private def box22706_5_gram10_run64 : Option (Grid 12) := box22706_5_gram10_run64Rows.map Grid.ofRows
private theorem box22706_5_gram10_run64_eq : (box22706_5_gram10_run32.bind (run row22706Orientation.signs 19 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4)) = box22706_5_gram10_run64 := by decide +kernel

private theorem box22706_5_gram10_run : box22706_5_gram8_right.bind (run row22706Orientation.signs 83 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4b5a4b064b083b3a2b4a0b4606540b2968064b083b9a2b3a2b1a2b0a2605286b1b781b2968064b9a2b1a286b1843086bab29661a5b9a2b1a2b062a8328032827192a032a06490a6406540b2966154a2532153b9a2605292a032a06490a9406540b2a661a592a3a2536052a051a341a6406540b1a571a4a754a154a05443514051) = box22706_5_gram10_run64 :=
  run_from_eq row22706Orientation.signs 32 51 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4b5a4b064b083b3a2b4a0b4606540b2968064b083b9a2b3a2b1a2b0a2605286b1b781b2968064b9a2b1a286b1843086bab29661a5b9a2b1a2b062a8328032827192a032a06490a6406540b2966154a2532153b9a2605292a032a06490a9406540b2a661a592a3a2536052a051a341a6406540b1a571a4a754a154a05443514051 box22706_5_gram10_run0_eq (run_from_eq row22706Orientation.signs 32 19 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4b5a4b064b083b3a2b4a0b4606540b2968064b083b9a2b3a2b1a2b0a2605286b1b781b2968064b9a2b1a286b1843086bab29661a5b9a2b1a2b062a83280328271 box22706_5_gram10_run32_eq (box22706_5_gram10_run64_eq))

def box22706_5_gram10 : Tree 12 := .close 83 0x521021b821b7b187b296b1a5b7a4b574b564a754753282b1b781b4a0b460b94073b8b187b7a4b5a4b064b083b3a2b4a0b4606540b2968064b083b9a2b3a2b1a2b0a2605286b1b781b2968064b9a2b1a286b1843086bab29661a5b9a2b1a2b062a8328032827192a032a06490a6406540b2966154a2532153b9a2605292a032a06490a9406540b2a661a592a3a2536052a051a341a6406540b1a571a4a754a154a05443514051
private theorem box22706_5_gram10_checked : box22706_5_gram10.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box22706_5_gram10_run (by decide +kernel)

def box22706_5_gram8 : Tree 12 := .split 13 0x6490b5a26052a73265403210a2532153a351a051405121505310 4 5 (80538210389190) box22706_5_gram9 box22706_5_gram10
private theorem box22706_5_gram8_checked : box22706_5_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram8_run box22706_5_gram8_left_eq box22706_5_gram8_right_eq box22706_5_gram9_checked box22706_5_gram10_checked

def box22706_5_gram6 : Tree 12 := .split 5 0x9562a341a15443516540 0 5 (184503882058870) box22706_5_gram7 box22706_5_gram8
private theorem box22706_5_gram6_checked : box22706_5_gram6.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box22706_5_gram6_run box22706_5_gram6_left_eq box22706_5_gram6_right_eq box22706_5_gram7_checked box22706_5_gram8_checked

private def box22706_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram5_right.bind (run row22706Orientation.signs 3 0x6490a1544051))).map Grid.toRows)
private def box22706_5_gram11_run0 : Option (Grid 12) := box22706_5_gram11_run0Rows.map Grid.ofRows
private theorem box22706_5_gram11_run0_eq : (box22706_5_gram5_right.bind (run row22706Orientation.signs 3 0x6490a1544051)) = box22706_5_gram11_run0 := by decide +kernel

private theorem box22706_5_gram11_run : box22706_5_gram5_right.bind (run row22706Orientation.signs 3 0x6490a1544051) = box22706_5_gram11_run0 :=
  box22706_5_gram11_run0_eq

private def box22706_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram11_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22706_5_gram11_left : Option (Grid 12) := box22706_5_gram11_leftRows.map Grid.ofRows
private theorem box22706_5_gram11_left_eq : splitChild? row22706Orientation.signs box22706_5_gram11_run0 0 0 0 5 (184503882058870) false = box22706_5_gram11_left := by decide +kernel

private def box22706_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram11_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22706_5_gram11_right : Option (Grid 12) := box22706_5_gram11_rightRows.map Grid.ofRows
private theorem box22706_5_gram11_right_eq : splitChild? row22706Orientation.signs box22706_5_gram11_run0 0 0 0 5 (184503882058870) true = box22706_5_gram11_right := by decide +kernel

private def box22706_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram11_left.bind (run row22706Orientation.signs 32 0xa475a7b475b4b5a4b5747532b781b4a0b4603210a0b6b1a5b1a4b064a754b583b083b3a28051a321b4a0b46021303210b2a6b083a2532153b3a2b06275328571a321a64021303210b2a671a4a754a253a751a3416490a640213032106052753273514351a05180514051215065405310))).map Grid.toRows)
private def box22706_5_gram12_run0 : Option (Grid 12) := box22706_5_gram12_run0Rows.map Grid.ofRows
private theorem box22706_5_gram12_run0_eq : (box22706_5_gram11_left.bind (run row22706Orientation.signs 32 0xa475a7b475b4b5a4b5747532b781b4a0b4603210a0b6b1a5b1a4b064a754b583b083b3a28051a321b4a0b46021303210b2a6b083a2532153b3a2b06275328571a321a64021303210b2a671a4a754a253a751a3416490a640213032106052753273514351a05180514051215065405310)) = box22706_5_gram12_run0 := by decide +kernel

private def box22706_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram12_run0.bind (run row22706Orientation.signs 24 0xa475a7b475b4b5a4b5747532b781b4a0b4603210a0b6b1a5b1a4b064a754b583b083b3a28051a321b4a0b46021303210))).map Grid.toRows)
private def box22706_5_gram12_run32 : Option (Grid 12) := box22706_5_gram12_run32Rows.map Grid.ofRows
private theorem box22706_5_gram12_run32_eq : (box22706_5_gram12_run0.bind (run row22706Orientation.signs 24 0xa475a7b475b4b5a4b5747532b781b4a0b4603210a0b6b1a5b1a4b064a754b583b083b3a28051a321b4a0b46021303210)) = box22706_5_gram12_run32 := by decide +kernel

private theorem box22706_5_gram12_run : box22706_5_gram11_left.bind (run row22706Orientation.signs 56 0xa475a7b475b4b5a4b5747532b781b4a0b4603210a0b6b1a5b1a4b064a754b583b083b3a28051a321b4a0b46021303210b2a6b083a2532153b3a2b06275328571a321a64021303210b2a671a4a754a253a751a3416490a640213032106052753273514351a05180514051215065405310) = box22706_5_gram12_run32 :=
  run_from_eq row22706Orientation.signs 32 24 0xa475a7b475b4b5a4b5747532b781b4a0b4603210a0b6b1a5b1a4b064a754b583b083b3a28051a321b4a0b46021303210b2a6b083a2532153b3a2b06275328571a321a64021303210b2a671a4a754a253a751a3416490a640213032106052753273514351a05180514051215065405310 box22706_5_gram12_run0_eq (box22706_5_gram12_run32_eq)

def box22706_5_gram12 : Tree 12 := .close 56 0xa475a7b475b4b5a4b5747532b781b4a0b4603210a0b6b1a5b1a4b064a754b583b083b3a28051a321b4a0b46021303210b2a6b083a2532153b3a2b06275328571a321a64021303210b2a671a4a754a253a751a3416490a640213032106052753273514351a05180514051215065405310
private theorem box22706_5_gram12_checked : box22706_5_gram12.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram12_run (by decide +kernel)

private def box22706_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram11_right.bind (run row22706Orientation.signs 6 0x215332102153a05121505310))).map Grid.toRows)
private def box22706_5_gram13_run0 : Option (Grid 12) := box22706_5_gram13_run0Rows.map Grid.ofRows
private theorem box22706_5_gram13_run0_eq : (box22706_5_gram11_right.bind (run row22706Orientation.signs 6 0x215332102153a05121505310)) = box22706_5_gram13_run0 := by decide +kernel

private theorem box22706_5_gram13_run : box22706_5_gram11_right.bind (run row22706Orientation.signs 6 0x215332102153a05121505310) = box22706_5_gram13_run0 :=
  box22706_5_gram13_run0_eq

private def box22706_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram13_run0 0 0 4 5 (103350262787539) false).map Grid.toRows)
private def box22706_5_gram13_left : Option (Grid 12) := box22706_5_gram13_leftRows.map Grid.ofRows
private theorem box22706_5_gram13_left_eq : splitChild? row22706Orientation.signs box22706_5_gram13_run0 0 0 4 5 (103350262787539) false = box22706_5_gram13_left := by decide +kernel

private def box22706_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_5_gram13_run0 0 0 4 5 (103350262787539) true).map Grid.toRows)
private def box22706_5_gram13_right : Option (Grid 12) := box22706_5_gram13_rightRows.map Grid.ofRows
private theorem box22706_5_gram13_right_eq : splitChild? row22706Orientation.signs box22706_5_gram13_run0 0 0 4 5 (103350262787539) true = box22706_5_gram13_right := by decide +kernel

private def box22706_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram13_left.bind (run row22706Orientation.signs 32 0x21b8b187b296b7a4b1a4b9a0b4a0b460b083b3a2b29680b4b064b9a0b4a0b064b054b083b3a2b062b4a08430b2a6b4a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a051a341a640a154a05443514051))).map Grid.toRows)
private def box22706_5_gram14_run0 : Option (Grid 12) := box22706_5_gram14_run0Rows.map Grid.ofRows
private theorem box22706_5_gram14_run0_eq : (box22706_5_gram13_left.bind (run row22706Orientation.signs 32 0x21b8b187b296b7a4b1a4b9a0b4a0b460b083b3a2b29680b4b064b9a0b4a0b064b054b083b3a2b062b4a08430b2a6b4a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a051a341a640a154a05443514051)) = box22706_5_gram14_run0 := by decide +kernel

private def box22706_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram14_run0.bind (run row22706Orientation.signs 15 0x21b8b187b296b7a4b1a4b9a0b4a0b460b083b3a2b29680b4b064b9a0b4a0))).map Grid.toRows)
private def box22706_5_gram14_run32 : Option (Grid 12) := box22706_5_gram14_run32Rows.map Grid.ofRows
private theorem box22706_5_gram14_run32_eq : (box22706_5_gram14_run0.bind (run row22706Orientation.signs 15 0x21b8b187b296b7a4b1a4b9a0b4a0b460b083b3a2b29680b4b064b9a0b4a0)) = box22706_5_gram14_run32 := by decide +kernel

private theorem box22706_5_gram14_run : box22706_5_gram13_left.bind (run row22706Orientation.signs 47 0x21b8b187b296b7a4b1a4b9a0b4a0b460b083b3a2b29680b4b064b9a0b4a0b064b054b083b3a2b062b4a08430b2a6b4a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a051a341a640a154a05443514051) = box22706_5_gram14_run32 :=
  run_from_eq row22706Orientation.signs 32 15 0x21b8b187b296b7a4b1a4b9a0b4a0b460b083b3a2b29680b4b064b9a0b4a0b064b054b083b3a2b062b4a08430b2a6b4a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a051a341a640a154a05443514051 box22706_5_gram14_run0_eq (box22706_5_gram14_run32_eq)

def box22706_5_gram14 : Tree 12 := .close 47 0x21b8b187b296b7a4b1a4b9a0b4a0b460b083b3a2b29680b4b064b9a0b4a0b064b054b083b3a2b062b4a08430b2a6b4a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a051a341a640a154a05443514051
private theorem box22706_5_gram14_checked : box22706_5_gram14.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box22706_5_gram14_run (by decide +kernel)

private def box22706_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram13_right.bind (run row22706Orientation.signs 32 0x32b8b296b3a282b1b9a0b130b296b064b083b3a2b1a2b9a0b4a0b29680b4b064b054b083b3a2b9a0b4a08430b2a6b4a5b1a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051))).map Grid.toRows)
private def box22706_5_gram15_run0 : Option (Grid 12) := box22706_5_gram15_run0Rows.map Grid.ofRows
private theorem box22706_5_gram15_run0_eq : (box22706_5_gram13_right.bind (run row22706Orientation.signs 32 0x32b8b296b3a282b1b9a0b130b296b064b083b3a2b1a2b9a0b4a0b29680b4b064b054b083b3a2b9a0b4a08430b2a6b4a5b1a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051)) = box22706_5_gram15_run0 := by decide +kernel

private def box22706_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_5_gram15_run0.bind (run row22706Orientation.signs 17 0x32b8b296b3a282b1b9a0b130b296b064b083b3a2b1a2b9a0b4a0b29680b4b064b054))).map Grid.toRows)
private def box22706_5_gram15_run32 : Option (Grid 12) := box22706_5_gram15_run32Rows.map Grid.ofRows
private theorem box22706_5_gram15_run32_eq : (box22706_5_gram15_run0.bind (run row22706Orientation.signs 17 0x32b8b296b3a282b1b9a0b130b296b064b083b3a2b1a2b9a0b4a0b29680b4b064b054)) = box22706_5_gram15_run32 := by decide +kernel

private theorem box22706_5_gram15_run : box22706_5_gram13_right.bind (run row22706Orientation.signs 49 0x32b8b296b3a282b1b9a0b130b296b064b083b3a2b1a2b9a0b4a0b29680b4b064b054b083b3a2b9a0b4a08430b2a6b4a5b1a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051) = box22706_5_gram15_run32 :=
  run_from_eq row22706Orientation.signs 32 17 0x32b8b296b3a282b1b9a0b130b296b064b083b3a2b1a2b9a0b4a0b29680b4b064b054b083b3a2b9a0b4a08430b2a6b4a5b1a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051 box22706_5_gram15_run0_eq (box22706_5_gram15_run32_eq)

def box22706_5_gram15 : Tree 12 := .close 49 0x32b8b296b3a282b1b9a0b130b296b064b083b3a2b1a2b9a0b4a0b29680b4b064b054b083b3a2b9a0b4a08430b2a6b4a5b1a5b583b083b3a28072b0628571827192a0a940a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051
private theorem box22706_5_gram15_checked : box22706_5_gram15.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box22706_5_gram15_run (by decide +kernel)

def box22706_5_gram13 : Tree 12 := .split 6 0x215332102153a05121505310 4 5 (103350262787539) box22706_5_gram14 box22706_5_gram15
private theorem box22706_5_gram13_checked : box22706_5_gram13.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram13_run box22706_5_gram13_left_eq box22706_5_gram13_right_eq box22706_5_gram14_checked box22706_5_gram15_checked

def box22706_5_gram11 : Tree 12 := .split 3 0x6490a1544051 0 5 (184503882058870) box22706_5_gram12 box22706_5_gram13
private theorem box22706_5_gram11_checked : box22706_5_gram11.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram11_run box22706_5_gram11_left_eq box22706_5_gram11_right_eq box22706_5_gram12_checked box22706_5_gram13_checked

def box22706_5_gram5 : Tree 12 := .split 0 0x0 4 5 (91944236588365) box22706_5_gram6 box22706_5_gram11
private theorem box22706_5_gram5_checked : box22706_5_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram5_run box22706_5_gram5_left_eq box22706_5_gram5_right_eq box22706_5_gram6_checked box22706_5_gram11_checked

def box22706_5_gram3 : Tree 12 := .split 1 0xa154 0 5 (163003265537630) box22706_5_gram4 box22706_5_gram5
private theorem box22706_5_gram3_checked : box22706_5_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_5_gram3_run box22706_5_gram3_left_eq box22706_5_gram3_right_eq box22706_5_gram4_checked box22706_5_gram5_checked

def box22706_5_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (69132184190016) box22706_5_gram2 box22706_5_gram3
theorem box22706_5_gram1_checked : box22706_5_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_5_gram1_run box22706_5_gram1_left_eq box22706_5_gram1_right_eq box22706_5_gram2_checked box22706_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
