module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.Bounds

/-! # Gram checks for row 22706 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram35_right.bind (run row22706Orientation.signs 4 0xa2404375a1544051))).map Grid.toRows)
private def box22706_9_gram47_run0 : Option (Grid 12) := box22706_9_gram47_run0Rows.map Grid.ofRows
private theorem box22706_9_gram47_run0_eq : (box22706_9_gram35_right.bind (run row22706Orientation.signs 4 0xa2404375a1544051)) = box22706_9_gram47_run0 := by decide +kernel

private theorem box22706_9_gram47_run : box22706_9_gram35_right.bind (run row22706Orientation.signs 4 0xa2404375a1544051) = box22706_9_gram47_run0 :=
  box22706_9_gram47_run0_eq

private def box22706_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram47_run0 0 0 0 5 (187138265336244) false).map Grid.toRows)
private def box22706_9_gram47_left : Option (Grid 12) := box22706_9_gram47_leftRows.map Grid.ofRows
private theorem box22706_9_gram47_left_eq : splitChild? row22706Orientation.signs box22706_9_gram47_run0 0 0 0 5 (187138265336244) false = box22706_9_gram47_left := by decide +kernel

private def box22706_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram47_run0 0 0 0 5 (187138265336244) true).map Grid.toRows)
private def box22706_9_gram47_right : Option (Grid 12) := box22706_9_gram47_rightRows.map Grid.ofRows
private theorem box22706_9_gram47_right_eq : splitChild? row22706Orientation.signs box22706_9_gram47_run0 0 0 0 5 (187138265336244) true = box22706_9_gram47_right := by decide +kernel

private def box22706_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram47_left.bind (run row22706Orientation.signs 32 0xb083b3a2b06285718051b2a6719497549753a253a64021303210a395a09575329541a32164904390a24021303210a054914360524351405185312150954065405310))).map Grid.toRows)
private def box22706_9_gram48_run0 : Option (Grid 12) := box22706_9_gram48_run0Rows.map Grid.ofRows
private theorem box22706_9_gram48_run0_eq : (box22706_9_gram47_left.bind (run row22706Orientation.signs 32 0xb083b3a2b06285718051b2a6719497549753a253a64021303210a395a09575329541a32164904390a24021303210a054914360524351405185312150954065405310)) = box22706_9_gram48_run0 := by decide +kernel

private def box22706_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram48_run0.bind (run row22706Orientation.signs 1 0xb083))).map Grid.toRows)
private def box22706_9_gram48_run32 : Option (Grid 12) := box22706_9_gram48_run32Rows.map Grid.ofRows
private theorem box22706_9_gram48_run32_eq : (box22706_9_gram48_run0.bind (run row22706Orientation.signs 1 0xb083)) = box22706_9_gram48_run32 := by decide +kernel

private theorem box22706_9_gram48_run : box22706_9_gram47_left.bind (run row22706Orientation.signs 33 0xb083b3a2b06285718051b2a6719497549753a253a64021303210a395a09575329541a32164904390a24021303210a054914360524351405185312150954065405310) = box22706_9_gram48_run32 :=
  run_from_eq row22706Orientation.signs 32 1 0xb083b3a2b06285718051b2a6719497549753a253a64021303210a395a09575329541a32164904390a24021303210a054914360524351405185312150954065405310 box22706_9_gram48_run0_eq (box22706_9_gram48_run32_eq)

private def box22706_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram48_run32 0 0 4 5 (150535929153899) false).map Grid.toRows)
private def box22706_9_gram48_left : Option (Grid 12) := box22706_9_gram48_leftRows.map Grid.ofRows
private theorem box22706_9_gram48_left_eq : splitChild? row22706Orientation.signs box22706_9_gram48_run32 0 0 4 5 (150535929153899) false = box22706_9_gram48_left := by decide +kernel

private def box22706_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram48_run32 0 0 4 5 (150535929153899) true).map Grid.toRows)
private def box22706_9_gram48_right : Option (Grid 12) := box22706_9_gram48_rightRows.map Grid.ofRows
private theorem box22706_9_gram48_right_eq : splitChild? row22706Orientation.signs box22706_9_gram48_run32 0 0 4 5 (150535929153899) true = box22706_9_gram48_right := by decide +kernel

private def box22706_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram48_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a0b340a0b6b064b083b3a2a321b4a0a640a095b264b064b083a2538053b3a28571a321b4a0b4609540a240a395a09580957194a154a0549853975342534351405195419540))).map Grid.toRows)
private def box22706_9_gram49_run0 : Option (Grid 12) := box22706_9_gram49_run0Rows.map Grid.ofRows
private theorem box22706_9_gram49_run0_eq : (box22706_9_gram48_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a0b340a0b6b064b083b3a2a321b4a0a640a095b264b064b083a2538053b3a28571a321b4a0b4609540a240a395a09580957194a154a0549853975342534351405195419540)) = box22706_9_gram49_run0 := by decide +kernel

private def box22706_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram49_run0.bind (run row22706Orientation.signs 6 0xb064b08364b0b4a0b340a0b6))).map Grid.toRows)
private def box22706_9_gram49_run32 : Option (Grid 12) := box22706_9_gram49_run32Rows.map Grid.ofRows
private theorem box22706_9_gram49_run32_eq : (box22706_9_gram49_run0.bind (run row22706Orientation.signs 6 0xb064b08364b0b4a0b340a0b6)) = box22706_9_gram49_run32 := by decide +kernel

private theorem box22706_9_gram49_run : box22706_9_gram48_left.bind (run row22706Orientation.signs 38 0xb064b08364b0b4a0b340a0b6b064b083b3a2a321b4a0a640a095b264b064b083a2538053b3a28571a321b4a0b4609540a240a395a09580957194a154a0549853975342534351405195419540) = box22706_9_gram49_run32 :=
  run_from_eq row22706Orientation.signs 32 6 0xb064b08364b0b4a0b340a0b6b064b083b3a2a321b4a0a640a095b264b064b083a2538053b3a28571a321b4a0b4609540a240a395a09580957194a154a0549853975342534351405195419540 box22706_9_gram49_run0_eq (box22706_9_gram49_run32_eq)

def box22706_9_gram49 : Tree 12 := .close 38 0xb064b08364b0b4a0b340a0b6b064b083b3a2a321b4a0a640a095b264b064b083a2538053b3a28571a321b4a0b4609540a240a395a09580957194a154a0549853975342534351405195419540
private theorem box22706_9_gram49_checked : box22706_9_gram49.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram49_run (by decide +kernel)

private def box22706_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram48_right.bind (run row22706Orientation.signs 32 0x9064607276b1b7a1b78164b061b0b4a0b1a06490b130a0b6a79560b4b1a470a471947094b0649754b1936193b083b342b4a0a095b264b064b08397534253b3a26352b042753273519541b9a0b4a0b460a940a64065406340a2403240a395a09571a4a754a354a154a054425391434351405195419540))).map Grid.toRows)
private def box22706_9_gram50_run0 : Option (Grid 12) := box22706_9_gram50_run0Rows.map Grid.ofRows
private theorem box22706_9_gram50_run0_eq : (box22706_9_gram48_right.bind (run row22706Orientation.signs 32 0x9064607276b1b7a1b78164b061b0b4a0b1a06490b130a0b6a79560b4b1a470a471947094b0649754b1936193b083b342b4a0a095b264b064b08397534253b3a26352b042753273519541b9a0b4a0b460a940a64065406340a2403240a395a09571a4a754a354a154a054425391434351405195419540)) = box22706_9_gram50_run0 := by decide +kernel

private def box22706_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram50_run0.bind (run row22706Orientation.signs 27 0x9064607276b1b7a1b78164b061b0b4a0b1a06490b130a0b6a79560b4b1a470a471947094b0649754b1936193b083b342b4a0a095b264))).map Grid.toRows)
private def box22706_9_gram50_run32 : Option (Grid 12) := box22706_9_gram50_run32Rows.map Grid.ofRows
private theorem box22706_9_gram50_run32_eq : (box22706_9_gram50_run0.bind (run row22706Orientation.signs 27 0x9064607276b1b7a1b78164b061b0b4a0b1a06490b130a0b6a79560b4b1a470a471947094b0649754b1936193b083b342b4a0a095b264)) = box22706_9_gram50_run32 := by decide +kernel

private theorem box22706_9_gram50_run : box22706_9_gram48_right.bind (run row22706Orientation.signs 59 0x9064607276b1b7a1b78164b061b0b4a0b1a06490b130a0b6a79560b4b1a470a471947094b0649754b1936193b083b342b4a0a095b264b064b08397534253b3a26352b042753273519541b9a0b4a0b460a940a64065406340a2403240a395a09571a4a754a354a154a054425391434351405195419540) = box22706_9_gram50_run32 :=
  run_from_eq row22706Orientation.signs 32 27 0x9064607276b1b7a1b78164b061b0b4a0b1a06490b130a0b6a79560b4b1a470a471947094b0649754b1936193b083b342b4a0a095b264b064b08397534253b3a26352b042753273519541b9a0b4a0b460a940a64065406340a2403240a395a09571a4a754a354a154a054425391434351405195419540 box22706_9_gram50_run0_eq (box22706_9_gram50_run32_eq)

def box22706_9_gram50 : Tree 12 := .close 59 0x9064607276b1b7a1b78164b061b0b4a0b1a06490b130a0b6a79560b4b1a470a471947094b0649754b1936193b083b342b4a0a095b264b064b08397534253b3a26352b042753273519541b9a0b4a0b460a940a64065406340a2403240a395a09571a4a754a354a154a054425391434351405195419540
private theorem box22706_9_gram50_checked : box22706_9_gram50.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram50_run (by decide +kernel)

def box22706_9_gram48 : Tree 12 := .split 33 0xb083b3a2b06285718051b2a6719497549753a253a64021303210a395a09575329541a32164904390a24021303210a054914360524351405185312150954065405310 4 5 (150535929153899) box22706_9_gram49 box22706_9_gram50
private theorem box22706_9_gram48_checked : box22706_9_gram48.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram48_run box22706_9_gram48_left_eq box22706_9_gram48_right_eq box22706_9_gram49_checked box22706_9_gram50_checked

private def box22706_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram47_right.bind (run row22706Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22706_9_gram51_run0 : Option (Grid 12) := box22706_9_gram51_run0Rows.map Grid.ofRows
private theorem box22706_9_gram51_run0_eq : (box22706_9_gram47_right.bind (run row22706Orientation.signs 3 0x914343515310)) = box22706_9_gram51_run0 := by decide +kernel

private theorem box22706_9_gram51_run : box22706_9_gram47_right.bind (run row22706Orientation.signs 3 0x914343515310) = box22706_9_gram51_run0 :=
  box22706_9_gram51_run0_eq

private def box22706_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram51_run0 0 0 4 5 (150535929153899) false).map Grid.toRows)
private def box22706_9_gram51_left : Option (Grid 12) := box22706_9_gram51_leftRows.map Grid.ofRows
private theorem box22706_9_gram51_left_eq : splitChild? row22706Orientation.signs box22706_9_gram51_run0 0 0 4 5 (150535929153899) false = box22706_9_gram51_left := by decide +kernel

private def box22706_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram51_run0 0 0 4 5 (150535929153899) true).map Grid.toRows)
private def box22706_9_gram51_right : Option (Grid 12) := box22706_9_gram51_rightRows.map Grid.ofRows
private theorem box22706_9_gram51_right_eq : splitChild? row22706Orientation.signs box22706_9_gram51_run0 0 0 4 5 (150535929153899) true = box22706_9_gram51_right := by decide +kernel

private def box22706_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram51_left.bind (run row22706Orientation.signs 21 0x8571b2a671946593a253a940a64063403240a0516490a395a09597859754a354a1544253904340519541))).map Grid.toRows)
private def box22706_9_gram52_run0 : Option (Grid 12) := box22706_9_gram52_run0Rows.map Grid.ofRows
private theorem box22706_9_gram52_run0_eq : (box22706_9_gram51_left.bind (run row22706Orientation.signs 21 0x8571b2a671946593a253a940a64063403240a0516490a395a09597859754a354a1544253904340519541)) = box22706_9_gram52_run0 := by decide +kernel

private theorem box22706_9_gram52_run : box22706_9_gram51_left.bind (run row22706Orientation.signs 21 0x8571b2a671946593a253a940a64063403240a0516490a395a09597859754a354a1544253904340519541) = box22706_9_gram52_run0 :=
  box22706_9_gram52_run0_eq

private def box22706_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram52_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22706_9_gram52_left : Option (Grid 12) := box22706_9_gram52_leftRows.map Grid.ofRows
private theorem box22706_9_gram52_left_eq : splitChild? row22706Orientation.signs box22706_9_gram52_run0 0 0 0 5 (197310253772042) false = box22706_9_gram52_left := by decide +kernel

private def box22706_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram52_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22706_9_gram52_right : Option (Grid 12) := box22706_9_gram52_rightRows.map Grid.ofRows
private theorem box22706_9_gram52_right_eq : splitChild? row22706Orientation.signs box22706_9_gram52_run0 0 0 0 5 (197310253772042) true = box22706_9_gram52_right := by decide +kernel

private def box22706_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram52_left.bind (run row22706Orientation.signs 32 0xa0646072a0627062764276b1b781a6b064b042b061b0b4a0b1a0a240b1306420a0b660b471947094b264b0646193b0836352b342b1426042b4a0a6406340a0959785b264b0646593b0834253b3a2635275329541b4a064906340321080a9b2a6a0546593b0839853a25395439143b0439043b3a26052a3514351805140518531325021505310))).map Grid.toRows)
private def box22706_9_gram53_run0 : Option (Grid 12) := box22706_9_gram53_run0Rows.map Grid.ofRows
private theorem box22706_9_gram53_run0_eq : (box22706_9_gram52_left.bind (run row22706Orientation.signs 32 0xa0646072a0627062764276b1b781a6b064b042b061b0b4a0b1a0a240b1306420a0b660b471947094b264b0646193b0836352b342b1426042b4a0a6406340a0959785b264b0646593b0834253b3a2635275329541b4a064906340321080a9b2a6a0546593b0839853a25395439143b0439043b3a26052a3514351805140518531325021505310)) = box22706_9_gram53_run0 := by decide +kernel

private def box22706_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram53_run0.bind (run row22706Orientation.signs 32 0xa0646072a0627062764276b1b781a6b064b042b061b0b4a0b1a0a240b1306420a0b660b471947094b264b0646193b0836352b342b1426042b4a0a6406340a0959785b264b064))).map Grid.toRows)
private def box22706_9_gram53_run32 : Option (Grid 12) := box22706_9_gram53_run32Rows.map Grid.ofRows
private theorem box22706_9_gram53_run32_eq : (box22706_9_gram53_run0.bind (run row22706Orientation.signs 32 0xa0646072a0627062764276b1b781a6b064b042b061b0b4a0b1a0a240b1306420a0b660b471947094b264b0646193b0836352b342b1426042b4a0a6406340a0959785b264b064)) = box22706_9_gram53_run32 := by decide +kernel

private def box22706_9_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram53_run32.bind (run row22706Orientation.signs 3 0xa0646072a062))).map Grid.toRows)
private def box22706_9_gram53_run64 : Option (Grid 12) := box22706_9_gram53_run64Rows.map Grid.ofRows
private theorem box22706_9_gram53_run64_eq : (box22706_9_gram53_run32.bind (run row22706Orientation.signs 3 0xa0646072a062)) = box22706_9_gram53_run64 := by decide +kernel

private theorem box22706_9_gram53_run : box22706_9_gram52_left.bind (run row22706Orientation.signs 67 0xa0646072a0627062764276b1b781a6b064b042b061b0b4a0b1a0a240b1306420a0b660b471947094b264b0646193b0836352b342b1426042b4a0a6406340a0959785b264b0646593b0834253b3a2635275329541b4a064906340321080a9b2a6a0546593b0839853a25395439143b0439043b3a26052a3514351805140518531325021505310) = box22706_9_gram53_run64 :=
  run_from_eq row22706Orientation.signs 32 35 0xa0646072a0627062764276b1b781a6b064b042b061b0b4a0b1a0a240b1306420a0b660b471947094b264b0646193b0836352b342b1426042b4a0a6406340a0959785b264b0646593b0834253b3a2635275329541b4a064906340321080a9b2a6a0546593b0839853a25395439143b0439043b3a26052a3514351805140518531325021505310 box22706_9_gram53_run0_eq (run_from_eq row22706Orientation.signs 32 3 0xa0646072a0627062764276b1b781a6b064b042b061b0b4a0b1a0a240b1306420a0b660b471947094b264b0646193b0836352b342b1426042b4a0a6406340a0959785b264b064 box22706_9_gram53_run32_eq (box22706_9_gram53_run64_eq))

def box22706_9_gram53 : Tree 12 := .close 67 0xa0646072a0627062764276b1b781a6b064b042b061b0b4a0b1a0a240b1306420a0b660b471947094b264b0646193b0836352b342b1426042b4a0a6406340a0959785b264b0646593b0834253b3a2635275329541b4a064906340321080a9b2a6a0546593b0839853a25395439143b0439043b3a26052a3514351805140518531325021505310
private theorem box22706_9_gram53_checked : box22706_9_gram53.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram53_run (by decide +kernel)

private def box22706_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram52_right.bind (run row22706Orientation.signs 32 0x643264b0b4a0324063baa3b6a09563b442539543b0436352b342b0426042a6b0b4a06490a64063403240b296b096b9a5a095a354b583b08392534253b3a2604264904390a940a240324085a9b296b9a5a3954395a0958093b5839853a2539253425395439043b3a2a351435140515310))).map Grid.toRows)
private def box22706_9_gram54_run0 : Option (Grid 12) := box22706_9_gram54_run0Rows.map Grid.ofRows
private theorem box22706_9_gram54_run0_eq : (box22706_9_gram52_right.bind (run row22706Orientation.signs 32 0x643264b0b4a0324063baa3b6a09563b442539543b0436352b342b0426042a6b0b4a06490a64063403240b296b096b9a5a095a354b583b08392534253b3a2604264904390a940a240324085a9b296b9a5a3954395a0958093b5839853a2539253425395439043b3a2a351435140515310)) = box22706_9_gram54_run0 := by decide +kernel

private def box22706_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram54_run0.bind (run row22706Orientation.signs 24 0x643264b0b4a0324063baa3b6a09563b442539543b0436352b342b0426042a6b0b4a06490a64063403240b296b096b9a5))).map Grid.toRows)
private def box22706_9_gram54_run32 : Option (Grid 12) := box22706_9_gram54_run32Rows.map Grid.ofRows
private theorem box22706_9_gram54_run32_eq : (box22706_9_gram54_run0.bind (run row22706Orientation.signs 24 0x643264b0b4a0324063baa3b6a09563b442539543b0436352b342b0426042a6b0b4a06490a64063403240b296b096b9a5)) = box22706_9_gram54_run32 := by decide +kernel

private theorem box22706_9_gram54_run : box22706_9_gram52_right.bind (run row22706Orientation.signs 56 0x643264b0b4a0324063baa3b6a09563b442539543b0436352b342b0426042a6b0b4a06490a64063403240b296b096b9a5a095a354b583b08392534253b3a2604264904390a940a240324085a9b296b9a5a3954395a0958093b5839853a2539253425395439043b3a2a351435140515310) = box22706_9_gram54_run32 :=
  run_from_eq row22706Orientation.signs 32 24 0x643264b0b4a0324063baa3b6a09563b442539543b0436352b342b0426042a6b0b4a06490a64063403240b296b096b9a5a095a354b583b08392534253b3a2604264904390a940a240324085a9b296b9a5a3954395a0958093b5839853a2539253425395439043b3a2a351435140515310 box22706_9_gram54_run0_eq (box22706_9_gram54_run32_eq)

def box22706_9_gram54 : Tree 12 := .close 56 0x643264b0b4a0324063baa3b6a09563b442539543b0436352b342b0426042a6b0b4a06490a64063403240b296b096b9a5a095a354b583b08392534253b3a2604264904390a940a240324085a9b296b9a5a3954395a0958093b5839853a2539253425395439043b3a2a351435140515310
private theorem box22706_9_gram54_checked : box22706_9_gram54.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram54_run (by decide +kernel)

def box22706_9_gram52 : Tree 12 := .split 21 0x8571b2a671946593a253a940a64063403240a0516490a395a09597859754a354a1544253904340519541 0 5 (197310253772042) box22706_9_gram53 box22706_9_gram54
private theorem box22706_9_gram52_checked : box22706_9_gram52.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram52_run box22706_9_gram52_left_eq box22706_9_gram52_right_eq box22706_9_gram53_checked box22706_9_gram54_checked

private def box22706_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram51_right.bind (run row22706Orientation.signs 32 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042b4a06490a2403240a3b8b396b296b9a5b4a5a895a354b583b0839853a2534253b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541))).map Grid.toRows)
private def box22706_9_gram55_run0 : Option (Grid 12) := box22706_9_gram55_run0Rows.map Grid.ofRows
private theorem box22706_9_gram55_run0_eq : (box22706_9_gram51_right.bind (run row22706Orientation.signs 32 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042b4a06490a2403240a3b8b396b296b9a5b4a5a895a354b583b0839853a2534253b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541)) = box22706_9_gram55_run0 := by decide +kernel

private def box22706_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram55_run0.bind (run row22706Orientation.signs 32 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042b4a06490a2403240a3b8b396b296b9a5b4a5a895a354b583b0839853a2534253b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395))).map Grid.toRows)
private def box22706_9_gram55_run32 : Option (Grid 12) := box22706_9_gram55_run32Rows.map Grid.ofRows
private theorem box22706_9_gram55_run32_eq : (box22706_9_gram55_run0.bind (run row22706Orientation.signs 32 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042b4a06490a2403240a3b8b396b296b9a5b4a5a895a354b583b0839853a2534253b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395)) = box22706_9_gram55_run32 := by decide +kernel

private def box22706_9_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram55_run32.bind (run row22706Orientation.signs 12 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042))).map Grid.toRows)
private def box22706_9_gram55_run64 : Option (Grid 12) := box22706_9_gram55_run64Rows.map Grid.ofRows
private theorem box22706_9_gram55_run64_eq : (box22706_9_gram55_run32.bind (run row22706Orientation.signs 12 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042)) = box22706_9_gram55_run64 := by decide +kernel

private theorem box22706_9_gram55_run : box22706_9_gram51_right.bind (run row22706Orientation.signs 76 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042b4a06490a2403240a3b8b396b296b9a5b4a5a895a354b583b0839853a2534253b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541) = box22706_9_gram55_run64 :=
  run_from_eq row22706Orientation.signs 32 44 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042b4a06490a2403240a3b8b396b296b9a5b4a5a895a354b583b0839853a2534253b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541 box22706_9_gram55_run0_eq (run_from_eq row22706Orientation.signs 32 12 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042b4a06490a2403240a3b8b396b296b9a5b4a5a895a354b583b0839853a2534253b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395 box22706_9_gram55_run32_eq (box22706_9_gram55_run64_eq))

def box22706_9_gram55 : Tree 12 := .close 76 0x43b5b4a5b5a4b593b9a0b4a0b960b460b064b083b3a26042b4a06490a2403240a3b8b396b296b9a5b4a5a895a354b583b0839853a2534253b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541
private theorem box22706_9_gram55_checked : box22706_9_gram55.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box22706_9_gram55_run (by decide +kernel)

def box22706_9_gram51 : Tree 12 := .split 3 0x914343515310 4 5 (150535929153899) box22706_9_gram52 box22706_9_gram55
private theorem box22706_9_gram51_checked : box22706_9_gram51.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram51_run box22706_9_gram51_left_eq box22706_9_gram51_right_eq box22706_9_gram52_checked box22706_9_gram55_checked

def box22706_9_gram47 : Tree 12 := .split 4 0xa2404375a1544051 0 5 (187138265336244) box22706_9_gram48 box22706_9_gram51
theorem box22706_9_gram47_checked : box22706_9_gram47.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram47_run box22706_9_gram47_left_eq box22706_9_gram47_right_eq box22706_9_gram48_checked box22706_9_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
