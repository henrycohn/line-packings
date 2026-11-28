module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box23071_8_start : Option (Grid 12) := box23071_8_startRows.map Grid.ofRows
private theorem box23071_8_start_eq : (some (angleStart row23071Pattern row23071Cuts (208221114021707, 208590549928640))) = box23071_8_start := by decide +kernel

private def box23071_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_start.bind (run row23071Orientation.signs 32 0x2153213032102153213032102130321021532130321021534351805150212130321073857185a964a0642153548164902130321064a9a5b785b7a587b2752153a06221303210))).map Grid.toRows)
private def box23071_8_gram0_run0 : Option (Grid 12) := box23071_8_gram0_run0Rows.map Grid.ofRows
private theorem box23071_8_gram0_run0_eq : (box23071_8_start.bind (run row23071Orientation.signs 32 0x2153213032102153213032102130321021532130321021534351805150212130321073857185a964a0642153548164902130321064a9a5b785b7a587b2752153a06221303210)) = box23071_8_gram0_run0 := by decide +kernel

private def box23071_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram0_run0.bind (run row23071Orientation.signs 3 0x215321303210))).map Grid.toRows)
private def box23071_8_gram0_run32 : Option (Grid 12) := box23071_8_gram0_run32Rows.map Grid.ofRows
private theorem box23071_8_gram0_run32_eq : (box23071_8_gram0_run0.bind (run row23071Orientation.signs 3 0x215321303210)) = box23071_8_gram0_run32 := by decide +kernel

private theorem box23071_8_gram0_run : box23071_8_start.bind (run row23071Orientation.signs 35 0x2153213032102153213032102130321021532130321021534351805150212130321073857185a964a0642153548164902130321064a9a5b785b7a587b2752153a06221303210) = box23071_8_gram0_run32 :=
  run_from_eq row23071Orientation.signs 32 3 0x2153213032102153213032102130321021532130321021534351805150212130321073857185a964a0642153548164902130321064a9a5b785b7a587b2752153a06221303210 box23071_8_gram0_run0_eq (box23071_8_gram0_run32_eq)

private def box23071_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram0_run32 0 0 2 11 (97798336369402) false).map Grid.toRows)
private def box23071_8_gram0_left : Option (Grid 12) := box23071_8_gram0_leftRows.map Grid.ofRows
private theorem box23071_8_gram0_left_eq : splitChild? row23071Orientation.signs box23071_8_gram0_run32 0 0 2 11 (97798336369402) false = box23071_8_gram0_left := by decide +kernel

private def box23071_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram0_run32 0 0 2 11 (97798336369402) true).map Grid.toRows)
private def box23071_8_gram0_right : Option (Grid 12) := box23071_8_gram0_rightRows.map Grid.ofRows
private theorem box23071_8_gram0_right_eq : splitChild? row23071Orientation.signs box23071_8_gram0_run32 0 0 2 11 (97798336369402) true = box23071_8_gram0_right := by decide +kernel

private def box23071_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram0_left.bind (run row23071Orientation.signs 32 0x73b8a27376a2b37273b8a273b37273b8b37273b8b37273b8b37273b8b37273b8b372321073b8a2532153b3722130321073b82153b3722130321073b82153b3722130321073b82153b3722130321073b82153b372b06221303210))).map Grid.toRows)
private def box23071_8_gram1_run0 : Option (Grid 12) := box23071_8_gram1_run0Rows.map Grid.ofRows
private theorem box23071_8_gram1_run0_eq : (box23071_8_gram0_left.bind (run row23071Orientation.signs 32 0x73b8a27376a2b37273b8a273b37273b8b37273b8b37273b8b37273b8b37273b8b372321073b8a2532153b3722130321073b82153b3722130321073b82153b3722130321073b82153b3722130321073b82153b372b06221303210)) = box23071_8_gram1_run0 := by decide +kernel

private def box23071_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram1_run0.bind (run row23071Orientation.signs 13 0x73b8a27376a2b37273b8a273b37273b8b37273b8b37273b8b372))).map Grid.toRows)
private def box23071_8_gram1_run32 : Option (Grid 12) := box23071_8_gram1_run32Rows.map Grid.ofRows
private theorem box23071_8_gram1_run32_eq : (box23071_8_gram1_run0.bind (run row23071Orientation.signs 13 0x73b8a27376a2b37273b8a273b37273b8b37273b8b37273b8b372)) = box23071_8_gram1_run32 := by decide +kernel

private theorem box23071_8_gram1_run : box23071_8_gram0_left.bind (run row23071Orientation.signs 45 0x73b8a27376a2b37273b8a273b37273b8b37273b8b37273b8b37273b8b37273b8b372321073b8a2532153b3722130321073b82153b3722130321073b82153b3722130321073b82153b3722130321073b82153b372b06221303210) = box23071_8_gram1_run32 :=
  run_from_eq row23071Orientation.signs 32 13 0x73b8a27376a2b37273b8a273b37273b8b37273b8b37273b8b37273b8b37273b8b372321073b8a2532153b3722130321073b82153b3722130321073b82153b3722130321073b82153b3722130321073b82153b372b06221303210 box23071_8_gram1_run0_eq (box23071_8_gram1_run32_eq)

private def box23071_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram1_run32 0 0 0 7 (138839095789280) false).map Grid.toRows)
private def box23071_8_gram1_left : Option (Grid 12) := box23071_8_gram1_leftRows.map Grid.ofRows
private theorem box23071_8_gram1_left_eq : splitChild? row23071Orientation.signs box23071_8_gram1_run32 0 0 0 7 (138839095789280) false = box23071_8_gram1_left := by decide +kernel

private def box23071_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram1_run32 0 0 0 7 (138839095789280) true).map Grid.toRows)
private def box23071_8_gram1_right : Option (Grid 12) := box23071_8_gram1_rightRows.map Grid.ofRows
private theorem box23071_8_gram1_right_eq : splitChild? row23071Orientation.signs box23071_8_gram1_run32 0 0 0 7 (138839095789280) true = box23071_8_gram1_right := by decide +kernel

private def box23071_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram1_left.bind (run row23071Orientation.signs 32 0xa043a072403143a0431043b8a0b740b7b4a7b0a770a4a064a273b073a073b34174a064a073a06490b37073b843b8a0b740b7b4a7b0a77385b17570b4b084a0645371b34174a064a06490b370713073b8a0b740b7b4a7b0a7b17570b4b084b064a064b372607274a064a0713073b8b4a780a770a4a06476a2b372a07274a064a0649073b8b487a273b372b072a07260727460))).map Grid.toRows)
private def box23071_8_gram2_run0 : Option (Grid 12) := box23071_8_gram2_run0Rows.map Grid.ofRows
private theorem box23071_8_gram2_run0_eq : (box23071_8_gram1_left.bind (run row23071Orientation.signs 32 0xa043a072403143a0431043b8a0b740b7b4a7b0a770a4a064a273b073a073b34174a064a073a06490b37073b843b8a0b740b7b4a7b0a77385b17570b4b084a0645371b34174a064a06490b370713073b8a0b740b7b4a7b0a7b17570b4b084b064a064b372607274a064a0713073b8b4a780a770a4a06476a2b372a07274a064a0649073b8b487a273b372b072a07260727460)) = box23071_8_gram2_run0 := by decide +kernel

private def box23071_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram2_run0.bind (run row23071Orientation.signs 32 0xa043a072403143a0431043b8a0b740b7b4a7b0a770a4a064a273b073a073b34174a064a073a06490b37073b843b8a0b740b7b4a7b0a77385b17570b4b084a0645371b34174a064a06490b370713073b8a0b7))).map Grid.toRows)
private def box23071_8_gram2_run32 : Option (Grid 12) := box23071_8_gram2_run32Rows.map Grid.ofRows
private theorem box23071_8_gram2_run32_eq : (box23071_8_gram2_run0.bind (run row23071Orientation.signs 32 0xa043a072403143a0431043b8a0b740b7b4a7b0a770a4a064a273b073a073b34174a064a073a06490b37073b843b8a0b740b7b4a7b0a77385b17570b4b084a0645371b34174a064a06490b370713073b8a0b7)) = box23071_8_gram2_run32 := by decide +kernel

private def box23071_8_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram2_run32.bind (run row23071Orientation.signs 9 0xa043a072403143a0431043b8a0b740b7b4a7))).map Grid.toRows)
private def box23071_8_gram2_run64 : Option (Grid 12) := box23071_8_gram2_run64Rows.map Grid.ofRows
private theorem box23071_8_gram2_run64_eq : (box23071_8_gram2_run32.bind (run row23071Orientation.signs 9 0xa043a072403143a0431043b8a0b740b7b4a7)) = box23071_8_gram2_run64 := by decide +kernel

private theorem box23071_8_gram2_run : box23071_8_gram1_left.bind (run row23071Orientation.signs 73 0xa043a072403143a0431043b8a0b740b7b4a7b0a770a4a064a273b073a073b34174a064a073a06490b37073b843b8a0b740b7b4a7b0a77385b17570b4b084a0645371b34174a064a06490b370713073b8a0b740b7b4a7b0a7b17570b4b084b064a064b372607274a064a0713073b8b4a780a770a4a06476a2b372a07274a064a0649073b8b487a273b372b072a07260727460) = box23071_8_gram2_run64 :=
  run_from_eq row23071Orientation.signs 32 41 0xa043a072403143a0431043b8a0b740b7b4a7b0a770a4a064a273b073a073b34174a064a073a06490b37073b843b8a0b740b7b4a7b0a77385b17570b4b084a0645371b34174a064a06490b370713073b8a0b740b7b4a7b0a7b17570b4b084b064a064b372607274a064a0713073b8b4a780a770a4a06476a2b372a07274a064a0649073b8b487a273b372b072a07260727460 box23071_8_gram2_run0_eq (run_from_eq row23071Orientation.signs 32 9 0xa043a072403143a0431043b8a0b740b7b4a7b0a770a4a064a273b073a073b34174a064a073a06490b37073b843b8a0b740b7b4a7b0a77385b17570b4b084a0645371b34174a064a06490b370713073b8a0b7 box23071_8_gram2_run32_eq (box23071_8_gram2_run64_eq))

def box23071_8_gram2 : Tree 12 := .close 73 0xa043a072403143a0431043b8a0b740b7b4a7b0a770a4a064a273b073a073b34174a064a073a06490b37073b843b8a0b740b7b4a7b0a77385b17570b4b084a0645371b34174a064a06490b370713073b8a0b740b7b4a7b0a7b17570b4b084b064a064b372607274a064a0713073b8b4a780a770a4a06476a2b372a07274a064a0649073b8b487a273b372b072a07260727460
private theorem box23071_8_gram2_checked : box23071_8_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box23071_8_gram2_run (by decide +kernel)

private def box23071_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram1_right.bind (run row23071Orientation.signs 1 0xb132))).map Grid.toRows)
private def box23071_8_gram3_run0 : Option (Grid 12) := box23071_8_gram3_run0Rows.map Grid.ofRows
private theorem box23071_8_gram3_run0_eq : (box23071_8_gram1_right.bind (run row23071Orientation.signs 1 0xb132)) = box23071_8_gram3_run0 := by decide +kernel

private theorem box23071_8_gram3_run : box23071_8_gram1_right.bind (run row23071Orientation.signs 1 0xb132) = box23071_8_gram3_run0 :=
  box23071_8_gram3_run0_eq

private def box23071_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram3_run0 0 0 2 11 (62193248926930) false).map Grid.toRows)
private def box23071_8_gram3_left : Option (Grid 12) := box23071_8_gram3_leftRows.map Grid.ofRows
private theorem box23071_8_gram3_left_eq : splitChild? row23071Orientation.signs box23071_8_gram3_run0 0 0 2 11 (62193248926930) false = box23071_8_gram3_left := by decide +kernel

private def box23071_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram3_run0 0 0 2 11 (62193248926930) true).map Grid.toRows)
private def box23071_8_gram3_right : Option (Grid 12) := box23071_8_gram3_rightRows.map Grid.ofRows
private theorem box23071_8_gram3_right_eq : splitChild? row23071Orientation.signs box23071_8_gram3_run0 0 0 2 11 (62193248926930) true = box23071_8_gram3_right := by decide +kernel

private def box23071_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram3_left.bind (run row23071Orientation.signs 1 0x65b2))).map Grid.toRows)
private def box23071_8_gram4_run0 : Option (Grid 12) := box23071_8_gram4_run0Rows.map Grid.ofRows
private theorem box23071_8_gram4_run0_eq : (box23071_8_gram3_left.bind (run row23071Orientation.signs 1 0x65b2)) = box23071_8_gram4_run0 := by decide +kernel

private theorem box23071_8_gram4_run : box23071_8_gram3_left.bind (run row23071Orientation.signs 1 0x65b2) = box23071_8_gram4_run0 :=
  box23071_8_gram4_run0_eq

def box23071_8_gram4 : Tree 12 := .close 1 0x65b2
private theorem box23071_8_gram4_checked : box23071_8_gram4.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box23071_8_gram4_run (by decide +kernel)

private def box23071_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram3_right.bind (run row23071Orientation.signs 6 0xb46085b775b265b2b072b052))).map Grid.toRows)
private def box23071_8_gram5_run0 : Option (Grid 12) := box23071_8_gram5_run0Rows.map Grid.ofRows
private theorem box23071_8_gram5_run0_eq : (box23071_8_gram3_right.bind (run row23071Orientation.signs 6 0xb46085b775b265b2b072b052)) = box23071_8_gram5_run0 := by decide +kernel

private theorem box23071_8_gram5_run : box23071_8_gram3_right.bind (run row23071Orientation.signs 6 0xb46085b775b265b2b072b052) = box23071_8_gram5_run0 :=
  box23071_8_gram5_run0_eq

private def box23071_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram5_run0 0 0 0 7 (173714822858960) false).map Grid.toRows)
private def box23071_8_gram5_left : Option (Grid 12) := box23071_8_gram5_leftRows.map Grid.ofRows
private theorem box23071_8_gram5_left_eq : splitChild? row23071Orientation.signs box23071_8_gram5_run0 0 0 0 7 (173714822858960) false = box23071_8_gram5_left := by decide +kernel

private def box23071_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram5_run0 0 0 0 7 (173714822858960) true).map Grid.toRows)
private def box23071_8_gram5_right : Option (Grid 12) := box23071_8_gram5_rightRows.map Grid.ofRows
private theorem box23071_8_gram5_right_eq : splitChild? row23071Orientation.signs box23071_8_gram5_run0 0 0 0 7 (173714822858960) true = box23071_8_gram5_right := by decide +kernel

private def box23071_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram5_left.bind (run row23071Orientation.signs 32 0x649364b2b4a263a243a2a382a6424281432181302130321063a9a3b8b2a882a7a28742b62185b375a6b275b2b4a2b3a243a2738280724281a94021303210b2a882b782a742a62185a07282baa2b7a27373b8b370))).map Grid.toRows)
private def box23071_8_gram6_run0 : Option (Grid 12) := box23071_8_gram6_run0Rows.map Grid.ofRows
private theorem box23071_8_gram6_run0_eq : (box23071_8_gram5_left.bind (run row23071Orientation.signs 32 0x649364b2b4a263a243a2a382a6424281432181302130321063a9a3b8b2a882a7a28742b62185b375a6b275b2b4a2b3a243a2738280724281a94021303210b2a882b782a742a62185a07282baa2b7a27373b8b370)) = box23071_8_gram6_run0 := by decide +kernel

private def box23071_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram6_run0.bind (run row23071Orientation.signs 10 0x649364b2b4a263a243a2a382a642428143218130))).map Grid.toRows)
private def box23071_8_gram6_run32 : Option (Grid 12) := box23071_8_gram6_run32Rows.map Grid.ofRows
private theorem box23071_8_gram6_run32_eq : (box23071_8_gram6_run0.bind (run row23071Orientation.signs 10 0x649364b2b4a263a243a2a382a642428143218130)) = box23071_8_gram6_run32 := by decide +kernel

private theorem box23071_8_gram6_run : box23071_8_gram5_left.bind (run row23071Orientation.signs 42 0x649364b2b4a263a243a2a382a6424281432181302130321063a9a3b8b2a882a7a28742b62185b375a6b275b2b4a2b3a243a2738280724281a94021303210b2a882b782a742a62185a07282baa2b7a27373b8b370) = box23071_8_gram6_run32 :=
  run_from_eq row23071Orientation.signs 32 10 0x649364b2b4a263a243a2a382a6424281432181302130321063a9a3b8b2a882a7a28742b62185b375a6b275b2b4a2b3a243a2738280724281a94021303210b2a882b782a742a62185a07282baa2b7a27373b8b370 box23071_8_gram6_run0_eq (box23071_8_gram6_run32_eq)

def box23071_8_gram6 : Tree 12 := .close 42 0x649364b2b4a263a243a2a382a6424281432181302130321063a9a3b8b2a882a7a28742b62185b375a6b275b2b4a2b3a243a2738280724281a94021303210b2a882b782a742a62185a07282baa2b7a27373b8b370
private theorem box23071_8_gram6_checked : box23071_8_gram6.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box23071_8_gram6_run (by decide +kernel)

private def box23071_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram5_right.bind (run row23071Orientation.signs 32 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372b172b462b1526152a642428176b021b032a06490813071302130a3b873b8a0b870b8b2a882b7a0b780b782a7b08742a6b17571b270b2b1a260a27182b372b35232a06490a130213082baa3b873b8a0b8a2b780b782a7b387b087a273b372b352b052605250217120321080ba73b8a0b7a08721b5b17550b2b372b07271307320))).map Grid.toRows)
private def box23071_8_gram7_run0 : Option (Grid 12) := box23071_8_gram7_run0Rows.map Grid.ofRows
private theorem box23071_8_gram7_run0_eq : (box23071_8_gram5_right.bind (run row23071Orientation.signs 32 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372b172b462b1526152a642428176b021b032a06490813071302130a3b873b8a0b870b8b2a882b7a0b780b782a7b08742a6b17571b270b2b1a260a27182b372b35232a06490a130213082baa3b873b8a0b8a2b780b782a7b387b087a273b372b352b052605250217120321080ba73b8a0b7a08721b5b17550b2b372b07271307320)) = box23071_8_gram7_run0 := by decide +kernel

private def box23071_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram7_run0.bind (run row23071Orientation.signs 32 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372b172b462b1526152a642428176b021b032a06490813071302130a3b873b8a0b870b8b2a882b7a0b780b782a7b08742a6b17571b270b2b1a260a27182b372b352))).map Grid.toRows)
private def box23071_8_gram7_run32 : Option (Grid 12) := box23071_8_gram7_run32Rows.map Grid.ofRows
private theorem box23071_8_gram7_run32_eq : (box23071_8_gram7_run0.bind (run row23071Orientation.signs 32 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372b172b462b1526152a642428176b021b032a06490813071302130a3b873b8a0b870b8b2a882b7a0b780b782a7b08742a6b17571b270b2b1a260a27182b372b352)) = box23071_8_gram7_run32 := by decide +kernel

private def box23071_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram7_run32.bind (run row23071Orientation.signs 13 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372))).map Grid.toRows)
private def box23071_8_gram7_run64 : Option (Grid 12) := box23071_8_gram7_run64Rows.map Grid.ofRows
private theorem box23071_8_gram7_run64_eq : (box23071_8_gram7_run32.bind (run row23071Orientation.signs 13 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372)) = box23071_8_gram7_run64 := by decide +kernel

private theorem box23071_8_gram7_run : box23071_8_gram5_right.bind (run row23071Orientation.signs 77 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372b172b462b1526152a642428176b021b032a06490813071302130a3b873b8a0b870b8b2a882b7a0b780b782a7b08742a6b17571b270b2b1a260a27182b372b35232a06490a130213082baa3b873b8a0b8a2b780b782a7b387b087a273b372b352b052605250217120321080ba73b8a0b7a08721b5b17550b2b372b07271307320) = box23071_8_gram7_run64 :=
  run_from_eq row23071Orientation.signs 32 45 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372b172b462b1526152a642428176b021b032a06490813071302130a3b873b8a0b870b8b2a882b7a0b780b782a7b08742a6b17571b270b2b1a260a27182b372b35232a06490a130213082baa3b873b8a0b8a2b780b782a7b387b087a273b372b352b052605250217120321080ba73b8a0b7a08721b5b17550b2b372b07271307320 box23071_8_gram7_run0_eq (run_from_eq row23071Orientation.signs 32 13 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372b172b462b1526152a642428176b021b032a06490813071302130a3b873b8a0b870b8b2a882b7a0b780b782a7b08742a6b17571b270b2b1a260a27182b372b352 box23071_8_gram7_run32_eq (box23071_8_gram7_run64_eq))

def box23071_8_gram7 : Tree 12 := .close 77 0x21b6b27661b4b164b17376b264b271b261b276a2b4a27382b372b172b462b1526152a642428176b021b032a06490813071302130a3b873b8a0b870b8b2a882b7a0b780b782a7b08742a6b17571b270b2b1a260a27182b372b35232a06490a130213082baa3b873b8a0b8a2b780b782a7b387b087a273b372b352b052605250217120321080ba73b8a0b7a08721b5b17550b2b372b07271307320
private theorem box23071_8_gram7_checked : box23071_8_gram7.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box23071_8_gram7_run (by decide +kernel)

def box23071_8_gram5 : Tree 12 := .split 6 0xb46085b775b265b2b072b052 0 7 (173714822858960) box23071_8_gram6 box23071_8_gram7
private theorem box23071_8_gram5_checked : box23071_8_gram5.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box23071_8_gram5_run box23071_8_gram5_left_eq box23071_8_gram5_right_eq box23071_8_gram6_checked box23071_8_gram7_checked

def box23071_8_gram3 : Tree 12 := .split 1 0xb132 2 11 (62193248926930) box23071_8_gram4 box23071_8_gram5
private theorem box23071_8_gram3_checked : box23071_8_gram3.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box23071_8_gram3_run box23071_8_gram3_left_eq box23071_8_gram3_right_eq box23071_8_gram4_checked box23071_8_gram5_checked

def box23071_8_gram1 : Tree 12 := .split 45 0x73b8a27376a2b37273b8a273b37273b8b37273b8b37273b8b37273b8b37273b8b372321073b8a2532153b3722130321073b82153b3722130321073b82153b3722130321073b82153b3722130321073b82153b372b06221303210 0 7 (138839095789280) box23071_8_gram2 box23071_8_gram3
private theorem box23071_8_gram1_checked : box23071_8_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23071_8_gram1_run box23071_8_gram1_left_eq box23071_8_gram1_right_eq box23071_8_gram2_checked box23071_8_gram3_checked

private def box23071_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram0_right.bind (run row23071Orientation.signs 7 0x76a2b0524281502182b742a6a2b5))).map Grid.toRows)
private def box23071_8_gram8_run0 : Option (Grid 12) := box23071_8_gram8_run0Rows.map Grid.ofRows
private theorem box23071_8_gram8_run0_eq : (box23071_8_gram0_right.bind (run row23071Orientation.signs 7 0x76a2b0524281502182b742a6a2b5)) = box23071_8_gram8_run0 := by decide +kernel

private theorem box23071_8_gram8_run : box23071_8_gram0_right.bind (run row23071Orientation.signs 7 0x76a2b0524281502182b742a6a2b5) = box23071_8_gram8_run0 :=
  box23071_8_gram8_run0_eq

private def box23071_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram8_run0 0 0 0 7 (139516996133316) false).map Grid.toRows)
private def box23071_8_gram8_left : Option (Grid 12) := box23071_8_gram8_leftRows.map Grid.ofRows
private theorem box23071_8_gram8_left_eq : splitChild? row23071Orientation.signs box23071_8_gram8_run0 0 0 0 7 (139516996133316) false = box23071_8_gram8_left := by decide +kernel

private def box23071_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram8_run0 0 0 0 7 (139516996133316) true).map Grid.toRows)
private def box23071_8_gram8_right : Option (Grid 12) := box23071_8_gram8_rightRows.map Grid.ofRows
private theorem box23071_8_gram8_right_eq : splitChild? row23071Orientation.signs box23071_8_gram8_run0 0 0 0 7 (139516996133316) true = box23071_8_gram8_right := by decide +kernel

private def box23071_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram8_left.bind (run row23071Orientation.signs 9 0xa094906464a0a960a0b770a4b072a0727460))).map Grid.toRows)
private def box23071_8_gram9_run0 : Option (Grid 12) := box23071_8_gram9_run0Rows.map Grid.ofRows
private theorem box23071_8_gram9_run0_eq : (box23071_8_gram8_left.bind (run row23071Orientation.signs 9 0xa094906464a0a960a0b770a4b072a0727460)) = box23071_8_gram9_run0 := by decide +kernel

private theorem box23071_8_gram9_run : box23071_8_gram8_left.bind (run row23071Orientation.signs 9 0xa094906464a0a960a0b770a4b072a0727460) = box23071_8_gram9_run0 :=
  box23071_8_gram9_run0_eq

def box23071_8_gram9 : Tree 12 := .close 9 0xa094906464a0a960a0b770a4b072a0727460
private theorem box23071_8_gram9_checked : box23071_8_gram9.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box23071_8_gram9_run (by decide +kernel)

private theorem box23071_8_gram10_run : box23071_8_gram8_right.bind (run row23071Orientation.signs 0 0x0) = box23071_8_gram8_right :=
  run_from_zero row23071Orientation.signs 0 box23071_8_gram8_right

private def box23071_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram8_right 0 0 2 11 (133403423811874) false).map Grid.toRows)
private def box23071_8_gram10_left : Option (Grid 12) := box23071_8_gram10_leftRows.map Grid.ofRows
private theorem box23071_8_gram10_left_eq : splitChild? row23071Orientation.signs box23071_8_gram8_right 0 0 2 11 (133403423811874) false = box23071_8_gram10_left := by decide +kernel

private def box23071_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram8_right 0 0 2 11 (133403423811874) true).map Grid.toRows)
private def box23071_8_gram10_right : Option (Grid 12) := box23071_8_gram10_rightRows.map Grid.ofRows
private theorem box23071_8_gram10_right_eq : splitChild? row23071Orientation.signs box23071_8_gram8_right 0 0 2 11 (133403423811874) true = box23071_8_gram10_right := by decide +kernel

private def box23071_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram10_left.bind (run row23071Orientation.signs 4 0x64906152605265b2))).map Grid.toRows)
private def box23071_8_gram11_run0 : Option (Grid 12) := box23071_8_gram11_run0Rows.map Grid.ofRows
private theorem box23071_8_gram11_run0_eq : (box23071_8_gram10_left.bind (run row23071Orientation.signs 4 0x64906152605265b2)) = box23071_8_gram11_run0 := by decide +kernel

private theorem box23071_8_gram11_run : box23071_8_gram10_left.bind (run row23071Orientation.signs 4 0x64906152605265b2) = box23071_8_gram11_run0 :=
  box23071_8_gram11_run0_eq

private def box23071_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram11_run0 0 0 0 7 (174053773030978) false).map Grid.toRows)
private def box23071_8_gram11_left : Option (Grid 12) := box23071_8_gram11_leftRows.map Grid.ofRows
private theorem box23071_8_gram11_left_eq : splitChild? row23071Orientation.signs box23071_8_gram11_run0 0 0 0 7 (174053773030978) false = box23071_8_gram11_left := by decide +kernel

private def box23071_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram11_run0 0 0 0 7 (174053773030978) true).map Grid.toRows)
private def box23071_8_gram11_right : Option (Grid 12) := box23071_8_gram11_rightRows.map Grid.ofRows
private theorem box23071_8_gram11_right_eq : splitChild? row23071Orientation.signs box23071_8_gram11_run0 0 0 0 7 (174053773030978) true = box23071_8_gram11_right := by decide +kernel

private def box23071_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram11_left.bind (run row23071Orientation.signs 1 0xa087))).map Grid.toRows)
private def box23071_8_gram12_run0 : Option (Grid 12) := box23071_8_gram12_run0Rows.map Grid.ofRows
private theorem box23071_8_gram12_run0_eq : (box23071_8_gram11_left.bind (run row23071Orientation.signs 1 0xa087)) = box23071_8_gram12_run0 := by decide +kernel

private theorem box23071_8_gram12_run : box23071_8_gram11_left.bind (run row23071Orientation.signs 1 0xa087) = box23071_8_gram12_run0 :=
  box23071_8_gram12_run0_eq

private def box23071_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram12_run0 0 0 2 11 (115600880090638) false).map Grid.toRows)
private def box23071_8_gram12_left : Option (Grid 12) := box23071_8_gram12_leftRows.map Grid.ofRows
private theorem box23071_8_gram12_left_eq : splitChild? row23071Orientation.signs box23071_8_gram12_run0 0 0 2 11 (115600880090638) false = box23071_8_gram12_left := by decide +kernel

private def box23071_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram12_run0 0 0 2 11 (115600880090638) true).map Grid.toRows)
private def box23071_8_gram12_right : Option (Grid 12) := box23071_8_gram12_rightRows.map Grid.ofRows
private theorem box23071_8_gram12_right_eq : splitChild? row23071Orientation.signs box23071_8_gram12_run0 0 0 2 11 (115600880090638) true = box23071_8_gram12_right := by decide +kernel

private def box23071_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram12_left.bind (run row23071Orientation.signs 21 0x421042a621a640a661a4a164a6b2a0726490a130a2b7a0b7a2b56175a06460527130a5b775b265b2b072))).map Grid.toRows)
private def box23071_8_gram13_run0 : Option (Grid 12) := box23071_8_gram13_run0Rows.map Grid.ofRows
private theorem box23071_8_gram13_run0_eq : (box23071_8_gram12_left.bind (run row23071Orientation.signs 21 0x421042a621a640a661a4a164a6b2a0726490a130a2b7a0b7a2b56175a06460527130a5b775b265b2b072)) = box23071_8_gram13_run0 := by decide +kernel

private theorem box23071_8_gram13_run : box23071_8_gram12_left.bind (run row23071Orientation.signs 21 0x421042a621a640a661a4a164a6b2a0726490a130a2b7a0b7a2b56175a06460527130a5b775b265b2b072) = box23071_8_gram13_run0 :=
  box23071_8_gram13_run0_eq

def box23071_8_gram13 : Tree 12 := .close 21 0x421042a621a640a661a4a164a6b2a0726490a130a2b7a0b7a2b56175a06460527130a5b775b265b2b072
private theorem box23071_8_gram13_checked : box23071_8_gram13.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box23071_8_gram13_run (by decide +kernel)

private def box23071_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram12_right.bind (run row23071Orientation.signs 9 0xb26464b0b4a042a0a0b742a6a2b5b072b052))).map Grid.toRows)
private def box23071_8_gram14_run0 : Option (Grid 12) := box23071_8_gram14_run0Rows.map Grid.ofRows
private theorem box23071_8_gram14_run0_eq : (box23071_8_gram12_right.bind (run row23071Orientation.signs 9 0xb26464b0b4a042a0a0b742a6a2b5b072b052)) = box23071_8_gram14_run0 := by decide +kernel

private theorem box23071_8_gram14_run : box23071_8_gram12_right.bind (run row23071Orientation.signs 9 0xb26464b0b4a042a0a0b742a6a2b5b072b052) = box23071_8_gram14_run0 :=
  box23071_8_gram14_run0_eq

def box23071_8_gram14 : Tree 12 := .close 9 0xb26464b0b4a042a0a0b742a6a2b5b072b052
private theorem box23071_8_gram14_checked : box23071_8_gram14.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box23071_8_gram14_run (by decide +kernel)

def box23071_8_gram12 : Tree 12 := .split 1 0xa087 2 11 (115600880090638) box23071_8_gram13 box23071_8_gram14
private theorem box23071_8_gram12_checked : box23071_8_gram12.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box23071_8_gram12_run box23071_8_gram12_left_eq box23071_8_gram12_right_eq box23071_8_gram13_checked box23071_8_gram14_checked

private def box23071_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram11_right.bind (run row23071Orientation.signs 3 0xa08773207120))).map Grid.toRows)
private def box23071_8_gram15_run0 : Option (Grid 12) := box23071_8_gram15_run0Rows.map Grid.ofRows
private theorem box23071_8_gram15_run0_eq : (box23071_8_gram11_right.bind (run row23071Orientation.signs 3 0xa08773207120)) = box23071_8_gram15_run0 := by decide +kernel

private theorem box23071_8_gram15_run : box23071_8_gram11_right.bind (run row23071Orientation.signs 3 0xa08773207120) = box23071_8_gram15_run0 :=
  box23071_8_gram15_run0_eq

private def box23071_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram15_run0 0 0 2 11 (115600880090638) false).map Grid.toRows)
private def box23071_8_gram15_left : Option (Grid 12) := box23071_8_gram15_leftRows.map Grid.ofRows
private theorem box23071_8_gram15_left_eq : splitChild? row23071Orientation.signs box23071_8_gram15_run0 0 0 2 11 (115600880090638) false = box23071_8_gram15_left := by decide +kernel

private def box23071_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_8_gram15_run0 0 0 2 11 (115600880090638) true).map Grid.toRows)
private def box23071_8_gram15_right : Option (Grid 12) := box23071_8_gram15_rightRows.map Grid.ofRows
private theorem box23071_8_gram15_right_eq : splitChild? row23071Orientation.signs box23071_8_gram15_run0 0 0 2 11 (115600880090638) true = box23071_8_gram15_right := by decide +kernel

private def box23071_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram15_left.bind (run row23071Orientation.signs 32 0x54212130321042b621a6548661a4a164a6b261b2b4a2a182428164902130321082ba86b7a2b742a6a2b521b5b4a5b175618476b26052548171302130321086b7a5b785b776b521b5b175617575b265b2))).map Grid.toRows)
private def box23071_8_gram16_run0 : Option (Grid 12) := box23071_8_gram16_run0Rows.map Grid.ofRows
private theorem box23071_8_gram16_run0_eq : (box23071_8_gram15_left.bind (run row23071Orientation.signs 32 0x54212130321042b621a6548661a4a164a6b261b2b4a2a182428164902130321082ba86b7a2b742a6a2b521b5b4a5b175618476b26052548171302130321086b7a5b785b776b521b5b175617575b265b2)) = box23071_8_gram16_run0 := by decide +kernel

private def box23071_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram16_run0.bind (run row23071Orientation.signs 8 0x54212130321042b621a6548661a4a164))).map Grid.toRows)
private def box23071_8_gram16_run32 : Option (Grid 12) := box23071_8_gram16_run32Rows.map Grid.ofRows
private theorem box23071_8_gram16_run32_eq : (box23071_8_gram16_run0.bind (run row23071Orientation.signs 8 0x54212130321042b621a6548661a4a164)) = box23071_8_gram16_run32 := by decide +kernel

private theorem box23071_8_gram16_run : box23071_8_gram15_left.bind (run row23071Orientation.signs 40 0x54212130321042b621a6548661a4a164a6b261b2b4a2a182428164902130321082ba86b7a2b742a6a2b521b5b4a5b175618476b26052548171302130321086b7a5b785b776b521b5b175617575b265b2) = box23071_8_gram16_run32 :=
  run_from_eq row23071Orientation.signs 32 8 0x54212130321042b621a6548661a4a164a6b261b2b4a2a182428164902130321082ba86b7a2b742a6a2b521b5b4a5b175618476b26052548171302130321086b7a5b785b776b521b5b175617575b265b2 box23071_8_gram16_run0_eq (box23071_8_gram16_run32_eq)

def box23071_8_gram16 : Tree 12 := .close 40 0x54212130321042b621a6548661a4a164a6b261b2b4a2a182428164902130321082ba86b7a2b742a6a2b521b5b4a5b175618476b26052548171302130321086b7a5b785b776b521b5b175617575b265b2
private theorem box23071_8_gram16_checked : box23071_8_gram16.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box23071_8_gram16_run (by decide +kernel)

private def box23071_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram15_right.bind (run row23071Orientation.signs 32 0x6481867184716471746176417621649021307120321074ba81ba71bab1a884a7a18721b6b175617571a461a4a16476526152605276427532a132713242814061502132a06490b4607460213074ba74b873b8a087a0642153a382b352605280324061502132a0b4602130a08742a66184a064a382803232a0649086b761a4a064a382a18276526152605282b7a2b576b265b2b072))).map Grid.toRows)
private def box23071_8_gram17_run0 : Option (Grid 12) := box23071_8_gram17_run0Rows.map Grid.ofRows
private theorem box23071_8_gram17_run0_eq : (box23071_8_gram15_right.bind (run row23071Orientation.signs 32 0x6481867184716471746176417621649021307120321074ba81ba71bab1a884a7a18721b6b175617571a461a4a16476526152605276427532a132713242814061502132a06490b4607460213074ba74b873b8a087a0642153a382b352605280324061502132a0b4602130a08742a66184a064a382803232a0649086b761a4a064a382a18276526152605282b7a2b576b265b2b072)) = box23071_8_gram17_run0 := by decide +kernel

private def box23071_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram17_run0.bind (run row23071Orientation.signs 32 0x6481867184716471746176417621649021307120321074ba81ba71bab1a884a7a18721b6b175617571a461a4a16476526152605276427532a132713242814061502132a06490b4607460213074ba74b873b8a087))).map Grid.toRows)
private def box23071_8_gram17_run32 : Option (Grid 12) := box23071_8_gram17_run32Rows.map Grid.ofRows
private theorem box23071_8_gram17_run32_eq : (box23071_8_gram17_run0.bind (run row23071Orientation.signs 32 0x6481867184716471746176417621649021307120321074ba81ba71bab1a884a7a18721b6b175617571a461a4a16476526152605276427532a132713242814061502132a06490b4607460213074ba74b873b8a087)) = box23071_8_gram17_run32 := by decide +kernel

private def box23071_8_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram17_run32.bind (run row23071Orientation.signs 10 0x6481867184716471746176417621649021307120))).map Grid.toRows)
private def box23071_8_gram17_run64 : Option (Grid 12) := box23071_8_gram17_run64Rows.map Grid.ofRows
private theorem box23071_8_gram17_run64_eq : (box23071_8_gram17_run32.bind (run row23071Orientation.signs 10 0x6481867184716471746176417621649021307120)) = box23071_8_gram17_run64 := by decide +kernel

private theorem box23071_8_gram17_run : box23071_8_gram15_right.bind (run row23071Orientation.signs 74 0x6481867184716471746176417621649021307120321074ba81ba71bab1a884a7a18721b6b175617571a461a4a16476526152605276427532a132713242814061502132a06490b4607460213074ba74b873b8a087a0642153a382b352605280324061502132a0b4602130a08742a66184a064a382803232a0649086b761a4a064a382a18276526152605282b7a2b576b265b2b072) = box23071_8_gram17_run64 :=
  run_from_eq row23071Orientation.signs 32 42 0x6481867184716471746176417621649021307120321074ba81ba71bab1a884a7a18721b6b175617571a461a4a16476526152605276427532a132713242814061502132a06490b4607460213074ba74b873b8a087a0642153a382b352605280324061502132a0b4602130a08742a66184a064a382803232a0649086b761a4a064a382a18276526152605282b7a2b576b265b2b072 box23071_8_gram17_run0_eq (run_from_eq row23071Orientation.signs 32 10 0x6481867184716471746176417621649021307120321074ba81ba71bab1a884a7a18721b6b175617571a461a4a16476526152605276427532a132713242814061502132a06490b4607460213074ba74b873b8a087 box23071_8_gram17_run32_eq (box23071_8_gram17_run64_eq))

def box23071_8_gram17 : Tree 12 := .close 74 0x6481867184716471746176417621649021307120321074ba81ba71bab1a884a7a18721b6b175617571a461a4a16476526152605276427532a132713242814061502132a06490b4607460213074ba74b873b8a087a0642153a382b352605280324061502132a0b4602130a08742a66184a064a382803232a0649086b761a4a064a382a18276526152605282b7a2b576b265b2b072
private theorem box23071_8_gram17_checked : box23071_8_gram17.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box23071_8_gram17_run (by decide +kernel)

def box23071_8_gram15 : Tree 12 := .split 3 0xa08773207120 2 11 (115600880090638) box23071_8_gram16 box23071_8_gram17
private theorem box23071_8_gram15_checked : box23071_8_gram15.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box23071_8_gram15_run box23071_8_gram15_left_eq box23071_8_gram15_right_eq box23071_8_gram16_checked box23071_8_gram17_checked

def box23071_8_gram11 : Tree 12 := .split 4 0x64906152605265b2 0 7 (174053773030978) box23071_8_gram12 box23071_8_gram15
private theorem box23071_8_gram11_checked : box23071_8_gram11.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box23071_8_gram11_run box23071_8_gram11_left_eq box23071_8_gram11_right_eq box23071_8_gram12_checked box23071_8_gram15_checked

private def box23071_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_8_gram10_right.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_8_gram18_run0 : Option (Grid 12) := box23071_8_gram18_run0Rows.map Grid.ofRows
private theorem box23071_8_gram18_run0_eq : (box23071_8_gram10_right.bind (run row23071Orientation.signs 1 0xb072)) = box23071_8_gram18_run0 := by decide +kernel

private theorem box23071_8_gram18_run : box23071_8_gram10_right.bind (run row23071Orientation.signs 1 0xb072) = box23071_8_gram18_run0 :=
  box23071_8_gram18_run0_eq

def box23071_8_gram18 : Tree 12 := .close 1 0xb072
private theorem box23071_8_gram18_checked : box23071_8_gram18.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box23071_8_gram18_run (by decide +kernel)

def box23071_8_gram10 : Tree 12 := .split 0 0x0 2 11 (133403423811874) box23071_8_gram11 box23071_8_gram18
private theorem box23071_8_gram10_checked : box23071_8_gram10.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box23071_8_gram10_run box23071_8_gram10_left_eq box23071_8_gram10_right_eq box23071_8_gram11_checked box23071_8_gram18_checked

def box23071_8_gram8 : Tree 12 := .split 7 0x76a2b0524281502182b742a6a2b5 0 7 (139516996133316) box23071_8_gram9 box23071_8_gram10
private theorem box23071_8_gram8_checked : box23071_8_gram8.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23071_8_gram8_run box23071_8_gram8_left_eq box23071_8_gram8_right_eq box23071_8_gram9_checked box23071_8_gram10_checked

def box23071_8_gram0 : Tree 12 := .split 35 0x2153213032102153213032102130321021532130321021534351805150212130321073857185a964a0642153548164902130321064a9a5b785b7a587b2752153a06221303210 2 11 (97798336369402) box23071_8_gram1 box23071_8_gram8
private theorem box23071_8_gram0_checked : box23071_8_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_8_start = true :=
  Tree.checkToFrom_split_eq box23071_8_gram0_run box23071_8_gram0_left_eq box23071_8_gram0_right_eq box23071_8_gram1_checked box23071_8_gram8_checked

def box23071_8 : CoherenceTree 12 := .box box23071_8_gram0

theorem box23071_8_checked : box23071_8.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23071_8_gram0)
    box23071_8_start_eq box23071_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
