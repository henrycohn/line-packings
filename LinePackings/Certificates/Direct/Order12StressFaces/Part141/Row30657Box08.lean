module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30657_8_start : Option (Grid 12) := box30657_8_startRows.map Grid.ofRows
private theorem box30657_8_start_eq : (some (angleStart row30657Pattern row30657Cuts (206743370393976, 207112806300908))) = box30657_8_start := by decide +kernel

private def box30657_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_start.bind (run row30657Orientation.signs 12 0x817484a7a28771a4a4b782b782ba73a9a4b85396a6857685))).map Grid.toRows)
private def box30657_8_gram0_run0 : Option (Grid 12) := box30657_8_gram0_run0Rows.map Grid.ofRows
private theorem box30657_8_gram0_run0_eq : (box30657_8_start.bind (run row30657Orientation.signs 12 0x817484a7a28771a4a4b782b782ba73a9a4b85396a6857685)) = box30657_8_gram0_run0 := by decide +kernel

private theorem box30657_8_gram0_run : box30657_8_start.bind (run row30657Orientation.signs 12 0x817484a7a28771a4a4b782b782ba73a9a4b85396a6857685) = box30657_8_gram0_run0 :=
  box30657_8_gram0_run0_eq

private def box30657_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_8_gram0_run0 0 0 6 7 (81252656317784) false).map Grid.toRows)
private def box30657_8_gram0_left : Option (Grid 12) := box30657_8_gram0_leftRows.map Grid.ofRows
private theorem box30657_8_gram0_left_eq : splitChild? row30657Orientation.signs box30657_8_gram0_run0 0 0 6 7 (81252656317784) false = box30657_8_gram0_left := by decide +kernel

private def box30657_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_8_gram0_run0 0 0 6 7 (81252656317784) true).map Grid.toRows)
private def box30657_8_gram0_right : Option (Grid 12) := box30657_8_gram0_rightRows.map Grid.ofRows
private theorem box30657_8_gram0_right_eq : splitChild? row30657Orientation.signs box30657_8_gram0_run0 0 0 6 7 (81252656317784) true = box30657_8_gram0_right := by decide +kernel

private def box30657_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram0_left.bind (run row30657Orientation.signs 11 0x63b973b8b37663b973b8b376b083807363b9b3767386))).map Grid.toRows)
private def box30657_8_gram1_run0 : Option (Grid 12) := box30657_8_gram1_run0Rows.map Grid.ofRows
private theorem box30657_8_gram1_run0_eq : (box30657_8_gram0_left.bind (run row30657Orientation.signs 11 0x63b973b8b37663b973b8b376b083807363b9b3767386)) = box30657_8_gram1_run0 := by decide +kernel

private theorem box30657_8_gram1_run : box30657_8_gram0_left.bind (run row30657Orientation.signs 11 0x63b973b8b37663b973b8b376b083807363b9b3767386) = box30657_8_gram1_run0 :=
  box30657_8_gram1_run0_eq

private def box30657_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_8_gram1_run0 0 0 6 7 (51741845357938) false).map Grid.toRows)
private def box30657_8_gram1_left : Option (Grid 12) := box30657_8_gram1_leftRows.map Grid.ofRows
private theorem box30657_8_gram1_left_eq : splitChild? row30657Orientation.signs box30657_8_gram1_run0 0 0 6 7 (51741845357938) false = box30657_8_gram1_left := by decide +kernel

private def box30657_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_8_gram1_run0 0 0 6 7 (51741845357938) true).map Grid.toRows)
private def box30657_8_gram1_right : Option (Grid 12) := box30657_8_gram1_rightRows.map Grid.ofRows
private theorem box30657_8_gram1_right_eq : splitChild? row30657Orientation.signs box30657_8_gram1_run0 0 0 6 7 (51741845357938) true = box30657_8_gram1_right := by decide +kernel

private def box30657_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram1_left.bind (run row30657Orientation.signs 6 0x769373b863b797b67386b376))).map Grid.toRows)
private def box30657_8_gram2_run0 : Option (Grid 12) := box30657_8_gram2_run0Rows.map Grid.ofRows
private theorem box30657_8_gram2_run0_eq : (box30657_8_gram1_left.bind (run row30657Orientation.signs 6 0x769373b863b797b67386b376)) = box30657_8_gram2_run0 := by decide +kernel

private theorem box30657_8_gram2_run : box30657_8_gram1_left.bind (run row30657Orientation.signs 6 0x769373b863b797b67386b376) = box30657_8_gram2_run0 :=
  box30657_8_gram2_run0_eq

def box30657_8_gram2 : Tree 12 := .close 6 0x769373b863b797b67386b376
private theorem box30657_8_gram2_checked : box30657_8_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30657_8_gram2_run (by decide +kernel)

private def box30657_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram1_right.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3b07370b2a072534163b9a3b873b832b743a7a287b2965386b376317592a3b07370b2534163b9a3b873b882b732b743a7b296548673865386b376317571a492a3b07370b285ba75ba63b953a9a3b832b7a287a9b695b6b5a6b29673865386b3769276a16597a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276))).map Grid.toRows)
private def box30657_8_gram3_run0 : Option (Grid 12) := box30657_8_gram3_run0Rows.map Grid.ofRows
private theorem box30657_8_gram3_run0_eq : (box30657_8_gram1_right.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3b07370b2a072534163b9a3b873b832b743a7a287b2965386b376317592a3b07370b2534163b9a3b873b882b732b743a7b296548673865386b376317571a492a3b07370b285ba75ba63b953a9a3b832b7a287a9b695b6b5a6b29673865386b3769276a16597a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276)) = box30657_8_gram3_run0 := by decide +kernel

private def box30657_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram3_run0.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3b07370b2a072534163b9a3b873b832b743a7a287b2965386b376317592a3b07370b2534163b9a3b873b882b732b743a7b296548673865386b376317571a492a3))).map Grid.toRows)
private def box30657_8_gram3_run32 : Option (Grid 12) := box30657_8_gram3_run32Rows.map Grid.ofRows
private theorem box30657_8_gram3_run32_eq : (box30657_8_gram3_run0.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3b07370b2a072534163b9a3b873b832b743a7a287b2965386b376317592a3b07370b2534163b9a3b873b882b732b743a7b296548673865386b376317571a492a3)) = box30657_8_gram3_run32 := by decide +kernel

private def box30657_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram3_run32.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3))).map Grid.toRows)
private def box30657_8_gram3_run64 : Option (Grid 12) := box30657_8_gram3_run64Rows.map Grid.ofRows
private theorem box30657_8_gram3_run64_eq : (box30657_8_gram3_run32.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3)) = box30657_8_gram3_run64 := by decide +kernel

private def box30657_8_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram3_run64.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b280724051))).map Grid.toRows)
private def box30657_8_gram3_run96 : Option (Grid 12) := box30657_8_gram3_run96Rows.map Grid.ofRows
private theorem box30657_8_gram3_run96_eq : (box30657_8_gram3_run64.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b280724051)) = box30657_8_gram3_run96 := by decide +kernel

private def box30657_8_gram3_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram3_run96.bind (run row30657Orientation.signs 10 0x907470624051504150a9a0b740b7b076709490a3))).map Grid.toRows)
private def box30657_8_gram3_run128 : Option (Grid 12) := box30657_8_gram3_run128Rows.map Grid.ofRows
private theorem box30657_8_gram3_run128_eq : (box30657_8_gram3_run96.bind (run row30657Orientation.signs 10 0x907470624051504150a9a0b740b7b076709490a3)) = box30657_8_gram3_run128 := by decide +kernel

private theorem box30657_8_gram3_run : box30657_8_gram1_right.bind (run row30657Orientation.signs 138 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3b07370b2a072534163b9a3b873b832b743a7a287b2965386b376317592a3b07370b2534163b9a3b873b882b732b743a7b296548673865386b376317571a492a3b07370b285ba75ba63b953a9a3b832b7a287a9b695b6b5a6b29673865386b3769276a16597a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276) = box30657_8_gram3_run128 :=
  run_from_eq row30657Orientation.signs 32 106 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3b07370b2a072534163b9a3b873b832b743a7a287b2965386b376317592a3b07370b2534163b9a3b873b882b732b743a7b296548673865386b376317571a492a3b07370b285ba75ba63b953a9a3b832b7a287a9b695b6b5a6b29673865386b3769276a16597a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276 box30657_8_gram3_run0_eq (run_from_eq row30657Orientation.signs 32 74 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3b07370b2a072534163b9a3b873b832b743a7a287b2965386b376317592a3b07370b2534163b9a3b873b882b732b743a7b296548673865386b376317571a492a3 box30657_8_gram3_run32_eq (run_from_eq row30657Orientation.signs 32 42 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3 box30657_8_gram3_run64_eq (run_from_eq row30657Orientation.signs 32 10 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b280724051 box30657_8_gram3_run96_eq (box30657_8_gram3_run128_eq))))

def box30657_8_gram3 : Tree 12 := .close 138 0x907470624051504150a9a0b740b7b076709490a36083b073a073807260727062405163b950a9a0b7709490a36083a073b07280727062405150a9a3b873b882b7b296b376709492a390a36083a07370b2807240517094b0735073904370b240515341a3b873b882b743a7b2965386b376317575a392a3b073507370b2534163b9a3b873b832b743a7b2965386b376317575a392a3b07370b2a072534163b9a3b873b832b743a7a287b2965386b376317592a3b07370b2534163b9a3b873b882b732b743a7b296548673865386b376317571a492a3b07370b285ba75ba63b953a9a3b832b7a287a9b695b6b5a6b29673865386b3769276a16597a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276
private theorem box30657_8_gram3_checked : box30657_8_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box30657_8_gram3_run (by decide +kernel)

def box30657_8_gram1 : Tree 12 := .split 11 0x63b973b8b37663b973b8b376b083807363b9b3767386 6 7 (51741845357938) box30657_8_gram2 box30657_8_gram3
private theorem box30657_8_gram1_checked : box30657_8_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30657_8_gram1_run box30657_8_gram1_left_eq box30657_8_gram1_right_eq box30657_8_gram2_checked box30657_8_gram3_checked

private def box30657_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram0_right.bind (run row30657Orientation.signs 1 0x7586))).map Grid.toRows)
private def box30657_8_gram4_run0 : Option (Grid 12) := box30657_8_gram4_run0Rows.map Grid.ofRows
private theorem box30657_8_gram4_run0_eq : (box30657_8_gram0_right.bind (run row30657Orientation.signs 1 0x7586)) = box30657_8_gram4_run0 := by decide +kernel

private theorem box30657_8_gram4_run : box30657_8_gram0_right.bind (run row30657Orientation.signs 1 0x7586) = box30657_8_gram4_run0 :=
  box30657_8_gram4_run0_eq

private def box30657_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_8_gram4_run0 0 0 6 7 (110763467277630) false).map Grid.toRows)
private def box30657_8_gram4_left : Option (Grid 12) := box30657_8_gram4_leftRows.map Grid.ofRows
private theorem box30657_8_gram4_left_eq : splitChild? row30657Orientation.signs box30657_8_gram4_run0 0 0 6 7 (110763467277630) false = box30657_8_gram4_left := by decide +kernel

private def box30657_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_8_gram4_run0 0 0 6 7 (110763467277630) true).map Grid.toRows)
private def box30657_8_gram4_right : Option (Grid 12) := box30657_8_gram4_rightRows.map Grid.ofRows
private theorem box30657_8_gram4_right_eq : splitChild? row30657Orientation.signs box30657_8_gram4_run0 0 0 6 7 (110763467277630) true = box30657_8_gram4_right := by decide +kernel

private def box30657_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram4_left.bind (run row30657Orientation.signs 30 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b0737082b3768073b072a9b6738653867082a6b786b782b7b397b276))).map Grid.toRows)
private def box30657_8_gram5_run0 : Option (Grid 12) := box30657_8_gram5_run0Rows.map Grid.ofRows
private theorem box30657_8_gram5_run0_eq : (box30657_8_gram4_left.bind (run row30657Orientation.signs 30 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b0737082b3768073b072a9b6738653867082a6b786b782b7b397b276)) = box30657_8_gram5_run0 := by decide +kernel

private theorem box30657_8_gram5_run : box30657_8_gram4_left.bind (run row30657Orientation.signs 30 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b0737082b3768073b072a9b6738653867082a6b786b782b7b397b276) = box30657_8_gram5_run0 :=
  box30657_8_gram5_run0_eq

private def box30657_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_8_gram5_run0 0 0 6 7 (96008061797707) false).map Grid.toRows)
private def box30657_8_gram5_left : Option (Grid 12) := box30657_8_gram5_leftRows.map Grid.ofRows
private theorem box30657_8_gram5_left_eq : splitChild? row30657Orientation.signs box30657_8_gram5_run0 0 0 6 7 (96008061797707) false = box30657_8_gram5_left := by decide +kernel

private def box30657_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_8_gram5_run0 0 0 6 7 (96008061797707) true).map Grid.toRows)
private def box30657_8_gram5_right : Option (Grid 12) := box30657_8_gram5_rightRows.map Grid.ofRows
private theorem box30657_8_gram5_right_eq : splitChild? row30657Orientation.signs box30657_8_gram5_run0 0 0 6 7 (96008061797707) true = box30657_8_gram5_right := by decide +kernel

private def box30657_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram5_left.bind (run row30657Orientation.signs 32 0x90a5a0959074a073904370b240b24051504195b6b5a6548673864386b073507370b240b2a07275ba63b973b8a6b786b742b76497b397b09797b6b576b276b07370b2))).map Grid.toRows)
private def box30657_8_gram6_run0 : Option (Grid 12) := box30657_8_gram6_run0Rows.map Grid.ofRows
private theorem box30657_8_gram6_run0_eq : (box30657_8_gram5_left.bind (run row30657Orientation.signs 32 0x90a5a0959074a073904370b240b24051504195b6b5a6548673864386b073507370b240b2a07275ba63b973b8a6b786b742b76497b397b09797b6b576b276b07370b2)) = box30657_8_gram6_run0 := by decide +kernel

private def box30657_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram6_run0.bind (run row30657Orientation.signs 1 0x90a5))).map Grid.toRows)
private def box30657_8_gram6_run32 : Option (Grid 12) := box30657_8_gram6_run32Rows.map Grid.ofRows
private theorem box30657_8_gram6_run32_eq : (box30657_8_gram6_run0.bind (run row30657Orientation.signs 1 0x90a5)) = box30657_8_gram6_run32 := by decide +kernel

private theorem box30657_8_gram6_run : box30657_8_gram5_left.bind (run row30657Orientation.signs 33 0x90a5a0959074a073904370b240b24051504195b6b5a6548673864386b073507370b240b2a07275ba63b973b8a6b786b742b76497b397b09797b6b576b276b07370b2) = box30657_8_gram6_run32 :=
  run_from_eq row30657Orientation.signs 32 1 0x90a5a0959074a073904370b240b24051504195b6b5a6548673864386b073507370b240b2a07275ba63b973b8a6b786b742b76497b397b09797b6b576b276b07370b2 box30657_8_gram6_run0_eq (box30657_8_gram6_run32_eq)

def box30657_8_gram6 : Tree 12 := .close 33 0x90a5a0959074a073904370b240b24051504195b6b5a6548673864386b073507370b240b2a07275ba63b973b8a6b786b742b76497b397b09797b6b576b276b07370b2
private theorem box30657_8_gram6_checked : box30657_8_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box30657_8_gram6_run (by decide +kernel)

private def box30657_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram5_right.bind (run row30657Orientation.signs 32 0x20a9a0b7a095b075a06570949074904370624051504143a754866073507370b240b2b492532085ba75ba63a953a932a95287a9b695b6b5a692a652a6a38673869276b07370b285ba75ba52ba63a9a6b786b764b742b76497b39797b67386b576b276b07370b2))).map Grid.toRows)
private def box30657_8_gram7_run0 : Option (Grid 12) := box30657_8_gram7_run0Rows.map Grid.ofRows
private theorem box30657_8_gram7_run0_eq : (box30657_8_gram5_right.bind (run row30657Orientation.signs 32 0x20a9a0b7a095b075a06570949074904370624051504143a754866073507370b240b2b492532085ba75ba63a953a932a95287a9b695b6b5a692a652a6a38673869276b07370b285ba75ba52ba63a9a6b786b764b742b76497b39797b67386b576b276b07370b2)) = box30657_8_gram7_run0 := by decide +kernel

private def box30657_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram7_run0.bind (run row30657Orientation.signs 19 0x20a9a0b7a095b075a06570949074904370624051504143a754866073507370b240b2b4925320))).map Grid.toRows)
private def box30657_8_gram7_run32 : Option (Grid 12) := box30657_8_gram7_run32Rows.map Grid.ofRows
private theorem box30657_8_gram7_run32_eq : (box30657_8_gram7_run0.bind (run row30657Orientation.signs 19 0x20a9a0b7a095b075a06570949074904370624051504143a754866073507370b240b2b4925320)) = box30657_8_gram7_run32 := by decide +kernel

private theorem box30657_8_gram7_run : box30657_8_gram5_right.bind (run row30657Orientation.signs 51 0x20a9a0b7a095b075a06570949074904370624051504143a754866073507370b240b2b492532085ba75ba63a953a932a95287a9b695b6b5a692a652a6a38673869276b07370b285ba75ba52ba63a9a6b786b764b742b76497b39797b67386b576b276b07370b2) = box30657_8_gram7_run32 :=
  run_from_eq row30657Orientation.signs 32 19 0x20a9a0b7a095b075a06570949074904370624051504143a754866073507370b240b2b492532085ba75ba63a953a932a95287a9b695b6b5a692a652a6a38673869276b07370b285ba75ba52ba63a9a6b786b764b742b76497b39797b67386b576b276b07370b2 box30657_8_gram7_run0_eq (box30657_8_gram7_run32_eq)

def box30657_8_gram7 : Tree 12 := .close 51 0x20a9a0b7a095b075a06570949074904370624051504143a754866073507370b240b2b492532085ba75ba63a953a932a95287a9b695b6b5a692a652a6a38673869276b07370b285ba75ba52ba63a9a6b786b764b742b76497b39797b67386b576b276b07370b2
private theorem box30657_8_gram7_checked : box30657_8_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box30657_8_gram7_run (by decide +kernel)

def box30657_8_gram5 : Tree 12 := .split 30 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b0737082b3768073b072a9b6738653867082a6b786b782b7b397b276 6 7 (96008061797707) box30657_8_gram6 box30657_8_gram7
private theorem box30657_8_gram5_checked : box30657_8_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box30657_8_gram5_run box30657_8_gram5_left_eq box30657_8_gram5_right_eq box30657_8_gram6_checked box30657_8_gram7_checked

private def box30657_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram4_right.bind (run row30657Orientation.signs 32 0x97549763637273627632548132a063a981b7a0957385b17490a3a9b27162b261a051502121305386318681766185817571b4b174a1747162213031a6a386b1a561858175a1747162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581759765618485ba75ba63a9a6b764b795b6b576))).map Grid.toRows)
private def box30657_8_gram8_run0 : Option (Grid 12) := box30657_8_gram8_run0Rows.map Grid.ofRows
private theorem box30657_8_gram8_run0_eq : (box30657_8_gram4_right.bind (run row30657Orientation.signs 32 0x97549763637273627632548132a063a981b7a0957385b17490a3a9b27162b261a051502121305386318681766185817571b4b174a1747162213031a6a386b1a561858175a1747162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581759765618485ba75ba63a9a6b764b795b6b576)) = box30657_8_gram8_run0 := by decide +kernel

private def box30657_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram8_run0.bind (run row30657Orientation.signs 32 0x97549763637273627632548132a063a981b7a0957385b17490a3a9b27162b261a051502121305386318681766185817571b4b174a1747162213031a6a386b1a561858175a1747162213063a932a9))).map Grid.toRows)
private def box30657_8_gram8_run32 : Option (Grid 12) := box30657_8_gram8_run32Rows.map Grid.ofRows
private theorem box30657_8_gram8_run32_eq : (box30657_8_gram8_run0.bind (run row30657Orientation.signs 32 0x97549763637273627632548132a063a981b7a0957385b17490a3a9b27162b261a051502121305386318681766185817571b4b174a1747162213031a6a386b1a561858175a1747162213063a932a9)) = box30657_8_gram8_run32 := by decide +kernel

private def box30657_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_8_gram8_run32.bind (run row30657Orientation.signs 7 0x97549763637273627632548132a0))).map Grid.toRows)
private def box30657_8_gram8_run64 : Option (Grid 12) := box30657_8_gram8_run64Rows.map Grid.ofRows
private theorem box30657_8_gram8_run64_eq : (box30657_8_gram8_run32.bind (run row30657Orientation.signs 7 0x97549763637273627632548132a0)) = box30657_8_gram8_run64 := by decide +kernel

private theorem box30657_8_gram8_run : box30657_8_gram4_right.bind (run row30657Orientation.signs 71 0x97549763637273627632548132a063a981b7a0957385b17490a3a9b27162b261a051502121305386318681766185817571b4b174a1747162213031a6a386b1a561858175a1747162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581759765618485ba75ba63a9a6b764b795b6b576) = box30657_8_gram8_run64 :=
  run_from_eq row30657Orientation.signs 32 39 0x97549763637273627632548132a063a981b7a0957385b17490a3a9b27162b261a051502121305386318681766185817571b4b174a1747162213031a6a386b1a561858175a1747162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581759765618485ba75ba63a9a6b764b795b6b576 box30657_8_gram8_run0_eq (run_from_eq row30657Orientation.signs 32 7 0x97549763637273627632548132a063a981b7a0957385b17490a3a9b27162b261a051502121305386318681766185817571b4b174a1747162213031a6a386b1a561858175a1747162213063a932a9 box30657_8_gram8_run32_eq (box30657_8_gram8_run64_eq))

def box30657_8_gram8 : Tree 12 := .close 71 0x97549763637273627632548132a063a981b7a0957385b17490a3a9b27162b261a051502121305386318681766185817571b4b174a1747162213031a6a386b1a561858175a1747162213063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581759765618485ba75ba63a9a6b764b795b6b576
private theorem box30657_8_gram8_checked : box30657_8_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box30657_8_gram8_run (by decide +kernel)

def box30657_8_gram4 : Tree 12 := .split 1 0x7586 6 7 (110763467277630) box30657_8_gram5 box30657_8_gram8
private theorem box30657_8_gram4_checked : box30657_8_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_8_gram4_run box30657_8_gram4_left_eq box30657_8_gram4_right_eq box30657_8_gram5_checked box30657_8_gram8_checked

def box30657_8_gram0 : Tree 12 := .split 12 0x817484a7a28771a4a4b782b782ba73a9a4b85396a6857685 6 7 (81252656317784) box30657_8_gram1 box30657_8_gram4
private theorem box30657_8_gram0_checked : box30657_8_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_8_start = true :=
  Tree.checkToFrom_split_eq box30657_8_gram0_run box30657_8_gram0_left_eq box30657_8_gram0_right_eq box30657_8_gram1_checked box30657_8_gram4_checked

def box30657_8 : CoherenceTree 12 := .box box30657_8_gram0

theorem box30657_8_checked : box30657_8.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30657_8_gram0)
    box30657_8_start_eq box30657_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
