module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30657_7_start : Option (Grid 12) := box30657_7_startRows.map Grid.ofRows
private theorem box30657_7_start_eq : (some (angleStart row30657Pattern row30657Cuts (206373934487043, 206743370393976))) = box30657_7_start := by decide +kernel

private def box30657_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_start.bind (run row30657Orientation.signs 11 0x817484a7a28771a4a4b782b782ba73a9a4b853967685))).map Grid.toRows)
private def box30657_7_gram0_run0 : Option (Grid 12) := box30657_7_gram0_run0Rows.map Grid.ofRows
private theorem box30657_7_gram0_run0_eq : (box30657_7_start.bind (run row30657Orientation.signs 11 0x817484a7a28771a4a4b782b782ba73a9a4b853967685)) = box30657_7_gram0_run0 := by decide +kernel

private theorem box30657_7_gram0_run : box30657_7_start.bind (run row30657Orientation.signs 11 0x817484a7a28771a4a4b782b782ba73a9a4b853967685) = box30657_7_gram0_run0 :=
  box30657_7_gram0_run0_eq

private def box30657_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_7_gram0_run0 0 0 6 7 (81375407942205) false).map Grid.toRows)
private def box30657_7_gram0_left : Option (Grid 12) := box30657_7_gram0_leftRows.map Grid.ofRows
private theorem box30657_7_gram0_left_eq : splitChild? row30657Orientation.signs box30657_7_gram0_run0 0 0 6 7 (81375407942205) false = box30657_7_gram0_left := by decide +kernel

private def box30657_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_7_gram0_run0 0 0 6 7 (81375407942205) true).map Grid.toRows)
private def box30657_7_gram0_right : Option (Grid 12) := box30657_7_gram0_rightRows.map Grid.ofRows
private theorem box30657_7_gram0_right_eq : splitChild? row30657Orientation.signs box30657_7_gram0_run0 0 0 6 7 (81375407942205) true = box30657_7_gram0_right := by decide +kernel

private def box30657_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram0_left.bind (run row30657Orientation.signs 6 0x63b9b083807373b8b3767386))).map Grid.toRows)
private def box30657_7_gram1_run0 : Option (Grid 12) := box30657_7_gram1_run0Rows.map Grid.ofRows
private theorem box30657_7_gram1_run0_eq : (box30657_7_gram0_left.bind (run row30657Orientation.signs 6 0x63b9b083807373b8b3767386)) = box30657_7_gram1_run0 := by decide +kernel

private theorem box30657_7_gram1_run : box30657_7_gram0_left.bind (run row30657Orientation.signs 6 0x63b9b083807373b8b3767386) = box30657_7_gram1_run0 :=
  box30657_7_gram1_run0_eq

private def box30657_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_7_gram1_run0 0 0 6 7 (51261004707492) false).map Grid.toRows)
private def box30657_7_gram1_left : Option (Grid 12) := box30657_7_gram1_leftRows.map Grid.ofRows
private theorem box30657_7_gram1_left_eq : splitChild? row30657Orientation.signs box30657_7_gram1_run0 0 0 6 7 (51261004707492) false = box30657_7_gram1_left := by decide +kernel

private def box30657_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_7_gram1_run0 0 0 6 7 (51261004707492) true).map Grid.toRows)
private def box30657_7_gram1_right : Option (Grid 12) := box30657_7_gram1_rightRows.map Grid.ofRows
private theorem box30657_7_gram1_right_eq : splitChild? row30657Orientation.signs box30657_7_gram1_run0 0 0 6 7 (51261004707492) true = box30657_7_gram1_right := by decide +kernel

private def box30657_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram1_left.bind (run row30657Orientation.signs 5 0x769363b797b67386b376))).map Grid.toRows)
private def box30657_7_gram2_run0 : Option (Grid 12) := box30657_7_gram2_run0Rows.map Grid.ofRows
private theorem box30657_7_gram2_run0_eq : (box30657_7_gram1_left.bind (run row30657Orientation.signs 5 0x769363b797b67386b376)) = box30657_7_gram2_run0 := by decide +kernel

private theorem box30657_7_gram2_run : box30657_7_gram1_left.bind (run row30657Orientation.signs 5 0x769363b797b67386b376) = box30657_7_gram2_run0 :=
  box30657_7_gram2_run0_eq

def box30657_7_gram2 : Tree 12 := .close 5 0x769363b797b67386b376
private theorem box30657_7_gram2_checked : box30657_7_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30657_7_gram2_run (by decide +kernel)

private def box30657_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram1_right.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072405150a9a3b873b882b742b7a0b7b296b376b076709492a36083b073a0738073904370b24051b0736073507370b2a072534163b9a3b873b832b743a7b29654865386b37692a3b07370b285ba75ba63b9a3b832b7a9b695b6b5a6b2967386b376927697a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276a673))).map Grid.toRows)
private def box30657_7_gram3_run0 : Option (Grid 12) := box30657_7_gram3_run0Rows.map Grid.ofRows
private theorem box30657_7_gram3_run0_eq : (box30657_7_gram1_right.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072405150a9a3b873b882b742b7a0b7b296b376b076709492a36083b073a0738073904370b24051b0736073507370b2a072534163b9a3b873b832b743a7b29654865386b37692a3b07370b285ba75ba63b9a3b832b7a9b695b6b5a6b2967386b376927697a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276a673)) = box30657_7_gram3_run0 := by decide +kernel

private def box30657_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram3_run0.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072405150a9a3b873b882b742b7a0b7b296b376b076709492a36083b073a0738073904370b24051b0736073507370b2a072534163b9a3b873b832b743a7b2965486))).map Grid.toRows)
private def box30657_7_gram3_run32 : Option (Grid 12) := box30657_7_gram3_run32Rows.map Grid.ofRows
private theorem box30657_7_gram3_run32_eq : (box30657_7_gram3_run0.bind (run row30657Orientation.signs 32 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072405150a9a3b873b882b742b7a0b7b296b376b076709492a36083b073a0738073904370b24051b0736073507370b2a072534163b9a3b873b832b743a7b2965486)) = box30657_7_gram3_run32 := by decide +kernel

private def box30657_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram3_run32.bind (run row30657Orientation.signs 14 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072))).map Grid.toRows)
private def box30657_7_gram3_run64 : Option (Grid 12) := box30657_7_gram3_run64Rows.map Grid.ofRows
private theorem box30657_7_gram3_run64_eq : (box30657_7_gram3_run32.bind (run row30657Orientation.signs 14 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072)) = box30657_7_gram3_run64 := by decide +kernel

private theorem box30657_7_gram3_run : box30657_7_gram1_right.bind (run row30657Orientation.signs 78 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072405150a9a3b873b882b742b7a0b7b296b376b076709492a36083b073a0738073904370b24051b0736073507370b2a072534163b9a3b873b832b743a7b29654865386b37692a3b07370b285ba75ba63b9a3b832b7a9b695b6b5a6b2967386b376927697a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276a673) = box30657_7_gram3_run64 :=
  run_from_eq row30657Orientation.signs 32 46 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072405150a9a3b873b882b742b7a0b7b296b376b076709492a36083b073a0738073904370b24051b0736073507370b2a072534163b9a3b873b832b743a7b29654865386b37692a3b07370b285ba75ba63b9a3b832b7a9b695b6b5a6b2967386b376927697a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276a673 box30657_7_gram3_run0_eq (run_from_eq row30657Orientation.signs 32 14 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072405150a9a3b873b882b742b7a0b7b296b376b076709492a36083b073a0738073904370b24051b0736073507370b2a072534163b9a3b873b832b743a7b2965486 box30657_7_gram3_run32_eq (box30657_7_gram3_run64_eq))

def box30657_7_gram3 : Tree 12 := .close 78 0x907470624051504150a9a0b7709490a36083a07370b240b2b0728072405150a9a3b873b882b742b7a0b7b296b376b076709492a36083b073a0738073904370b24051b0736073507370b2a072534163b9a3b873b832b743a7b29654865386b37692a3b07370b285ba75ba63b9a3b832b7a9b695b6b5a6b2967386b376927697a3b073708263b9a3b873b8a6b786b764b782b7649797b6b376b276a673
private theorem box30657_7_gram3_checked : box30657_7_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box30657_7_gram3_run (by decide +kernel)

def box30657_7_gram1 : Tree 12 := .split 6 0x63b9b083807373b8b3767386 6 7 (51261004707492) box30657_7_gram2 box30657_7_gram3
private theorem box30657_7_gram1_checked : box30657_7_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30657_7_gram1_run box30657_7_gram1_left_eq box30657_7_gram1_right_eq box30657_7_gram2_checked box30657_7_gram3_checked

private def box30657_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram0_right.bind (run row30657Orientation.signs 1 0x7586))).map Grid.toRows)
private def box30657_7_gram4_run0 : Option (Grid 12) := box30657_7_gram4_run0Rows.map Grid.ofRows
private theorem box30657_7_gram4_run0_eq : (box30657_7_gram0_right.bind (run row30657Orientation.signs 1 0x7586)) = box30657_7_gram4_run0 := by decide +kernel

private theorem box30657_7_gram4_run : box30657_7_gram0_right.bind (run row30657Orientation.signs 1 0x7586) = box30657_7_gram4_run0 :=
  box30657_7_gram4_run0_eq

private def box30657_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_7_gram4_run0 0 0 6 7 (111489811176918) false).map Grid.toRows)
private def box30657_7_gram4_left : Option (Grid 12) := box30657_7_gram4_leftRows.map Grid.ofRows
private theorem box30657_7_gram4_left_eq : splitChild? row30657Orientation.signs box30657_7_gram4_run0 0 0 6 7 (111489811176918) false = box30657_7_gram4_left := by decide +kernel

private def box30657_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_7_gram4_run0 0 0 6 7 (111489811176918) true).map Grid.toRows)
private def box30657_7_gram4_right : Option (Grid 12) := box30657_7_gram4_rightRows.map Grid.ofRows
private theorem box30657_7_gram4_right_eq : splitChild? row30657Orientation.signs box30657_7_gram4_run0 0 0 6 7 (111489811176918) true = box30657_7_gram4_right := by decide +kernel

private def box30657_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram4_left.bind (run row30657Orientation.signs 20 0x607370b2b07370b2b07370b2b07370b2b07370b2b073b0727082b3768073738686b782b7b397b276))).map Grid.toRows)
private def box30657_7_gram5_run0 : Option (Grid 12) := box30657_7_gram5_run0Rows.map Grid.ofRows
private theorem box30657_7_gram5_run0_eq : (box30657_7_gram4_left.bind (run row30657Orientation.signs 20 0x607370b2b07370b2b07370b2b07370b2b07370b2b073b0727082b3768073738686b782b7b397b276)) = box30657_7_gram5_run0 := by decide +kernel

private theorem box30657_7_gram5_run : box30657_7_gram4_left.bind (run row30657Orientation.signs 20 0x607370b2b07370b2b07370b2b07370b2b07370b2b073b0727082b3768073738686b782b7b397b276) = box30657_7_gram5_run0 :=
  box30657_7_gram5_run0_eq

private def box30657_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_7_gram5_run0 0 0 6 7 (96432609559561) false).map Grid.toRows)
private def box30657_7_gram5_left : Option (Grid 12) := box30657_7_gram5_leftRows.map Grid.ofRows
private theorem box30657_7_gram5_left_eq : splitChild? row30657Orientation.signs box30657_7_gram5_run0 0 0 6 7 (96432609559561) false = box30657_7_gram5_left := by decide +kernel

private def box30657_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_7_gram5_run0 0 0 6 7 (96432609559561) true).map Grid.toRows)
private def box30657_7_gram5_right : Option (Grid 12) := box30657_7_gram5_rightRows.map Grid.ofRows
private theorem box30657_7_gram5_right_eq : splitChild? row30657Orientation.signs box30657_7_gram5_run0 0 0 6 7 (96432609559561) true = box30657_7_gram5_right := by decide +kernel

private def box30657_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram5_left.bind (run row30657Orientation.signs 20 0xb0424051504150b7b5a65486b07370b240b275ba73b8a6b786b742b76497b397a68797b6b576b276))).map Grid.toRows)
private def box30657_7_gram6_run0 : Option (Grid 12) := box30657_7_gram6_run0Rows.map Grid.ofRows
private theorem box30657_7_gram6_run0_eq : (box30657_7_gram5_left.bind (run row30657Orientation.signs 20 0xb0424051504150b7b5a65486b07370b240b275ba73b8a6b786b742b76497b397a68797b6b576b276)) = box30657_7_gram6_run0 := by decide +kernel

private theorem box30657_7_gram6_run : box30657_7_gram5_left.bind (run row30657Orientation.signs 20 0xb0424051504150b7b5a65486b07370b240b275ba73b8a6b786b742b76497b397a68797b6b576b276) = box30657_7_gram6_run0 :=
  box30657_7_gram6_run0_eq

def box30657_7_gram6 : Tree 12 := .close 20 0xb0424051504150b7b5a65486b07370b240b275ba73b8a6b786b742b76497b397a68797b6b576b276
private theorem box30657_7_gram6_checked : box30657_7_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30657_7_gram6_run (by decide +kernel)

private def box30657_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram5_right.bind (run row30657Orientation.signs 32 0x8042803240515041325042b7528754865386507370b240b2b4925041532085ba75ba63a953a932a9a2875287a9b695b6b5a692a652a6548673869276b07370b240b285ba75baa6b786b782b742b76497b097a687528797b6b576b276b0737062))).map Grid.toRows)
private def box30657_7_gram7_run0 : Option (Grid 12) := box30657_7_gram7_run0Rows.map Grid.ofRows
private theorem box30657_7_gram7_run0_eq : (box30657_7_gram5_right.bind (run row30657Orientation.signs 32 0x8042803240515041325042b7528754865386507370b240b2b4925041532085ba75ba63a953a932a9a2875287a9b695b6b5a692a652a6548673869276b07370b240b285ba75baa6b786b782b742b76497b097a687528797b6b576b276b0737062)) = box30657_7_gram7_run0 := by decide +kernel

private def box30657_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram7_run0.bind (run row30657Orientation.signs 16 0x8042803240515041325042b7528754865386507370b240b2b4925041532085ba))).map Grid.toRows)
private def box30657_7_gram7_run32 : Option (Grid 12) := box30657_7_gram7_run32Rows.map Grid.ofRows
private theorem box30657_7_gram7_run32_eq : (box30657_7_gram7_run0.bind (run row30657Orientation.signs 16 0x8042803240515041325042b7528754865386507370b240b2b4925041532085ba)) = box30657_7_gram7_run32 := by decide +kernel

private theorem box30657_7_gram7_run : box30657_7_gram5_right.bind (run row30657Orientation.signs 48 0x8042803240515041325042b7528754865386507370b240b2b4925041532085ba75ba63a953a932a9a2875287a9b695b6b5a692a652a6548673869276b07370b240b285ba75baa6b786b782b742b76497b097a687528797b6b576b276b0737062) = box30657_7_gram7_run32 :=
  run_from_eq row30657Orientation.signs 32 16 0x8042803240515041325042b7528754865386507370b240b2b4925041532085ba75ba63a953a932a9a2875287a9b695b6b5a692a652a6548673869276b07370b240b285ba75baa6b786b782b742b76497b097a687528797b6b576b276b0737062 box30657_7_gram7_run0_eq (box30657_7_gram7_run32_eq)

def box30657_7_gram7 : Tree 12 := .close 48 0x8042803240515041325042b7528754865386507370b240b2b4925041532085ba75ba63a953a932a9a2875287a9b695b6b5a692a652a6548673869276b07370b240b285ba75baa6b786b782b742b76497b097a687528797b6b576b276b0737062
private theorem box30657_7_gram7_checked : box30657_7_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30657_7_gram7_run (by decide +kernel)

def box30657_7_gram5 : Tree 12 := .split 20 0x607370b2b07370b2b07370b2b07370b2b07370b2b073b0727082b3768073738686b782b7b397b276 6 7 (96432609559561) box30657_7_gram6 box30657_7_gram7
private theorem box30657_7_gram5_checked : box30657_7_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30657_7_gram5_run box30657_7_gram5_left_eq box30657_7_gram5_right_eq box30657_7_gram6_checked box30657_7_gram7_checked

private def box30657_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram4_right.bind (run row30657Orientation.signs 32 0x7195917571949174975497a3a963637273627162548132a02130321063a981b73186a09573856185817571b4b17490a37162a0515021213031a6a386b1a591a561858175a17471622130532063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581756184906385ba75ba63a9a6b764b795b65386b576))).map Grid.toRows)
private def box30657_7_gram8_run0 : Option (Grid 12) := box30657_7_gram8_run0Rows.map Grid.ofRows
private theorem box30657_7_gram8_run0_eq : (box30657_7_gram4_right.bind (run row30657Orientation.signs 32 0x7195917571949174975497a3a963637273627162548132a02130321063a981b73186a09573856185817571b4b17490a37162a0515021213031a6a386b1a591a561858175a17471622130532063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581756184906385ba75ba63a9a6b764b795b65386b576)) = box30657_7_gram8_run0 := by decide +kernel

private def box30657_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram8_run0.bind (run row30657Orientation.signs 32 0x7195917571949174975497a3a963637273627162548132a02130321063a981b73186a09573856185817571b4b17490a37162a0515021213031a6a386b1a591a561858175a17471622130532063a932a9a9b6))).map Grid.toRows)
private def box30657_7_gram8_run32 : Option (Grid 12) := box30657_7_gram8_run32Rows.map Grid.ofRows
private theorem box30657_7_gram8_run32_eq : (box30657_7_gram8_run0.bind (run row30657Orientation.signs 32 0x7195917571949174975497a3a963637273627162548132a02130321063a981b73186a09573856185817571b4b17490a37162a0515021213031a6a386b1a591a561858175a17471622130532063a932a9a9b6)) = box30657_7_gram8_run32 := by decide +kernel

private def box30657_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_7_gram8_run32.bind (run row30657Orientation.signs 9 0x7195917571949174975497a3a96363727362))).map Grid.toRows)
private def box30657_7_gram8_run64 : Option (Grid 12) := box30657_7_gram8_run64Rows.map Grid.ofRows
private theorem box30657_7_gram8_run64_eq : (box30657_7_gram8_run32.bind (run row30657Orientation.signs 9 0x7195917571949174975497a3a96363727362)) = box30657_7_gram8_run64 := by decide +kernel

private theorem box30657_7_gram8_run : box30657_7_gram4_right.bind (run row30657Orientation.signs 73 0x7195917571949174975497a3a963637273627162548132a02130321063a981b73186a09573856185817571b4b17490a37162a0515021213031a6a386b1a591a561858175a17471622130532063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581756184906385ba75ba63a9a6b764b795b65386b576) = box30657_7_gram8_run64 :=
  run_from_eq row30657Orientation.signs 32 41 0x7195917571949174975497a3a963637273627162548132a02130321063a981b73186a09573856185817571b4b17490a37162a0515021213031a6a386b1a591a561858175a17471622130532063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581756184906385ba75ba63a9a6b764b795b65386b576 box30657_7_gram8_run0_eq (run_from_eq row30657Orientation.signs 32 9 0x7195917571949174975497a3a963637273627162548132a02130321063a981b73186a09573856185817571b4b17490a37162a0515021213031a6a386b1a591a561858175a17471622130532063a932a9a9b6 box30657_7_gram8_run32_eq (box30657_7_gram8_run64_eq))

def box30657_7_gram8 : Tree 12 := .close 73 0x7195917571949174975497a3a963637273627162548132a02130321063a981b73186a09573856185817571b4b17490a37162a0515021213031a6a386b1a591a561858175a17471622130532063a932a9a9b692a631a6a3866185a17581757162213063a932a9a6b75287a9b692a631a6a386a685768561858675a17581756184906385ba75ba63a9a6b764b795b65386b576
private theorem box30657_7_gram8_checked : box30657_7_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30657_7_gram8_run (by decide +kernel)

def box30657_7_gram4 : Tree 12 := .split 1 0x7586 6 7 (111489811176918) box30657_7_gram5 box30657_7_gram8
private theorem box30657_7_gram4_checked : box30657_7_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_7_gram4_run box30657_7_gram4_left_eq box30657_7_gram4_right_eq box30657_7_gram5_checked box30657_7_gram8_checked

def box30657_7_gram0 : Tree 12 := .split 11 0x817484a7a28771a4a4b782b782ba73a9a4b853967685 6 7 (81375407942205) box30657_7_gram1 box30657_7_gram4
private theorem box30657_7_gram0_checked : box30657_7_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_7_start = true :=
  Tree.checkToFrom_split_eq box30657_7_gram0_run box30657_7_gram0_left_eq box30657_7_gram0_right_eq box30657_7_gram1_checked box30657_7_gram4_checked

def box30657_7 : CoherenceTree 12 := .box box30657_7_gram0

theorem box30657_7_checked : box30657_7.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30657_7_gram0)
    box30657_7_start_eq box30657_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
