module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11412_12_start : Option (Grid 12) := box11412_12_startRows.map Grid.ofRows
private theorem box11412_12_start_eq : (some (angleStart row11412Pattern row11412Cuts (208221114021707, 208590549928640))) = box11412_12_start := by decide +kernel

private def box11412_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_start.bind (run row11412Orientation.signs 28 0x537665325376b263b3726532537665325376327676326532537632766573b26363727632653261302130b4a95376327672637653b3726372))).map Grid.toRows)
private def box11412_12_gram0_run0 : Option (Grid 12) := box11412_12_gram0_run0Rows.map Grid.ofRows
private theorem box11412_12_gram0_run0_eq : (box11412_12_start.bind (run row11412Orientation.signs 28 0x537665325376b263b3726532537665325376327676326532537632766573b26363727632653261302130b4a95376327672637653b3726372)) = box11412_12_gram0_run0 := by decide +kernel

private theorem box11412_12_gram0_run : box11412_12_start.bind (run row11412Orientation.signs 28 0x537665325376b263b3726532537665325376327676326532537632766573b26363727632653261302130b4a95376327672637653b3726372) = box11412_12_gram0_run0 :=
  box11412_12_gram0_run0_eq

private def box11412_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram0_run0 0 0 6 10 (131691777599533) false).map Grid.toRows)
private def box11412_12_gram0_left : Option (Grid 12) := box11412_12_gram0_leftRows.map Grid.ofRows
private theorem box11412_12_gram0_left_eq : splitChild? row11412Orientation.signs box11412_12_gram0_run0 0 0 6 10 (131691777599533) false = box11412_12_gram0_left := by decide +kernel

private def box11412_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram0_run0 0 0 6 10 (131691777599533) true).map Grid.toRows)
private def box11412_12_gram0_right : Option (Grid 12) := box11412_12_gram0_rightRows.map Grid.ofRows
private theorem box11412_12_gram0_right_eq : splitChild? row11412Orientation.signs box11412_12_gram0_run0 0 0 6 10 (131691777599533) true = box11412_12_gram0_right := by decide +kernel

private def box11412_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram0_left.bind (run row11412Orientation.signs 2 0xa375a365))).map Grid.toRows)
private def box11412_12_gram1_run0 : Option (Grid 12) := box11412_12_gram1_run0Rows.map Grid.ofRows
private theorem box11412_12_gram1_run0_eq : (box11412_12_gram0_left.bind (run row11412Orientation.signs 2 0xa375a365)) = box11412_12_gram1_run0 := by decide +kernel

private theorem box11412_12_gram1_run : box11412_12_gram0_left.bind (run row11412Orientation.signs 2 0xa375a365) = box11412_12_gram1_run0 :=
  box11412_12_gram1_run0_eq

private def box11412_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram1_run0 0 0 6 10 (93242391434980) false).map Grid.toRows)
private def box11412_12_gram1_left : Option (Grid 12) := box11412_12_gram1_leftRows.map Grid.ofRows
private theorem box11412_12_gram1_left_eq : splitChild? row11412Orientation.signs box11412_12_gram1_run0 0 0 6 10 (93242391434980) false = box11412_12_gram1_left := by decide +kernel

private def box11412_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram1_run0 0 0 6 10 (93242391434980) true).map Grid.toRows)
private def box11412_12_gram1_right : Option (Grid 12) := box11412_12_gram1_rightRows.map Grid.ofRows
private theorem box11412_12_gram1_right_eq : splitChild? row11412Orientation.signs box11412_12_gram1_run0 0 0 6 10 (93242391434980) true = box11412_12_gram1_right := by decide +kernel

private def box11412_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram1_left.bind (run row11412Orientation.signs 3 0x63a5a67565a3))).map Grid.toRows)
private def box11412_12_gram2_run0 : Option (Grid 12) := box11412_12_gram2_run0Rows.map Grid.ofRows
private theorem box11412_12_gram2_run0_eq : (box11412_12_gram1_left.bind (run row11412Orientation.signs 3 0x63a5a67565a3)) = box11412_12_gram2_run0 := by decide +kernel

private theorem box11412_12_gram2_run : box11412_12_gram1_left.bind (run row11412Orientation.signs 3 0x63a5a67565a3) = box11412_12_gram2_run0 :=
  box11412_12_gram2_run0_eq

def box11412_12_gram2 : Tree 12 := .close 3 0x63a5a67565a3
private theorem box11412_12_gram2_checked : box11412_12_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_12_gram2_run (by decide +kernel)

private def box11412_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram1_right.bind (run row11412Orientation.signs 32 0xb17676a56175b1a4b15465a3a1835183b573816376536532b1326132213063a885a7b3765376b276327676a5a36587a365a38753a65361727632653263a85376327676a5a36565a3b1737632653263a8b3765376327676a5a36565a363a8a365))).map Grid.toRows)
private def box11412_12_gram3_run0 : Option (Grid 12) := box11412_12_gram3_run0Rows.map Grid.ofRows
private theorem box11412_12_gram3_run0_eq : (box11412_12_gram1_right.bind (run row11412Orientation.signs 32 0xb17676a56175b1a4b15465a3a1835183b573816376536532b1326132213063a885a7b3765376b276327676a5a36587a365a38753a65361727632653263a85376327676a5a36565a3b1737632653263a8b3765376327676a5a36565a363a8a365)) = box11412_12_gram3_run0 := by decide +kernel

private def box11412_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram3_run0.bind (run row11412Orientation.signs 16 0xb17676a56175b1a4b15465a3a1835183b573816376536532b1326132213063a8))).map Grid.toRows)
private def box11412_12_gram3_run32 : Option (Grid 12) := box11412_12_gram3_run32Rows.map Grid.ofRows
private theorem box11412_12_gram3_run32_eq : (box11412_12_gram3_run0.bind (run row11412Orientation.signs 16 0xb17676a56175b1a4b15465a3a1835183b573816376536532b1326132213063a8)) = box11412_12_gram3_run32 := by decide +kernel

private theorem box11412_12_gram3_run : box11412_12_gram1_right.bind (run row11412Orientation.signs 48 0xb17676a56175b1a4b15465a3a1835183b573816376536532b1326132213063a885a7b3765376b276327676a5a36587a365a38753a65361727632653263a85376327676a5a36565a3b1737632653263a8b3765376327676a5a36565a363a8a365) = box11412_12_gram3_run32 :=
  run_from_eq row11412Orientation.signs 32 16 0xb17676a56175b1a4b15465a3a1835183b573816376536532b1326132213063a885a7b3765376b276327676a5a36587a365a38753a65361727632653263a85376327676a5a36565a3b1737632653263a8b3765376327676a5a36565a363a8a365 box11412_12_gram3_run0_eq (box11412_12_gram3_run32_eq)

def box11412_12_gram3 : Tree 12 := .close 48 0xb17676a56175b1a4b15465a3a1835183b573816376536532b1326132213063a885a7b3765376b276327676a5a36587a365a38753a65361727632653263a85376327676a5a36565a3b1737632653263a8b3765376327676a5a36565a363a8a365
private theorem box11412_12_gram3_checked : box11412_12_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11412_12_gram3_run (by decide +kernel)

def box11412_12_gram1 : Tree 12 := .split 2 0xa375a365 6 10 (93242391434980) box11412_12_gram2 box11412_12_gram3
private theorem box11412_12_gram1_checked : box11412_12_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_12_gram1_run box11412_12_gram1_left_eq box11412_12_gram1_right_eq box11412_12_gram2_checked box11412_12_gram3_checked

private def box11412_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram0_right.bind (run row11412Orientation.signs 4 0x64b9a37596baa376))).map Grid.toRows)
private def box11412_12_gram4_run0 : Option (Grid 12) := box11412_12_gram4_run0Rows.map Grid.ofRows
private theorem box11412_12_gram4_run0_eq : (box11412_12_gram0_right.bind (run row11412Orientation.signs 4 0x64b9a37596baa376)) = box11412_12_gram4_run0 := by decide +kernel

private theorem box11412_12_gram4_run : box11412_12_gram0_right.bind (run row11412Orientation.signs 4 0x64b9a37596baa376) = box11412_12_gram4_run0 :=
  box11412_12_gram4_run0_eq

private def box11412_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram4_run0 0 0 6 10 (170141163764086) false).map Grid.toRows)
private def box11412_12_gram4_left : Option (Grid 12) := box11412_12_gram4_leftRows.map Grid.ofRows
private theorem box11412_12_gram4_left_eq : splitChild? row11412Orientation.signs box11412_12_gram4_run0 0 0 6 10 (170141163764086) false = box11412_12_gram4_left := by decide +kernel

private def box11412_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram4_run0 0 0 6 10 (170141163764086) true).map Grid.toRows)
private def box11412_12_gram4_right : Option (Grid 12) := box11412_12_gram4_rightRows.map Grid.ofRows
private theorem box11412_12_gram4_right_eq : splitChild? row11412Orientation.signs box11412_12_gram4_run0 0 0 6 10 (170141163764086) true = box11412_12_gram4_right := by decide +kernel

private def box11412_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram4_left.bind (run row11412Orientation.signs 6 0xb1736172b3766573726363a8))).map Grid.toRows)
private def box11412_12_gram5_run0 : Option (Grid 12) := box11412_12_gram5_run0Rows.map Grid.ofRows
private theorem box11412_12_gram5_run0_eq : (box11412_12_gram4_left.bind (run row11412Orientation.signs 6 0xb1736172b3766573726363a8)) = box11412_12_gram5_run0 := by decide +kernel

private theorem box11412_12_gram5_run : box11412_12_gram4_left.bind (run row11412Orientation.signs 6 0xb1736172b3766573726363a8) = box11412_12_gram5_run0 :=
  box11412_12_gram5_run0_eq

private def box11412_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram5_run0 0 0 6 7 (48262354765686) false).map Grid.toRows)
private def box11412_12_gram5_left : Option (Grid 12) := box11412_12_gram5_leftRows.map Grid.ofRows
private theorem box11412_12_gram5_left_eq : splitChild? row11412Orientation.signs box11412_12_gram5_run0 0 0 6 7 (48262354765686) false = box11412_12_gram5_left := by decide +kernel

private def box11412_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram5_run0 0 0 6 7 (48262354765686) true).map Grid.toRows)
private def box11412_12_gram5_right : Option (Grid 12) := box11412_12_gram5_rightRows.map Grid.ofRows
private theorem box11412_12_gram5_right_eq : splitChild? row11412Orientation.signs box11412_12_gram5_run0 0 0 6 7 (48262354765686) true = box11412_12_gram5_right := by decide +kernel

private def box11412_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram5_left.bind (run row11412Orientation.signs 21 0x70836452a37587a35376a375b573875342536532b5765376a1636532b132613260322130b376b2763276))).map Grid.toRows)
private def box11412_12_gram6_run0 : Option (Grid 12) := box11412_12_gram6_run0Rows.map Grid.ofRows
private theorem box11412_12_gram6_run0_eq : (box11412_12_gram5_left.bind (run row11412Orientation.signs 21 0x70836452a37587a35376a375b573875342536532b5765376a1636532b132613260322130b376b2763276)) = box11412_12_gram6_run0 := by decide +kernel

private theorem box11412_12_gram6_run : box11412_12_gram5_left.bind (run row11412Orientation.signs 21 0x70836452a37587a35376a375b573875342536532b5765376a1636532b132613260322130b376b2763276) = box11412_12_gram6_run0 :=
  box11412_12_gram6_run0_eq

private def box11412_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram6_run0 0 0 6 10 (150916470681809) false).map Grid.toRows)
private def box11412_12_gram6_left : Option (Grid 12) := box11412_12_gram6_leftRows.map Grid.ofRows
private theorem box11412_12_gram6_left_eq : splitChild? row11412Orientation.signs box11412_12_gram6_run0 0 0 6 10 (150916470681809) false = box11412_12_gram6_left := by decide +kernel

private def box11412_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_12_gram6_run0 0 0 6 10 (150916470681809) true).map Grid.toRows)
private def box11412_12_gram6_right : Option (Grid 12) := box11412_12_gram6_rightRows.map Grid.ofRows
private theorem box11412_12_gram6_right_eq : splitChild? row11412Orientation.signs box11412_12_gram6_run0 0 0 6 10 (150916470681809) true = box11412_12_gram6_right := by decide +kernel

private def box11412_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram6_left.bind (run row11412Orientation.signs 32 0x5064605450834063645350626532643243614251324164314231403164a04310619840a642767465436591a421b37463b263a071b32164a091ba64b960a8a1b4b1a45183a083a073b1327032b4a1403185a6b37643765176a1b4b154a1835183657372638163613263a885a6))).map Grid.toRows)
private def box11412_12_gram7_run0 : Option (Grid 12) := box11412_12_gram7_run0Rows.map Grid.ofRows
private theorem box11412_12_gram7_run0_eq : (box11412_12_gram6_left.bind (run row11412Orientation.signs 32 0x5064605450834063645350626532643243614251324164314231403164a04310619840a642767465436591a421b37463b263a071b32164a091ba64b960a8a1b4b1a45183a083a073b1327032b4a1403185a6b37643765176a1b4b154a1835183657372638163613263a885a6)) = box11412_12_gram7_run0 := by decide +kernel

private def box11412_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram7_run0.bind (run row11412Orientation.signs 22 0x5064605450834063645350626532643243614251324164314231403164a04310619840a642767465436591a4))).map Grid.toRows)
private def box11412_12_gram7_run32 : Option (Grid 12) := box11412_12_gram7_run32Rows.map Grid.ofRows
private theorem box11412_12_gram7_run32_eq : (box11412_12_gram7_run0.bind (run row11412Orientation.signs 22 0x5064605450834063645350626532643243614251324164314231403164a04310619840a642767465436591a4)) = box11412_12_gram7_run32 := by decide +kernel

private theorem box11412_12_gram7_run : box11412_12_gram6_left.bind (run row11412Orientation.signs 54 0x5064605450834063645350626532643243614251324164314231403164a04310619840a642767465436591a421b37463b263a071b32164a091ba64b960a8a1b4b1a45183a083a073b1327032b4a1403185a6b37643765176a1b4b154a1835183657372638163613263a885a6) = box11412_12_gram7_run32 :=
  run_from_eq row11412Orientation.signs 32 22 0x5064605450834063645350626532643243614251324164314231403164a04310619840a642767465436591a421b37463b263a071b32164a091ba64b960a8a1b4b1a45183a083a073b1327032b4a1403185a6b37643765176a1b4b154a1835183657372638163613263a885a6 box11412_12_gram7_run0_eq (box11412_12_gram7_run32_eq)

def box11412_12_gram7 : Tree 12 := .close 54 0x5064605450834063645350626532643243614251324164314231403164a04310619840a642767465436591a421b37463b263a071b32164a091ba64b960a8a1b4b1a45183a083a073b1327032b4a1403185a6b37643765176a1b4b154a1835183657372638163613263a885a6
private theorem box11412_12_gram7_checked : box11412_12_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box11412_12_gram7_run (by decide +kernel)

private def box11412_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram6_right.bind (run row11412Orientation.signs 32 0x6431643061306320432060a8407674654365a064a0734263706364b1b4a143614031431064b960a86198407674654365a1b4b1a491a474638172a062b13264b1b4a14031b321613091ba64b960a8a1b4b1a4a07380734352b1327032b4a1a271b37687a5a275a1b4b154a1835183657372638172613263a885a682a6))).map Grid.toRows)
private def box11412_12_gram8_run0 : Option (Grid 12) := box11412_12_gram8_run0Rows.map Grid.ofRows
private theorem box11412_12_gram8_run0_eq : (box11412_12_gram6_right.bind (run row11412Orientation.signs 32 0x6431643061306320432060a8407674654365a064a0734263706364b1b4a143614031431064b960a86198407674654365a1b4b1a491a474638172a062b13264b1b4a14031b321613091ba64b960a8a1b4b1a4a07380734352b1327032b4a1a271b37687a5a275a1b4b154a1835183657372638172613263a885a682a6)) = box11412_12_gram8_run0 := by decide +kernel

private def box11412_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram8_run0.bind (run row11412Orientation.signs 30 0x6431643061306320432060a8407674654365a064a0734263706364b1b4a143614031431064b960a86198407674654365a1b4b1a491a474638172a062))).map Grid.toRows)
private def box11412_12_gram8_run32 : Option (Grid 12) := box11412_12_gram8_run32Rows.map Grid.ofRows
private theorem box11412_12_gram8_run32_eq : (box11412_12_gram8_run0.bind (run row11412Orientation.signs 30 0x6431643061306320432060a8407674654365a064a0734263706364b1b4a143614031431064b960a86198407674654365a1b4b1a491a474638172a062)) = box11412_12_gram8_run32 := by decide +kernel

private theorem box11412_12_gram8_run : box11412_12_gram6_right.bind (run row11412Orientation.signs 62 0x6431643061306320432060a8407674654365a064a0734263706364b1b4a143614031431064b960a86198407674654365a1b4b1a491a474638172a062b13264b1b4a14031b321613091ba64b960a8a1b4b1a4a07380734352b1327032b4a1a271b37687a5a275a1b4b154a1835183657372638172613263a885a682a6) = box11412_12_gram8_run32 :=
  run_from_eq row11412Orientation.signs 32 30 0x6431643061306320432060a8407674654365a064a0734263706364b1b4a143614031431064b960a86198407674654365a1b4b1a491a474638172a062b13264b1b4a14031b321613091ba64b960a8a1b4b1a4a07380734352b1327032b4a1a271b37687a5a275a1b4b154a1835183657372638172613263a885a682a6 box11412_12_gram8_run0_eq (box11412_12_gram8_run32_eq)

def box11412_12_gram8 : Tree 12 := .close 62 0x6431643061306320432060a8407674654365a064a0734263706364b1b4a143614031431064b960a86198407674654365a1b4b1a491a474638172a062b13264b1b4a14031b321613091ba64b960a8a1b4b1a4a07380734352b1327032b4a1a271b37687a5a275a1b4b154a1835183657372638172613263a885a682a6
private theorem box11412_12_gram8_checked : box11412_12_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box11412_12_gram8_run (by decide +kernel)

def box11412_12_gram6 : Tree 12 := .split 21 0x70836452a37587a35376a375b573875342536532b5765376a1636532b132613260322130b376b2763276 6 10 (150916470681809) box11412_12_gram7 box11412_12_gram8
private theorem box11412_12_gram6_checked : box11412_12_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11412_12_gram6_run box11412_12_gram6_left_eq box11412_12_gram6_right_eq box11412_12_gram7_checked box11412_12_gram8_checked

private def box11412_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram5_right.bind (run row11412Orientation.signs 21 0xb1545183b563b37263728172876287326532b132213085a682a6b3765376b27682763276a675a2756573))).map Grid.toRows)
private def box11412_12_gram9_run0 : Option (Grid 12) := box11412_12_gram9_run0Rows.map Grid.ofRows
private theorem box11412_12_gram9_run0_eq : (box11412_12_gram5_right.bind (run row11412Orientation.signs 21 0xb1545183b563b37263728172876287326532b132213085a682a6b3765376b27682763276a675a2756573)) = box11412_12_gram9_run0 := by decide +kernel

private theorem box11412_12_gram9_run : box11412_12_gram5_right.bind (run row11412Orientation.signs 21 0xb1545183b563b37263728172876287326532b132213085a682a6b3765376b27682763276a675a2756573) = box11412_12_gram9_run0 :=
  box11412_12_gram9_run0_eq

def box11412_12_gram9 : Tree 12 := .close 21 0xb1545183b563b37263728172876287326532b132213085a682a6b3765376b27682763276a675a2756573
private theorem box11412_12_gram9_checked : box11412_12_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11412_12_gram9_run (by decide +kernel)

def box11412_12_gram5 : Tree 12 := .split 6 0xb1736172b3766573726363a8 6 7 (48262354765686) box11412_12_gram6 box11412_12_gram9
private theorem box11412_12_gram5_checked : box11412_12_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11412_12_gram5_run box11412_12_gram5_left_eq box11412_12_gram5_right_eq box11412_12_gram6_checked box11412_12_gram9_checked

private def box11412_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_12_gram4_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_12_gram10_run0 : Option (Grid 12) := box11412_12_gram10_run0Rows.map Grid.ofRows
private theorem box11412_12_gram10_run0_eq : (box11412_12_gram4_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_12_gram10_run0 := by decide +kernel

private theorem box11412_12_gram10_run : box11412_12_gram4_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_12_gram10_run0 :=
  box11412_12_gram10_run0_eq

def box11412_12_gram10 : Tree 12 := .close 1 0xa076
private theorem box11412_12_gram10_checked : box11412_12_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box11412_12_gram10_run (by decide +kernel)

def box11412_12_gram4 : Tree 12 := .split 4 0x64b9a37596baa376 6 10 (170141163764086) box11412_12_gram5 box11412_12_gram10
private theorem box11412_12_gram4_checked : box11412_12_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_12_gram4_run box11412_12_gram4_left_eq box11412_12_gram4_right_eq box11412_12_gram5_checked box11412_12_gram10_checked

def box11412_12_gram0 : Tree 12 := .split 28 0x537665325376b263b3726532537665325376327676326532537632766573b26363727632653261302130b4a95376327672637653b3726372 6 10 (131691777599533) box11412_12_gram1 box11412_12_gram4
private theorem box11412_12_gram0_checked : box11412_12_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_12_start = true :=
  Tree.checkToFrom_split_eq box11412_12_gram0_run box11412_12_gram0_left_eq box11412_12_gram0_right_eq box11412_12_gram1_checked box11412_12_gram4_checked

def box11412_12 : CoherenceTree 12 := .box box11412_12_gram0

theorem box11412_12_checked : box11412_12.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11412_12_gram0)
    box11412_12_start_eq box11412_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
