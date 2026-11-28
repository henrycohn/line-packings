module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05.Bounds

/-! # Gram checks for row 30654 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram0_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_5_gram52_run0 : Option (Grid 12) := box30654_5_gram52_run0Rows.map Grid.ofRows
private theorem box30654_5_gram52_run0_eq : (box30654_5_gram0_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_5_gram52_run0 := by decide +kernel

private theorem box30654_5_gram52_run : box30654_5_gram0_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_5_gram52_run0 :=
  box30654_5_gram52_run0_eq

private def box30654_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram52_run0 0 0 6 8 (-81667850810513) false).map Grid.toRows)
private def box30654_5_gram52_left : Option (Grid 12) := box30654_5_gram52_leftRows.map Grid.ofRows
private theorem box30654_5_gram52_left_eq : splitChild? row30654Orientation.signs box30654_5_gram52_run0 0 0 6 8 (-81667850810513) false = box30654_5_gram52_left := by decide +kernel

private def box30654_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram52_run0 0 0 6 8 (-81667850810513) true).map Grid.toRows)
private def box30654_5_gram52_right : Option (Grid 12) := box30654_5_gram52_rightRows.map Grid.ofRows
private theorem box30654_5_gram52_right_eq : splitChild? row30654Orientation.signs box30654_5_gram52_run0 0 0 6 8 (-81667850810513) true = box30654_5_gram52_right := by decide +kernel

private def box30654_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram52_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_5_gram53_run0 : Option (Grid 12) := box30654_5_gram53_run0Rows.map Grid.ofRows
private theorem box30654_5_gram53_run0_eq : (box30654_5_gram52_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_5_gram53_run0 := by decide +kernel

private theorem box30654_5_gram53_run : box30654_5_gram52_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_5_gram53_run0 :=
  box30654_5_gram53_run0_eq

private def box30654_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram53_run0 0 0 6 7 (147851455560391) false).map Grid.toRows)
private def box30654_5_gram53_left : Option (Grid 12) := box30654_5_gram53_leftRows.map Grid.ofRows
private theorem box30654_5_gram53_left_eq : splitChild? row30654Orientation.signs box30654_5_gram53_run0 0 0 6 7 (147851455560391) false = box30654_5_gram53_left := by decide +kernel

private def box30654_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram53_run0 0 0 6 7 (147851455560391) true).map Grid.toRows)
private def box30654_5_gram53_right : Option (Grid 12) := box30654_5_gram53_rightRows.map Grid.ofRows
private theorem box30654_5_gram53_right_eq : splitChild? row30654Orientation.signs box30654_5_gram53_run0 0 0 6 7 (147851455560391) true = box30654_5_gram53_right := by decide +kernel

private def box30654_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram53_left.bind (run row30654Orientation.signs 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b963a896b764b742b796a764a742a7438797b68476b27676a4a7649764a264ba72ba4264b742b796a7b27676a49764a264a4b964b742b796a764a7a7649764ba72b27676a4a264ba4264b742b796a786a764a742a7b476b27676a4a764a26464b7b4a6ba4264b7b276))).map Grid.toRows)
private def box30654_5_gram54_run0 : Option (Grid 12) := box30654_5_gram54_run0Rows.map Grid.ofRows
private theorem box30654_5_gram54_run0_eq : (box30654_5_gram53_left.bind (run row30654Orientation.signs 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b963a896b764b742b796a764a742a7438797b68476b27676a4a7649764a264ba72ba4264b742b796a7b27676a49764a264a4b964b742b796a764a7a7649764ba72b27676a4a264ba4264b742b796a786a764a742a7b476b27676a4a764a26464b7b4a6ba4264b7b276)) = box30654_5_gram54_run0 := by decide +kernel

private def box30654_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram54_run0.bind (run row30654Orientation.signs 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b963a896b764b742b796a764a742a7438797b68476b27676a4a7649764a264ba72ba4264b742b796a7))).map Grid.toRows)
private def box30654_5_gram54_run32 : Option (Grid 12) := box30654_5_gram54_run32Rows.map Grid.ofRows
private theorem box30654_5_gram54_run32_eq : (box30654_5_gram54_run0.bind (run row30654Orientation.signs 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b963a896b764b742b796a764a742a7438797b68476b27676a4a7649764a264ba72ba4264b742b796a7)) = box30654_5_gram54_run32 := by decide +kernel

private def box30654_5_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram54_run32.bind (run row30654Orientation.signs 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b7))).map Grid.toRows)
private def box30654_5_gram54_run64 : Option (Grid 12) := box30654_5_gram54_run64Rows.map Grid.ofRows
private theorem box30654_5_gram54_run64_eq : (box30654_5_gram54_run32.bind (run row30654Orientation.signs 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b7)) = box30654_5_gram54_run64 := by decide +kernel

private def box30654_5_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram54_run64.bind (run row30654Orientation.signs 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a8))).map Grid.toRows)
private def box30654_5_gram54_run96 : Option (Grid 12) := box30654_5_gram54_run96Rows.map Grid.ofRows
private theorem box30654_5_gram54_run96_eq : (box30654_5_gram54_run64.bind (run row30654Orientation.signs 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a8)) = box30654_5_gram54_run96 := by decide +kernel

private theorem box30654_5_gram54_run : box30654_5_gram53_left.bind (run row30654Orientation.signs 128 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b963a896b764b742b796a764a742a7438797b68476b27676a4a7649764a264ba72ba4264b742b796a7b27676a49764a264a4b964b742b796a764a7a7649764ba72b27676a4a264ba4264b742b796a786a764a742a7b476b27676a4a764a26464b7b4a6ba4264b7b276) = box30654_5_gram54_run96 :=
  run_from_eq row30654Orientation.signs 32 96 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b963a896b764b742b796a764a742a7438797b68476b27676a4a7649764a264ba72ba4264b742b796a7b27676a49764a264a4b964b742b796a764a7a7649764ba72b27676a4a264ba4264b742b796a786a764a742a7b476b27676a4a764a26464b7b4a6ba4264b7b276 box30654_5_gram54_run0_eq (run_from_eq row30654Orientation.signs 32 64 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b963a896b764b742b796a764a742a7438797b68476b27676a4a7649764a264ba72ba4264b742b796a7 box30654_5_gram54_run32_eq (run_from_eq row30654Orientation.signs 32 32 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b7 box30654_5_gram54_run64_eq (box30654_5_gram54_run96_eq)))

private def box30654_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram54_run96 0 0 6 8 (-104410261277400) false).map Grid.toRows)
private def box30654_5_gram54_left : Option (Grid 12) := box30654_5_gram54_leftRows.map Grid.ofRows
private theorem box30654_5_gram54_left_eq : splitChild? row30654Orientation.signs box30654_5_gram54_run96 0 0 6 8 (-104410261277400) false = box30654_5_gram54_left := by decide +kernel

private def box30654_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram54_run96 0 0 6 8 (-104410261277400) true).map Grid.toRows)
private def box30654_5_gram54_right : Option (Grid 12) := box30654_5_gram54_rightRows.map Grid.ofRows
private theorem box30654_5_gram54_right_eq : splitChild? row30654Orientation.signs box30654_5_gram54_run96 0 0 6 8 (-104410261277400) true = box30654_5_gram54_right := by decide +kernel

private def box30654_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram54_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_5_gram55_run0 : Option (Grid 12) := box30654_5_gram55_run0Rows.map Grid.ofRows
private theorem box30654_5_gram55_run0_eq : (box30654_5_gram54_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_5_gram55_run0 := by decide +kernel

private theorem box30654_5_gram55_run : box30654_5_gram54_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_5_gram55_run0 :=
  box30654_5_gram55_run0_eq

def box30654_5_gram55 : Tree 12 := .close 1 0x8076
private theorem box30654_5_gram55_checked : box30654_5_gram55.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram55_run (by decide +kernel)

private def box30654_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram54_right.bind (run row30654Orientation.signs 32 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b5917576a4b194a764976432647154b143ba72ba4221303120a4b9b3a996b764b742b796a764a742a7438797b6b5a695a6b4a654a6758673868476b276917576a4a7649764a26432647154ba72ba42a4b963a853a896b764b742b796a764a742a7438797b695a6b4a654a6a586758673868476b27676a4a7649764a364a264ba72ba42))).map Grid.toRows)
private def box30654_5_gram56_run0 : Option (Grid 12) := box30654_5_gram56_run0Rows.map Grid.ofRows
private theorem box30654_5_gram56_run0_eq : (box30654_5_gram54_right.bind (run row30654Orientation.signs 32 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b5917576a4b194a764976432647154b143ba72ba4221303120a4b9b3a996b764b742b796a764a742a7438797b6b5a695a6b4a654a6758673868476b276917576a4a7649764a26432647154ba72ba42a4b963a853a896b764b742b796a764a742a7438797b695a6b4a654a6a586758673868476b27676a4a7649764a364a264ba72ba42)) = box30654_5_gram56_run0 := by decide +kernel

private def box30654_5_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram56_run0.bind (run row30654Orientation.signs 32 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b5917576a4b194a764976432647154b143ba72ba4221303120a4b9b3a996b764b742b796a764a742a7438797b6b5a695a6b4a654a6758673868476b276917576a4a764))).map Grid.toRows)
private def box30654_5_gram56_run32 : Option (Grid 12) := box30654_5_gram56_run32Rows.map Grid.ofRows
private theorem box30654_5_gram56_run32_eq : (box30654_5_gram56_run0.bind (run row30654Orientation.signs 32 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b5917576a4b194a764976432647154b143ba72ba4221303120a4b9b3a996b764b742b796a764a742a7438797b6b5a695a6b4a654a6758673868476b276917576a4a764)) = box30654_5_gram56_run32 := by decide +kernel

private def box30654_5_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram56_run32.bind (run row30654Orientation.signs 32 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b59175))).map Grid.toRows)
private def box30654_5_gram56_run64 : Option (Grid 12) := box30654_5_gram56_run64Rows.map Grid.ofRows
private theorem box30654_5_gram56_run64_eq : (box30654_5_gram56_run32.bind (run row30654Orientation.signs 32 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b59175)) = box30654_5_gram56_run64 := by decide +kernel

private def box30654_5_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram56_run64.bind (run row30654Orientation.signs 13 0x81656194817491a271a2a1929142213042b792a792b6b27631b5))).map Grid.toRows)
private def box30654_5_gram56_run96 : Option (Grid 12) := box30654_5_gram56_run96Rows.map Grid.ofRows
private theorem box30654_5_gram56_run96_eq : (box30654_5_gram56_run64.bind (run row30654Orientation.signs 13 0x81656194817491a271a2a1929142213042b792a792b6b27631b5)) = box30654_5_gram56_run96 := by decide +kernel

private theorem box30654_5_gram56_run : box30654_5_gram54_right.bind (run row30654Orientation.signs 109 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b5917576a4b194a764976432647154b143ba72ba4221303120a4b9b3a996b764b742b796a764a742a7438797b6b5a695a6b4a654a6758673868476b276917576a4a7649764a26432647154ba72ba42a4b963a853a896b764b742b796a764a742a7438797b695a6b4a654a6a586758673868476b27676a4a7649764a364a264ba72ba42) = box30654_5_gram56_run96 :=
  run_from_eq row30654Orientation.signs 32 77 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b5917576a4b194a764976432647154b143ba72ba4221303120a4b9b3a996b764b742b796a764a742a7438797b6b5a695a6b4a654a6758673868476b276917576a4a7649764a26432647154ba72ba42a4b963a853a896b764b742b796a764a742a7438797b695a6b4a654a6a586758673868476b27676a4a7649764a364a264ba72ba42 box30654_5_gram56_run0_eq (run_from_eq row30654Orientation.signs 32 45 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b5917576a4b194a764976432647154b143ba72ba4221303120a4b9b3a996b764b742b796a764a742a7438797b6b5a695a6b4a654a6758673868476b276917576a4a764 box30654_5_gram56_run32_eq (run_from_eq row30654Orientation.signs 32 13 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b59175 box30654_5_gram56_run64_eq (box30654_5_gram56_run96_eq)))

def box30654_5_gram56 : Tree 12 := .close 109 0x81656194817491a271a2a1929142213042b792a792b6b27631b5a1759175a16576a4b194a7649764a26432647154b14361433120a4b9b3a996b764b742b796a764a7438797b6b5a695a6b4a654a6758673868476b27631b5917576a4b194a764976432647154b143ba72ba4221303120a4b9b3a996b764b742b796a764a742a7438797b6b5a695a6b4a654a6758673868476b276917576a4a7649764a26432647154ba72ba42a4b963a853a896b764b742b796a764a742a7438797b695a6b4a654a6a586758673868476b27676a4a7649764a364a264ba72ba42
private theorem box30654_5_gram56_checked : box30654_5_gram56.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram56_run (by decide +kernel)

def box30654_5_gram54 : Tree 12 := .split 128 0xa4b963a896b764b742b796a764a797b6b27676a48674a7649764a264ba72a4b996b764b742b796a764a797b6b4a6b27676a4a7649764a2648463ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b963a896b764b742b796a764a742a797b6b27676a4a7649764a364a264ba72a4b963a896b764b742b796a764a742a7438797b68476b27676a4a7649764a264ba72ba4264b742b796a7b27676a49764a264a4b964b742b796a764a7a7649764ba72b27676a4a264ba4264b742b796a786a764a742a7b476b27676a4a764a26464b7b4a6ba4264b7b276 6 8 (-104410261277400) box30654_5_gram55 box30654_5_gram56
private theorem box30654_5_gram54_checked : box30654_5_gram54.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram54_run box30654_5_gram54_left_eq box30654_5_gram54_right_eq box30654_5_gram55_checked box30654_5_gram56_checked

private def box30654_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram53_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_5_gram57_run0 : Option (Grid 12) := box30654_5_gram57_run0Rows.map Grid.ofRows
private theorem box30654_5_gram57_run0_eq : (box30654_5_gram53_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_5_gram57_run0 := by decide +kernel

private theorem box30654_5_gram57_run : box30654_5_gram53_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_5_gram57_run0 :=
  box30654_5_gram57_run0_eq

def box30654_5_gram57 : Tree 12 := .close 1 0x8076
private theorem box30654_5_gram57_checked : box30654_5_gram57.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram57_run (by decide +kernel)

def box30654_5_gram53 : Tree 12 := .split 1 0x63b8 6 7 (147851455560391) box30654_5_gram54 box30654_5_gram57
private theorem box30654_5_gram53_checked : box30654_5_gram53.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram52_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram53_run box30654_5_gram53_left_eq box30654_5_gram53_right_eq box30654_5_gram54_checked box30654_5_gram57_checked

private def box30654_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram52_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586))).map Grid.toRows)
private def box30654_5_gram58_run0 : Option (Grid 12) := box30654_5_gram58_run0Rows.map Grid.ofRows
private theorem box30654_5_gram58_run0_eq : (box30654_5_gram52_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586)) = box30654_5_gram58_run0 := by decide +kernel

private theorem box30654_5_gram58_run : box30654_5_gram52_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586) = box30654_5_gram58_run0 :=
  box30654_5_gram58_run0_eq

private def box30654_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram58_run0 0 0 6 7 (159249262494504) false).map Grid.toRows)
private def box30654_5_gram58_left : Option (Grid 12) := box30654_5_gram58_leftRows.map Grid.ofRows
private theorem box30654_5_gram58_left_eq : splitChild? row30654Orientation.signs box30654_5_gram58_run0 0 0 6 7 (159249262494504) false = box30654_5_gram58_left := by decide +kernel

private def box30654_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram58_run0 0 0 6 7 (159249262494504) true).map Grid.toRows)
private def box30654_5_gram58_right : Option (Grid 12) := box30654_5_gram58_rightRows.map Grid.ofRows
private theorem box30654_5_gram58_right_eq : splitChild? row30654Orientation.signs box30654_5_gram58_run0 0 0 6 7 (159249262494504) true = box30654_5_gram58_right := by decide +kernel

private def box30654_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram58_left.bind (run row30654Orientation.signs 12 0x64b764a7b27676a4a76464b776a464b776a464b7b4a664b7))).map Grid.toRows)
private def box30654_5_gram59_run0 : Option (Grid 12) := box30654_5_gram59_run0Rows.map Grid.ofRows
private theorem box30654_5_gram59_run0_eq : (box30654_5_gram58_left.bind (run row30654Orientation.signs 12 0x64b764a7b27676a4a76464b776a464b776a464b7b4a664b7)) = box30654_5_gram59_run0 := by decide +kernel

private theorem box30654_5_gram59_run : box30654_5_gram58_left.bind (run row30654Orientation.signs 12 0x64b764a7b27676a4a76464b776a464b776a464b7b4a664b7) = box30654_5_gram59_run0 :=
  box30654_5_gram59_run0_eq

private def box30654_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram59_run0 0 0 6 8 (-50325702524100) false).map Grid.toRows)
private def box30654_5_gram59_left : Option (Grid 12) := box30654_5_gram59_leftRows.map Grid.ofRows
private theorem box30654_5_gram59_left_eq : splitChild? row30654Orientation.signs box30654_5_gram59_run0 0 0 6 8 (-50325702524100) false = box30654_5_gram59_left := by decide +kernel

private def box30654_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram59_run0 0 0 6 8 (-50325702524100) true).map Grid.toRows)
private def box30654_5_gram59_right : Option (Grid 12) := box30654_5_gram59_rightRows.map Grid.ofRows
private theorem box30654_5_gram59_right_eq : splitChild? row30654Orientation.signs box30654_5_gram59_run0 0 0 6 8 (-50325702524100) true = box30654_5_gram59_right := by decide +kernel

private def box30654_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram59_left.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b7b27676a4a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72ba42a4b964b742b796a764a742a797b6b4a6b27676a4a7649764a264ba72ba42a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72ba4263b864b742b796a764a742a7b4a6b27676a4a764a264ba42))).map Grid.toRows)
private def box30654_5_gram60_run0 : Option (Grid 12) := box30654_5_gram60_run0Rows.map Grid.ofRows
private theorem box30654_5_gram60_run0_eq : (box30654_5_gram59_left.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b7b27676a4a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72ba42a4b964b742b796a764a742a797b6b4a6b27676a4a7649764a264ba72ba42a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72ba4263b864b742b796a764a742a7b4a6b27676a4a764a264ba42)) = box30654_5_gram60_run0 := by decide +kernel

private def box30654_5_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram60_run0.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b7b27676a4a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72ba42a4b964b742b796a764a742a797b6b4a6b27676a4))).map Grid.toRows)
private def box30654_5_gram60_run32 : Option (Grid 12) := box30654_5_gram60_run32Rows.map Grid.ofRows
private theorem box30654_5_gram60_run32_eq : (box30654_5_gram60_run0.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b7b27676a4a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72ba42a4b964b742b796a764a742a797b6b4a6b27676a4)) = box30654_5_gram60_run32 := by decide +kernel

private def box30654_5_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram60_run32.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764))).map Grid.toRows)
private def box30654_5_gram60_run64 : Option (Grid 12) := box30654_5_gram60_run64Rows.map Grid.ofRows
private theorem box30654_5_gram60_run64_eq : (box30654_5_gram60_run32.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764)) = box30654_5_gram60_run64 := by decide +kernel

private def box30654_5_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram60_run64.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a7))).map Grid.toRows)
private def box30654_5_gram60_run96 : Option (Grid 12) := box30654_5_gram60_run96Rows.map Grid.ofRows
private theorem box30654_5_gram60_run96_eq : (box30654_5_gram60_run64.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a7)) = box30654_5_gram60_run96 := by decide +kernel

private def box30654_5_gram60_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram60_run96.bind (run row30654Orientation.signs 19 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a764))).map Grid.toRows)
private def box30654_5_gram60_run128 : Option (Grid 12) := box30654_5_gram60_run128Rows.map Grid.ofRows
private theorem box30654_5_gram60_run128_eq : (box30654_5_gram60_run96.bind (run row30654Orientation.signs 19 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a764)) = box30654_5_gram60_run128 := by decide +kernel

private theorem box30654_5_gram60_run : box30654_5_gram59_left.bind (run row30654Orientation.signs 147 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b7b27676a4a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72ba42a4b964b742b796a764a742a797b6b4a6b27676a4a7649764a264ba72ba42a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72ba4263b864b742b796a764a742a7b4a6b27676a4a764a264ba42) = box30654_5_gram60_run128 :=
  run_from_eq row30654Orientation.signs 32 115 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b7b27676a4a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72ba42a4b964b742b796a764a742a797b6b4a6b27676a4a7649764a264ba72ba42a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72ba4263b864b742b796a764a742a7b4a6b27676a4a764a264ba42 box30654_5_gram60_run0_eq (run_from_eq row30654Orientation.signs 32 83 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b7b27676a4a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72ba42a4b964b742b796a764a742a797b6b4a6b27676a4 box30654_5_gram60_run32_eq (run_from_eq row30654Orientation.signs 32 51 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764 box30654_5_gram60_run64_eq (run_from_eq row30654Orientation.signs 32 19 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a7 box30654_5_gram60_run96_eq (box30654_5_gram60_run128_eq))))

private def box30654_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram60_run128 0 0 6 8 (-65996776667307) false).map Grid.toRows)
private def box30654_5_gram60_left : Option (Grid 12) := box30654_5_gram60_leftRows.map Grid.ofRows
private theorem box30654_5_gram60_left_eq : splitChild? row30654Orientation.signs box30654_5_gram60_run128 0 0 6 8 (-65996776667307) false = box30654_5_gram60_left := by decide +kernel

private def box30654_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram60_run128 0 0 6 8 (-65996776667307) true).map Grid.toRows)
private def box30654_5_gram60_right : Option (Grid 12) := box30654_5_gram60_rightRows.map Grid.ofRows
private theorem box30654_5_gram60_right_eq : splitChild? row30654Orientation.signs box30654_5_gram60_run128 0 0 6 8 (-65996776667307) true = box30654_5_gram60_right := by decide +kernel

private def box30654_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram60_left.bind (run row30654Orientation.signs 20 0x53415431312021a4a175a174a2643264715442b754a6758643868476a4b963a8a39898a6ba86a586))).map Grid.toRows)
private def box30654_5_gram61_run0 : Option (Grid 12) := box30654_5_gram61_run0Rows.map Grid.ofRows
private theorem box30654_5_gram61_run0_eq : (box30654_5_gram60_left.bind (run row30654Orientation.signs 20 0x53415431312021a4a175a174a2643264715442b754a6758643868476a4b963a8a39898a6ba86a586)) = box30654_5_gram61_run0 := by decide +kernel

private theorem box30654_5_gram61_run : box30654_5_gram60_left.bind (run row30654Orientation.signs 20 0x53415431312021a4a175a174a2643264715442b754a6758643868476a4b963a8a39898a6ba86a586) = box30654_5_gram61_run0 :=
  box30654_5_gram61_run0_eq

def box30654_5_gram61 : Tree 12 := .close 20 0x53415431312021a4a175a174a2643264715442b754a6758643868476a4b963a8a39898a6ba86a586
private theorem box30654_5_gram61_checked : box30654_5_gram61.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram61_run (by decide +kernel)

private def box30654_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram60_right.bind (run row30654Orientation.signs 32 0x54212130321042b752b632b654a6a5865286b27631b586a576a421a4b1949174a26482647154a4b9b3a963b853b864b742b764a742a797b6b5a6b4a684a654a6ba86a58675868476b27686a5a175a365a16576a4a7647154a4b996b764b796a764a797b654a6ba86a5867586638576a4a7649764))).map Grid.toRows)
private def box30654_5_gram62_run0 : Option (Grid 12) := box30654_5_gram62_run0Rows.map Grid.ofRows
private theorem box30654_5_gram62_run0_eq : (box30654_5_gram60_right.bind (run row30654Orientation.signs 32 0x54212130321042b752b632b654a6a5865286b27631b586a576a421a4b1949174a26482647154a4b9b3a963b853b864b742b764a742a797b6b5a6b4a684a654a6ba86a58675868476b27686a5a175a365a16576a4a7647154a4b996b764b796a764a797b654a6ba86a5867586638576a4a7649764)) = box30654_5_gram62_run0 := by decide +kernel

private def box30654_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram62_run0.bind (run row30654Orientation.signs 26 0x54212130321042b752b632b654a6a5865286b27631b586a576a421a4b1949174a26482647154a4b9b3a963b853b864b742b764a7))).map Grid.toRows)
private def box30654_5_gram62_run32 : Option (Grid 12) := box30654_5_gram62_run32Rows.map Grid.ofRows
private theorem box30654_5_gram62_run32_eq : (box30654_5_gram62_run0.bind (run row30654Orientation.signs 26 0x54212130321042b752b632b654a6a5865286b27631b586a576a421a4b1949174a26482647154a4b9b3a963b853b864b742b764a7)) = box30654_5_gram62_run32 := by decide +kernel

private theorem box30654_5_gram62_run : box30654_5_gram60_right.bind (run row30654Orientation.signs 58 0x54212130321042b752b632b654a6a5865286b27631b586a576a421a4b1949174a26482647154a4b9b3a963b853b864b742b764a742a797b6b5a6b4a684a654a6ba86a58675868476b27686a5a175a365a16576a4a7647154a4b996b764b796a764a797b654a6ba86a5867586638576a4a7649764) = box30654_5_gram62_run32 :=
  run_from_eq row30654Orientation.signs 32 26 0x54212130321042b752b632b654a6a5865286b27631b586a576a421a4b1949174a26482647154a4b9b3a963b853b864b742b764a742a797b6b5a6b4a684a654a6ba86a58675868476b27686a5a175a365a16576a4a7647154a4b996b764b796a764a797b654a6ba86a5867586638576a4a7649764 box30654_5_gram62_run0_eq (box30654_5_gram62_run32_eq)

def box30654_5_gram62 : Tree 12 := .close 58 0x54212130321042b752b632b654a6a5865286b27631b586a576a421a4b1949174a26482647154a4b9b3a963b853b864b742b764a742a797b6b5a6b4a684a654a6ba86a58675868476b27686a5a175a365a16576a4a7647154a4b996b764b796a764a797b654a6ba86a5867586638576a4a7649764
private theorem box30654_5_gram62_checked : box30654_5_gram62.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram62_run (by decide +kernel)

def box30654_5_gram60 : Tree 12 := .split 147 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7b27676a49764a264ba72a4b964b742b796a764a742a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b7b27676a4a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72ba42a4b964b742b796a764a742a797b6b4a6b27676a4a7649764a264ba72ba42a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72ba4263b864b742b796a764a742a7b4a6b27676a4a764a264ba42 6 8 (-65996776667307) box30654_5_gram61 box30654_5_gram62
private theorem box30654_5_gram60_checked : box30654_5_gram60.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram60_run box30654_5_gram60_left_eq box30654_5_gram60_right_eq box30654_5_gram61_checked box30654_5_gram62_checked

private def box30654_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram59_right.bind (run row30654Orientation.signs 1 0xa865))).map Grid.toRows)
private def box30654_5_gram63_run0 : Option (Grid 12) := box30654_5_gram63_run0Rows.map Grid.ofRows
private theorem box30654_5_gram63_run0_eq : (box30654_5_gram59_right.bind (run row30654Orientation.signs 1 0xa865)) = box30654_5_gram63_run0 := by decide +kernel

private theorem box30654_5_gram63_run : box30654_5_gram59_right.bind (run row30654Orientation.signs 1 0xa865) = box30654_5_gram63_run0 :=
  box30654_5_gram63_run0_eq

def box30654_5_gram63 : Tree 12 := .close 1 0xa865
private theorem box30654_5_gram63_checked : box30654_5_gram63.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram59_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram63_run (by decide +kernel)

def box30654_5_gram59 : Tree 12 := .split 12 0x64b764a7b27676a4a76464b776a464b776a464b7b4a664b7 6 8 (-50325702524100) box30654_5_gram60 box30654_5_gram63
private theorem box30654_5_gram59_checked : box30654_5_gram59.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram59_run box30654_5_gram59_left_eq box30654_5_gram59_right_eq box30654_5_gram60_checked box30654_5_gram63_checked

private def box30654_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram58_right.bind (run row30654Orientation.signs 1 0xa576))).map Grid.toRows)
private def box30654_5_gram64_run0 : Option (Grid 12) := box30654_5_gram64_run0Rows.map Grid.ofRows
private theorem box30654_5_gram64_run0_eq : (box30654_5_gram58_right.bind (run row30654Orientation.signs 1 0xa576)) = box30654_5_gram64_run0 := by decide +kernel

private theorem box30654_5_gram64_run : box30654_5_gram58_right.bind (run row30654Orientation.signs 1 0xa576) = box30654_5_gram64_run0 :=
  box30654_5_gram64_run0_eq

def box30654_5_gram64 : Tree 12 := .close 1 0xa576
private theorem box30654_5_gram64_checked : box30654_5_gram64.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram58_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram64_run (by decide +kernel)

def box30654_5_gram58 : Tree 12 := .split 3 0xb4a7ba85a586 6 7 (159249262494504) box30654_5_gram59 box30654_5_gram64
private theorem box30654_5_gram58_checked : box30654_5_gram58.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram52_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram58_run box30654_5_gram58_left_eq box30654_5_gram58_right_eq box30654_5_gram59_checked box30654_5_gram64_checked

def box30654_5_gram52 : Tree 12 := .split 1 0x64a7 6 8 (-81667850810513) box30654_5_gram53 box30654_5_gram58
theorem box30654_5_gram52_checked : box30654_5_gram52.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram52_run box30654_5_gram52_left_eq box30654_5_gram52_right_eq box30654_5_gram53_checked box30654_5_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
