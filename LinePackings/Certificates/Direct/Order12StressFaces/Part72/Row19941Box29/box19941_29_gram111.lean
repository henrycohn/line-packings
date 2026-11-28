module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram101_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_29_gram111_run0 : Option (Grid 12) := box19941_29_gram111_run0Rows.map Grid.ofRows
private theorem box19941_29_gram111_run0_eq : (box19941_29_gram101_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_29_gram111_run0 := by decide +kernel

private theorem box19941_29_gram111_run : box19941_29_gram101_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_29_gram111_run0 :=
  box19941_29_gram111_run0_eq

private def box19941_29_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram111_run0 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram111_left : Option (Grid 12) := box19941_29_gram111_leftRows.map Grid.ofRows
private theorem box19941_29_gram111_left_eq : splitChild? row19941Orientation.signs box19941_29_gram111_run0 0 0 1 11 (63077555366089) false = box19941_29_gram111_left := by decide +kernel

private def box19941_29_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram111_run0 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram111_right : Option (Grid 12) := box19941_29_gram111_rightRows.map Grid.ofRows
private theorem box19941_29_gram111_right_eq : splitChild? row19941Orientation.signs box19941_29_gram111_run0 0 0 1 11 (63077555366089) true = box19941_29_gram111_right := by decide +kernel

private def box19941_29_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram111_left.bind (run row19941Orientation.signs 32 0xb65260526532b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652605265326032b6716351b25161b0213032102153b6526052653221303210213032102153b6716351b25161b0213032102153b65260526532b671b2515341213063206120321095a421536052653243b143b081b06520531054b150b140b1b051b731b031))).map Grid.toRows)
private def box19941_29_gram112_run0 : Option (Grid 12) := box19941_29_gram112_run0Rows.map Grid.ofRows
private theorem box19941_29_gram112_run0_eq : (box19941_29_gram111_left.bind (run row19941Orientation.signs 32 0xb65260526532b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652605265326032b6716351b25161b0213032102153b6526052653221303210213032102153b6716351b25161b0213032102153b65260526532b671b2515341213063206120321095a421536052653243b143b081b06520531054b150b140b1b051b731b031)) = box19941_29_gram112_run0 := by decide +kernel

private def box19941_29_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram112_run0.bind (run row19941Orientation.signs 32 0xb65260526532b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652605265326032b6716351b25161b0213032102153b6526052653221303210213032102153))).map Grid.toRows)
private def box19941_29_gram112_run32 : Option (Grid 12) := box19941_29_gram112_run32Rows.map Grid.ofRows
private theorem box19941_29_gram112_run32_eq : (box19941_29_gram112_run0.bind (run row19941Orientation.signs 32 0xb65260526532b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652605265326032b6716351b25161b0213032102153b6526052653221303210213032102153)) = box19941_29_gram112_run32 := by decide +kernel

private def box19941_29_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram112_run32.bind (run row19941Orientation.signs 7 0xb65260526532b6716351b25161b0))).map Grid.toRows)
private def box19941_29_gram112_run64 : Option (Grid 12) := box19941_29_gram112_run64Rows.map Grid.ofRows
private theorem box19941_29_gram112_run64_eq : (box19941_29_gram112_run32.bind (run row19941Orientation.signs 7 0xb65260526532b6716351b25161b0)) = box19941_29_gram112_run64 := by decide +kernel

private theorem box19941_29_gram112_run : box19941_29_gram111_left.bind (run row19941Orientation.signs 71 0xb65260526532b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652605265326032b6716351b25161b0213032102153b6526052653221303210213032102153b6716351b25161b0213032102153b65260526532b671b2515341213063206120321095a421536052653243b143b081b06520531054b150b140b1b051b731b031) = box19941_29_gram112_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0xb65260526532b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652605265326032b6716351b25161b0213032102153b6526052653221303210213032102153b6716351b25161b0213032102153b65260526532b671b2515341213063206120321095a421536052653243b143b081b06520531054b150b140b1b051b731b031 box19941_29_gram112_run0_eq (run_from_eq row19941Orientation.signs 32 7 0xb65260526532b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652605265326032b6716351b25161b0213032102153b6526052653221303210213032102153 box19941_29_gram112_run32_eq (box19941_29_gram112_run64_eq))

private def box19941_29_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram112_run64 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram112_left : Option (Grid 12) := box19941_29_gram112_leftRows.map Grid.ofRows
private theorem box19941_29_gram112_left_eq : splitChild? row19941Orientation.signs box19941_29_gram112_run64 0 0 4 11 (63077555366089) false = box19941_29_gram112_left := by decide +kernel

private def box19941_29_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram112_run64 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram112_right : Option (Grid 12) := box19941_29_gram112_rightRows.map Grid.ofRows
private theorem box19941_29_gram112_right_eq : splitChild? row19941Orientation.signs box19941_29_gram112_run64 0 0 4 11 (63077555366089) true = box19941_29_gram112_right := by decide +kernel

private def box19941_29_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram112_left.bind (run row19941Orientation.signs 21 0x61b42153b652b251b680213032108694215364b0b68060b4869484b34351534184b064b054b143b140b1))).map Grid.toRows)
private def box19941_29_gram113_run0 : Option (Grid 12) := box19941_29_gram113_run0Rows.map Grid.ofRows
private theorem box19941_29_gram113_run0_eq : (box19941_29_gram112_left.bind (run row19941Orientation.signs 21 0x61b42153b652b251b680213032108694215364b0b68060b4869484b34351534184b064b054b143b140b1)) = box19941_29_gram113_run0 := by decide +kernel

private theorem box19941_29_gram113_run : box19941_29_gram112_left.bind (run row19941Orientation.signs 21 0x61b42153b652b251b680213032108694215364b0b68060b4869484b34351534184b064b054b143b140b1) = box19941_29_gram113_run0 :=
  box19941_29_gram113_run0_eq

private def box19941_29_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram113_run0 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram113_left : Option (Grid 12) := box19941_29_gram113_leftRows.map Grid.ofRows
private theorem box19941_29_gram113_left_eq : splitChild? row19941Orientation.signs box19941_29_gram113_run0 0 0 3 11 (-124953344986882) false = box19941_29_gram113_left := by decide +kernel

private def box19941_29_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram113_run0 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram113_right : Option (Grid 12) := box19941_29_gram113_rightRows.map Grid.ofRows
private theorem box19941_29_gram113_right_eq : splitChild? row19941Orientation.signs box19941_29_gram113_run0 0 0 3 11 (-124953344986882) true = box19941_29_gram113_right := by decide +kernel

private def box19941_29_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram113_left.bind (run row19941Orientation.signs 26 0x8130809490626052653260b1635184b061b0b6808694924364b19041803142b5b26561b49384918484b381b34253b671b73161b0))).map Grid.toRows)
private def box19941_29_gram114_run0 : Option (Grid 12) := box19941_29_gram114_run0Rows.map Grid.ofRows
private theorem box19941_29_gram114_run0_eq : (box19941_29_gram113_left.bind (run row19941Orientation.signs 26 0x8130809490626052653260b1635184b061b0b6808694924364b19041803142b5b26561b49384918484b381b34253b671b73161b0)) = box19941_29_gram114_run0 := by decide +kernel

private theorem box19941_29_gram114_run : box19941_29_gram113_left.bind (run row19941Orientation.signs 26 0x8130809490626052653260b1635184b061b0b6808694924364b19041803142b5b26561b49384918484b381b34253b671b73161b0) = box19941_29_gram114_run0 :=
  box19941_29_gram114_run0_eq

def box19941_29_gram114 : Tree 12 := .close 26 0x8130809490626052653260b1635184b061b0b6808694924364b19041803142b5b26561b49384918484b381b34253b671b73161b0
private theorem box19941_29_gram114_checked : box19941_29_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram113_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram114_run (by decide +kernel)

private def box19941_29_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram113_right.bind (run row19941Orientation.signs 18 0xb153536253b163405310321021536052653243b160b150b140b16351b03161b021303210))).map Grid.toRows)
private def box19941_29_gram115_run0 : Option (Grid 12) := box19941_29_gram115_run0Rows.map Grid.ofRows
private theorem box19941_29_gram115_run0_eq : (box19941_29_gram113_right.bind (run row19941Orientation.signs 18 0xb153536253b163405310321021536052653243b160b150b140b16351b03161b021303210)) = box19941_29_gram115_run0 := by decide +kernel

private theorem box19941_29_gram115_run : box19941_29_gram113_right.bind (run row19941Orientation.signs 18 0xb153536253b163405310321021536052653243b160b150b140b16351b03161b021303210) = box19941_29_gram115_run0 :=
  box19941_29_gram115_run0_eq

def box19941_29_gram115 : Tree 12 := .close 18 0xb153536253b163405310321021536052653243b160b150b140b16351b03161b021303210
private theorem box19941_29_gram115_checked : box19941_29_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram113_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram115_run (by decide +kernel)

def box19941_29_gram113 : Tree 12 := .split 21 0x61b42153b652b251b680213032108694215364b0b68060b4869484b34351534184b064b054b143b140b1 3 11 (-124953344986882) box19941_29_gram114 box19941_29_gram115
private theorem box19941_29_gram113_checked : box19941_29_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram112_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram113_run box19941_29_gram113_left_eq box19941_29_gram113_right_eq box19941_29_gram114_checked box19941_29_gram115_checked

private def box19941_29_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram112_right.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b460b4215360526532b6a1b6716351534164b061b02130321074ba71baa1b461b461532153b65260526532603254b143b1b6716351b25164b061b021303210))).map Grid.toRows)
private def box19941_29_gram116_run0 : Option (Grid 12) := box19941_29_gram116_run0Rows.map Grid.ofRows
private theorem box19941_29_gram116_run0_eq : (box19941_29_gram112_right.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b460b4215360526532b6a1b6716351534164b061b02130321074ba71baa1b461b461532153b65260526532603254b143b1b6716351b25164b061b021303210)) = box19941_29_gram116_run0 := by decide +kernel

private def box19941_29_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram116_run0.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b021303210))).map Grid.toRows)
private def box19941_29_gram116_run32 : Option (Grid 12) := box19941_29_gram116_run32Rows.map Grid.ofRows
private theorem box19941_29_gram116_run32_eq : (box19941_29_gram116_run0.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b021303210)) = box19941_29_gram116_run32 := by decide +kernel

private def box19941_29_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram116_run32.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b4215360526532))).map Grid.toRows)
private def box19941_29_gram116_run64 : Option (Grid 12) := box19941_29_gram116_run64Rows.map Grid.ofRows
private theorem box19941_29_gram116_run64_eq : (box19941_29_gram116_run32.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b4215360526532)) = box19941_29_gram116_run64 := by decide +kernel

private def box19941_29_gram116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram116_run64.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130))).map Grid.toRows)
private def box19941_29_gram116_run96 : Option (Grid 12) := box19941_29_gram116_run96Rows.map Grid.ofRows
private theorem box19941_29_gram116_run96_eq : (box19941_29_gram116_run64.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130)) = box19941_29_gram116_run96 := by decide +kernel

private def box19941_29_gram116_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram116_run96.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1))).map Grid.toRows)
private def box19941_29_gram116_run128 : Option (Grid 12) := box19941_29_gram116_run128Rows.map Grid.ofRows
private theorem box19941_29_gram116_run128_eq : (box19941_29_gram116_run96.bind (run row19941Orientation.signs 32 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1)) = box19941_29_gram116_run128 := by decide +kernel

private def box19941_29_gram116_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram116_run128.bind (run row19941Orientation.signs 7 0x43b864988497849664b563759765))).map Grid.toRows)
private def box19941_29_gram116_run160 : Option (Grid 12) := box19941_29_gram116_run160Rows.map Grid.ofRows
private theorem box19941_29_gram116_run160_eq : (box19941_29_gram116_run128.bind (run row19941Orientation.signs 7 0x43b864988497849664b563759765)) = box19941_29_gram116_run160 := by decide +kernel

private theorem box19941_29_gram116_run : box19941_29_gram112_right.bind (run row19941Orientation.signs 167 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b460b4215360526532b6a1b6716351534164b061b02130321074ba71baa1b461b461532153b65260526532603254b143b1b6716351b25164b061b021303210) = box19941_29_gram116_run160 :=
  run_from_eq row19941Orientation.signs 32 135 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b460b4215360526532b6a1b6716351534164b061b02130321074ba71baa1b461b461532153b65260526532603254b143b1b6716351b25164b061b021303210 box19941_29_gram116_run0_eq (run_from_eq row19941Orientation.signs 32 103 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b021303210 box19941_29_gram116_run32_eq (run_from_eq row19941Orientation.signs 32 71 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b4215360526532 box19941_29_gram116_run64_eq (run_from_eq row19941Orientation.signs 32 39 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130 box19941_29_gram116_run96_eq (run_from_eq row19941Orientation.signs 32 7 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1 box19941_29_gram116_run128_eq (box19941_29_gram116_run160_eq)))))

private def box19941_29_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram116_run160 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram116_left : Option (Grid 12) := box19941_29_gram116_leftRows.map Grid.ofRows
private theorem box19941_29_gram116_left_eq : splitChild? row19941Orientation.signs box19941_29_gram116_run160 0 0 3 11 (-124953344986882) false = box19941_29_gram116_left := by decide +kernel

private def box19941_29_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram116_run160 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram116_right : Option (Grid 12) := box19941_29_gram116_rightRows.map Grid.ofRows
private theorem box19941_29_gram116_right_eq : splitChild? row19941Orientation.signs box19941_29_gram116_run160 0 0 3 11 (-124953344986882) true = box19941_29_gram116_right := by decide +kernel

private def box19941_29_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram116_left.bind (run row19941Orientation.signs 1 0x6340))).map Grid.toRows)
private def box19941_29_gram117_run0 : Option (Grid 12) := box19941_29_gram117_run0Rows.map Grid.ofRows
private theorem box19941_29_gram117_run0_eq : (box19941_29_gram116_left.bind (run row19941Orientation.signs 1 0x6340)) = box19941_29_gram117_run0 := by decide +kernel

private theorem box19941_29_gram117_run : box19941_29_gram116_left.bind (run row19941Orientation.signs 1 0x6340) = box19941_29_gram117_run0 :=
  box19941_29_gram117_run0_eq

def box19941_29_gram117 : Tree 12 := .close 1 0x6340
private theorem box19941_29_gram117_checked : box19941_29_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram117_run (by decide +kernel)

private def box19941_29_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram116_right.bind (run row19941Orientation.signs 1 0x6340))).map Grid.toRows)
private def box19941_29_gram118_run0 : Option (Grid 12) := box19941_29_gram118_run0Rows.map Grid.ofRows
private theorem box19941_29_gram118_run0_eq : (box19941_29_gram116_right.bind (run row19941Orientation.signs 1 0x6340)) = box19941_29_gram118_run0 := by decide +kernel

private theorem box19941_29_gram118_run : box19941_29_gram116_right.bind (run row19941Orientation.signs 1 0x6340) = box19941_29_gram118_run0 :=
  box19941_29_gram118_run0_eq

def box19941_29_gram118 : Tree 12 := .close 1 0x6340
private theorem box19941_29_gram118_checked : box19941_29_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram118_run (by decide +kernel)

def box19941_29_gram116 : Tree 12 := .split 167 0x43b864988497849664b56375976586949574976487b36052653275b174b163b1b7a1b76186b064b061b0b6406052653260b1b6a1b671a6717561635164b061b0321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671a671635184b064b061b02130321061b421536052653260b1b6a1b671a671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b421536052653260b1b6a1b671635164b061b02130321061b460b4215360526532b6a1b6716351534164b061b02130321074ba71baa1b461b461532153b65260526532603254b143b1b6716351b25164b061b021303210 3 11 (-124953344986882) box19941_29_gram117 box19941_29_gram118
private theorem box19941_29_gram116_checked : box19941_29_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram116_run box19941_29_gram116_left_eq box19941_29_gram116_right_eq box19941_29_gram117_checked box19941_29_gram118_checked

def box19941_29_gram112 : Tree 12 := .split 71 0xb65260526532b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652605265326032b6716351b25161b0213032102153b6526052653221303210213032102153b6716351b25161b0213032102153b65260526532b671b2515341213063206120321095a421536052653243b143b081b06520531054b150b140b1b051b731b031 4 11 (63077555366089) box19941_29_gram113 box19941_29_gram116
private theorem box19941_29_gram112_checked : box19941_29_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram111_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram112_run box19941_29_gram112_left_eq box19941_29_gram112_right_eq box19941_29_gram113_checked box19941_29_gram116_checked

private def box19941_29_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram111_right.bind (run row19941Orientation.signs 11 0x657161206153605250b16571b073708181b3b731b031))).map Grid.toRows)
private def box19941_29_gram119_run0 : Option (Grid 12) := box19941_29_gram119_run0Rows.map Grid.ofRows
private theorem box19941_29_gram119_run0_eq : (box19941_29_gram111_right.bind (run row19941Orientation.signs 11 0x657161206153605250b16571b073708181b3b731b031)) = box19941_29_gram119_run0 := by decide +kernel

private theorem box19941_29_gram119_run : box19941_29_gram111_right.bind (run row19941Orientation.signs 11 0x657161206153605250b16571b073708181b3b731b031) = box19941_29_gram119_run0 :=
  box19941_29_gram119_run0_eq

private def box19941_29_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram119_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram119_left : Option (Grid 12) := box19941_29_gram119_leftRows.map Grid.ofRows
private theorem box19941_29_gram119_left_eq : splitChild? row19941Orientation.signs box19941_29_gram119_run0 0 0 4 11 (63077555366089) false = box19941_29_gram119_left := by decide +kernel

private def box19941_29_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram119_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram119_right : Option (Grid 12) := box19941_29_gram119_rightRows.map Grid.ofRows
private theorem box19941_29_gram119_right_eq : splitChild? row19941Orientation.signs box19941_29_gram119_run0 0 0 4 11 (63077555366089) true = box19941_29_gram119_right := by decide +kernel

private def box19941_29_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram119_left.bind (run row19941Orientation.signs 3 0x708171baa1b4))).map Grid.toRows)
private def box19941_29_gram120_run0 : Option (Grid 12) := box19941_29_gram120_run0Rows.map Grid.ofRows
private theorem box19941_29_gram120_run0_eq : (box19941_29_gram119_left.bind (run row19941Orientation.signs 3 0x708171baa1b4)) = box19941_29_gram120_run0 := by decide +kernel

private theorem box19941_29_gram120_run : box19941_29_gram119_left.bind (run row19941Orientation.signs 3 0x708171baa1b4) = box19941_29_gram120_run0 :=
  box19941_29_gram120_run0_eq

private def box19941_29_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram120_run0 0 0 1 11 (68702627149797) false).map Grid.toRows)
private def box19941_29_gram120_left : Option (Grid 12) := box19941_29_gram120_leftRows.map Grid.ofRows
private theorem box19941_29_gram120_left_eq : splitChild? row19941Orientation.signs box19941_29_gram120_run0 0 0 1 11 (68702627149797) false = box19941_29_gram120_left := by decide +kernel

private def box19941_29_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram120_run0 0 0 1 11 (68702627149797) true).map Grid.toRows)
private def box19941_29_gram120_right : Option (Grid 12) := box19941_29_gram120_rightRows.map Grid.ofRows
private theorem box19941_29_gram120_right_eq : splitChild? row19941Orientation.signs box19941_29_gram120_run0 0 0 1 11 (68702627149797) true = box19941_29_gram120_right := by decide +kernel

private def box19941_29_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram120_left.bind (run row19941Orientation.signs 22 0x61b46532a05164b063206052653250b1b67170316320612071ba42b5a1b4b073b652605254b1b251b051b731))).map Grid.toRows)
private def box19941_29_gram121_run0 : Option (Grid 12) := box19941_29_gram121_run0Rows.map Grid.ofRows
private theorem box19941_29_gram121_run0_eq : (box19941_29_gram120_left.bind (run row19941Orientation.signs 22 0x61b46532a05164b063206052653250b1b67170316320612071ba42b5a1b4b073b652605254b1b251b051b731)) = box19941_29_gram121_run0 := by decide +kernel

private theorem box19941_29_gram121_run : box19941_29_gram120_left.bind (run row19941Orientation.signs 22 0x61b46532a05164b063206052653250b1b67170316320612071ba42b5a1b4b073b652605254b1b251b051b731) = box19941_29_gram121_run0 :=
  box19941_29_gram121_run0_eq

private def box19941_29_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram121_run0 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram121_left : Option (Grid 12) := box19941_29_gram121_leftRows.map Grid.ofRows
private theorem box19941_29_gram121_left_eq : splitChild? row19941Orientation.signs box19941_29_gram121_run0 0 0 3 11 (-124953344986882) false = box19941_29_gram121_left := by decide +kernel

private def box19941_29_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram121_run0 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram121_right : Option (Grid 12) := box19941_29_gram121_rightRows.map Grid.ofRows
private theorem box19941_29_gram121_right_eq : splitChild? row19941Orientation.signs box19941_29_gram121_run0 0 0 3 11 (-124953344986882) true = box19941_29_gram121_right := by decide +kernel

private def box19941_29_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram121_left.bind (run row19941Orientation.signs 32 0x809490626052653292719761726161b0b68061b460b48694918472539781b6716351904184b064b061b0918481738073605250b140b1b671b031703184b0612071ba60b487b381b3b07340b1b671b731))).map Grid.toRows)
private def box19941_29_gram122_run0 : Option (Grid 12) := box19941_29_gram122_run0Rows.map Grid.ofRows
private theorem box19941_29_gram122_run0_eq : (box19941_29_gram121_left.bind (run row19941Orientation.signs 32 0x809490626052653292719761726161b0b68061b460b48694918472539781b6716351904184b064b061b0918481738073605250b140b1b671b031703184b0612071ba60b487b381b3b07340b1b671b731)) = box19941_29_gram122_run0 := by decide +kernel

private def box19941_29_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram122_run0.bind (run row19941Orientation.signs 8 0x809490626052653292719761726161b0))).map Grid.toRows)
private def box19941_29_gram122_run32 : Option (Grid 12) := box19941_29_gram122_run32Rows.map Grid.ofRows
private theorem box19941_29_gram122_run32_eq : (box19941_29_gram122_run0.bind (run row19941Orientation.signs 8 0x809490626052653292719761726161b0)) = box19941_29_gram122_run32 := by decide +kernel

private theorem box19941_29_gram122_run : box19941_29_gram121_left.bind (run row19941Orientation.signs 40 0x809490626052653292719761726161b0b68061b460b48694918472539781b6716351904184b064b061b0918481738073605250b140b1b671b031703184b0612071ba60b487b381b3b07340b1b671b731) = box19941_29_gram122_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x809490626052653292719761726161b0b68061b460b48694918472539781b6716351904184b064b061b0918481738073605250b140b1b671b031703184b0612071ba60b487b381b3b07340b1b671b731 box19941_29_gram122_run0_eq (box19941_29_gram122_run32_eq)

def box19941_29_gram122 : Tree 12 := .close 40 0x809490626052653292719761726161b0b68061b460b48694918472539781b6716351904184b064b061b0918481738073605250b140b1b671b031703184b0612071ba60b487b381b3b07340b1b671b731
private theorem box19941_29_gram122_checked : box19941_29_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram122_run (by decide +kernel)

private def box19941_29_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram121_right.bind (run row19941Orientation.signs 21 0xb064b654b6526052653264b1b6a1b671635161b0b6a0b240a6306320a0b460b46052a3b150b140b1b031))).map Grid.toRows)
private def box19941_29_gram123_run0 : Option (Grid 12) := box19941_29_gram123_run0Rows.map Grid.ofRows
private theorem box19941_29_gram123_run0_eq : (box19941_29_gram121_right.bind (run row19941Orientation.signs 21 0xb064b654b6526052653264b1b6a1b671635161b0b6a0b240a6306320a0b460b46052a3b150b140b1b031)) = box19941_29_gram123_run0 := by decide +kernel

private theorem box19941_29_gram123_run : box19941_29_gram121_right.bind (run row19941Orientation.signs 21 0xb064b654b6526052653264b1b6a1b671635161b0b6a0b240a6306320a0b460b46052a3b150b140b1b031) = box19941_29_gram123_run0 :=
  box19941_29_gram123_run0_eq

def box19941_29_gram123 : Tree 12 := .close 21 0xb064b654b6526052653264b1b6a1b671635161b0b6a0b240a6306320a0b460b46052a3b150b140b1b031
private theorem box19941_29_gram123_checked : box19941_29_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram123_run (by decide +kernel)

def box19941_29_gram121 : Tree 12 := .split 22 0x61b46532a05164b063206052653250b1b67170316320612071ba42b5a1b4b073b652605254b1b251b051b731 3 11 (-124953344986882) box19941_29_gram122 box19941_29_gram123
private theorem box19941_29_gram121_checked : box19941_29_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram121_run box19941_29_gram121_left_eq box19941_29_gram121_right_eq box19941_29_gram122_checked box19941_29_gram123_checked

private def box19941_29_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram120_right.bind (run row19941Orientation.signs 26 0x61b4653264b1b671a05184b06320612060526532a5b150b140b17031632071baa1b460b4b073b652605240b1b671b251b051b731))).map Grid.toRows)
private def box19941_29_gram124_run0 : Option (Grid 12) := box19941_29_gram124_run0Rows.map Grid.ofRows
private theorem box19941_29_gram124_run0_eq : (box19941_29_gram120_right.bind (run row19941Orientation.signs 26 0x61b4653264b1b671a05184b06320612060526532a5b150b140b17031632071baa1b460b4b073b652605240b1b671b251b051b731)) = box19941_29_gram124_run0 := by decide +kernel

private theorem box19941_29_gram124_run : box19941_29_gram120_right.bind (run row19941Orientation.signs 26 0x61b4653264b1b671a05184b06320612060526532a5b150b140b17031632071baa1b460b4b073b652605240b1b671b251b051b731) = box19941_29_gram124_run0 :=
  box19941_29_gram124_run0_eq

private def box19941_29_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram124_run0 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram124_left : Option (Grid 12) := box19941_29_gram124_leftRows.map Grid.ofRows
private theorem box19941_29_gram124_left_eq : splitChild? row19941Orientation.signs box19941_29_gram124_run0 0 0 3 11 (-124953344986882) false = box19941_29_gram124_left := by decide +kernel

private def box19941_29_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram124_run0 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram124_right : Option (Grid 12) := box19941_29_gram124_rightRows.map Grid.ofRows
private theorem box19941_29_gram124_right_eq : splitChild? row19941Orientation.signs box19941_29_gram124_run0 0 0 3 11 (-124953344986882) true = box19941_29_gram124_right := by decide +kernel

private def box19941_29_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram124_left.bind (run row19941Orientation.signs 32 0x8094906292b1b98184b0b9809076b26560b49184b974817380736052653264b163b150b140b19781b671b2519041703184b021306120321074ba71bab6a760b4918487b381b380b3b0732153a6b164b153b1b671b731b031))).map Grid.toRows)
private def box19941_29_gram125_run0 : Option (Grid 12) := box19941_29_gram125_run0Rows.map Grid.ofRows
private theorem box19941_29_gram125_run0_eq : (box19941_29_gram124_left.bind (run row19941Orientation.signs 32 0x8094906292b1b98184b0b9809076b26560b49184b974817380736052653264b163b150b140b19781b671b2519041703184b021306120321074ba71bab6a760b4918487b381b380b3b0732153a6b164b153b1b671b731b031)) = box19941_29_gram125_run0 := by decide +kernel

private def box19941_29_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram125_run0.bind (run row19941Orientation.signs 12 0x8094906292b1b98184b0b9809076b26560b49184b9748173))).map Grid.toRows)
private def box19941_29_gram125_run32 : Option (Grid 12) := box19941_29_gram125_run32Rows.map Grid.ofRows
private theorem box19941_29_gram125_run32_eq : (box19941_29_gram125_run0.bind (run row19941Orientation.signs 12 0x8094906292b1b98184b0b9809076b26560b49184b9748173)) = box19941_29_gram125_run32 := by decide +kernel

private theorem box19941_29_gram125_run : box19941_29_gram124_left.bind (run row19941Orientation.signs 44 0x8094906292b1b98184b0b9809076b26560b49184b974817380736052653264b163b150b140b19781b671b2519041703184b021306120321074ba71bab6a760b4918487b381b380b3b0732153a6b164b153b1b671b731b031) = box19941_29_gram125_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x8094906292b1b98184b0b9809076b26560b49184b974817380736052653264b163b150b140b19781b671b2519041703184b021306120321074ba71bab6a760b4918487b381b380b3b0732153a6b164b153b1b671b731b031 box19941_29_gram125_run0_eq (box19941_29_gram125_run32_eq)

def box19941_29_gram125 : Tree 12 := .close 44 0x8094906292b1b98184b0b9809076b26560b49184b974817380736052653264b163b150b140b19781b671b2519041703184b021306120321074ba71bab6a760b4918487b381b380b3b0732153a6b164b153b1b671b731b031
private theorem box19941_29_gram125_checked : box19941_29_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram124_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram125_run (by decide +kernel)

private def box19941_29_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram124_right.bind (run row19941Orientation.signs 32 0x90649062605265b164b192b160b1b6a1b961b26161b0b640b630b6a761b460b491849084605264b1b6716351904184b061b0a63065206320b6a7a0b460b4918480b3605250b140b1b671b031a6306120a0b460b4b073a3b1))).map Grid.toRows)
private def box19941_29_gram126_run0 : Option (Grid 12) := box19941_29_gram126_run0Rows.map Grid.ofRows
private theorem box19941_29_gram126_run0_eq : (box19941_29_gram124_right.bind (run row19941Orientation.signs 32 0x90649062605265b164b192b160b1b6a1b961b26161b0b640b630b6a761b460b491849084605264b1b6716351904184b061b0a63065206320b6a7a0b460b4918480b3605250b140b1b671b031a6306120a0b460b4b073a3b1)) = box19941_29_gram126_run0 := by decide +kernel

private def box19941_29_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram126_run0.bind (run row19941Orientation.signs 12 0x90649062605265b164b192b160b1b6a1b961b26161b0b640))).map Grid.toRows)
private def box19941_29_gram126_run32 : Option (Grid 12) := box19941_29_gram126_run32Rows.map Grid.ofRows
private theorem box19941_29_gram126_run32_eq : (box19941_29_gram126_run0.bind (run row19941Orientation.signs 12 0x90649062605265b164b192b160b1b6a1b961b26161b0b640)) = box19941_29_gram126_run32 := by decide +kernel

private theorem box19941_29_gram126_run : box19941_29_gram124_right.bind (run row19941Orientation.signs 44 0x90649062605265b164b192b160b1b6a1b961b26161b0b640b630b6a761b460b491849084605264b1b6716351904184b061b0a63065206320b6a7a0b460b4918480b3605250b140b1b671b031a6306120a0b460b4b073a3b1) = box19941_29_gram126_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x90649062605265b164b192b160b1b6a1b961b26161b0b640b630b6a761b460b491849084605264b1b6716351904184b061b0a63065206320b6a7a0b460b4918480b3605250b140b1b671b031a6306120a0b460b4b073a3b1 box19941_29_gram126_run0_eq (box19941_29_gram126_run32_eq)

def box19941_29_gram126 : Tree 12 := .close 44 0x90649062605265b164b192b160b1b6a1b961b26161b0b640b630b6a761b460b491849084605264b1b6716351904184b061b0a63065206320b6a7a0b460b4918480b3605250b140b1b671b031a6306120a0b460b4b073a3b1
private theorem box19941_29_gram126_checked : box19941_29_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram124_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram126_run (by decide +kernel)

def box19941_29_gram124 : Tree 12 := .split 26 0x61b4653264b1b671a05184b06320612060526532a5b150b140b17031632071baa1b460b4b073b652605240b1b671b251b051b731 3 11 (-124953344986882) box19941_29_gram125 box19941_29_gram126
private theorem box19941_29_gram124_checked : box19941_29_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram120_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram124_run box19941_29_gram124_left_eq box19941_29_gram124_right_eq box19941_29_gram125_checked box19941_29_gram126_checked

def box19941_29_gram120 : Tree 12 := .split 3 0x708171baa1b4 1 11 (68702627149797) box19941_29_gram121 box19941_29_gram124
private theorem box19941_29_gram120_checked : box19941_29_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram119_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram120_run box19941_29_gram120_left_eq box19941_29_gram120_right_eq box19941_29_gram121_checked box19941_29_gram124_checked

private def box19941_29_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram119_right.bind (run row19941Orientation.signs 5 0x65326370703171baa1b4))).map Grid.toRows)
private def box19941_29_gram127_run0 : Option (Grid 12) := box19941_29_gram127_run0Rows.map Grid.ofRows
private theorem box19941_29_gram127_run0_eq : (box19941_29_gram119_right.bind (run row19941Orientation.signs 5 0x65326370703171baa1b4)) = box19941_29_gram127_run0 := by decide +kernel

private theorem box19941_29_gram127_run : box19941_29_gram119_right.bind (run row19941Orientation.signs 5 0x65326370703171baa1b4) = box19941_29_gram127_run0 :=
  box19941_29_gram127_run0_eq

private def box19941_29_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram127_run0 0 0 1 11 (68702627149797) false).map Grid.toRows)
private def box19941_29_gram127_left : Option (Grid 12) := box19941_29_gram127_leftRows.map Grid.ofRows
private theorem box19941_29_gram127_left_eq : splitChild? row19941Orientation.signs box19941_29_gram127_run0 0 0 1 11 (68702627149797) false = box19941_29_gram127_left := by decide +kernel

private def box19941_29_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram127_run0 0 0 1 11 (68702627149797) true).map Grid.toRows)
private def box19941_29_gram127_right : Option (Grid 12) := box19941_29_gram127_rightRows.map Grid.ofRows
private theorem box19941_29_gram127_right_eq : splitChild? row19941Orientation.signs box19941_29_gram127_run0 0 0 1 11 (68702627149797) true = box19941_29_gram127_right := by decide +kernel

private def box19941_29_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram127_left.bind (run row19941Orientation.signs 19 0x61b460b440b1b671703164b0612074ba71baa1b4b073b652605250b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_29_gram128_run0 : Option (Grid 12) := box19941_29_gram128_run0Rows.map Grid.ofRows
private theorem box19941_29_gram128_run0_eq : (box19941_29_gram127_left.bind (run row19941Orientation.signs 19 0x61b460b440b1b671703164b0612074ba71baa1b4b073b652605250b140b1b671b251b051b731)) = box19941_29_gram128_run0 := by decide +kernel

private theorem box19941_29_gram128_run : box19941_29_gram127_left.bind (run row19941Orientation.signs 19 0x61b460b440b1b671703164b0612074ba71baa1b4b073b652605250b140b1b671b251b051b731) = box19941_29_gram128_run0 :=
  box19941_29_gram128_run0_eq

private def box19941_29_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram128_run0 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram128_left : Option (Grid 12) := box19941_29_gram128_leftRows.map Grid.ofRows
private theorem box19941_29_gram128_left_eq : splitChild? row19941Orientation.signs box19941_29_gram128_run0 0 0 3 11 (-124953344986882) false = box19941_29_gram128_left := by decide +kernel

private def box19941_29_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram128_run0 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram128_right : Option (Grid 12) := box19941_29_gram128_rightRows.map Grid.ofRows
private theorem box19941_29_gram128_right_eq : splitChild? row19941Orientation.signs box19941_29_gram128_run0 0 0 3 11 (-124953344986882) true = box19941_29_gram128_right := by decide +kernel

private def box19941_29_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram128_left.bind (run row19941Orientation.signs 3 0xba71b7a1b731))).map Grid.toRows)
private def box19941_29_gram129_run0 : Option (Grid 12) := box19941_29_gram129_run0Rows.map Grid.ofRows
private theorem box19941_29_gram129_run0_eq : (box19941_29_gram128_left.bind (run row19941Orientation.signs 3 0xba71b7a1b731)) = box19941_29_gram129_run0 := by decide +kernel

private theorem box19941_29_gram129_run : box19941_29_gram128_left.bind (run row19941Orientation.signs 3 0xba71b7a1b731) = box19941_29_gram129_run0 :=
  box19941_29_gram129_run0_eq

def box19941_29_gram129 : Tree 12 := .close 3 0xba71b7a1b731
private theorem box19941_29_gram129_checked : box19941_29_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram129_run (by decide +kernel)

private def box19941_29_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram128_right.bind (run row19941Orientation.signs 12 0x607470b36052653274b160b150b140b1b7a1b731b0316370))).map Grid.toRows)
private def box19941_29_gram130_run0 : Option (Grid 12) := box19941_29_gram130_run0Rows.map Grid.ofRows
private theorem box19941_29_gram130_run0_eq : (box19941_29_gram128_right.bind (run row19941Orientation.signs 12 0x607470b36052653274b160b150b140b1b7a1b731b0316370)) = box19941_29_gram130_run0 := by decide +kernel

private theorem box19941_29_gram130_run : box19941_29_gram128_right.bind (run row19941Orientation.signs 12 0x607470b36052653274b160b150b140b1b7a1b731b0316370) = box19941_29_gram130_run0 :=
  box19941_29_gram130_run0_eq

def box19941_29_gram130 : Tree 12 := .close 12 0x607470b36052653274b160b150b140b1b7a1b731b0316370
private theorem box19941_29_gram130_checked : box19941_29_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram128_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram130_run (by decide +kernel)

def box19941_29_gram128 : Tree 12 := .split 19 0x61b460b440b1b671703164b0612074ba71baa1b4b073b652605250b140b1b671b251b051b731 3 11 (-124953344986882) box19941_29_gram129 box19941_29_gram130
private theorem box19941_29_gram128_checked : box19941_29_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram128_run box19941_29_gram128_left_eq box19941_29_gram128_right_eq box19941_29_gram129_checked box19941_29_gram130_checked

private def box19941_29_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram127_right.bind (run row19941Orientation.signs 32 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a1637161b4b6546152653264b1b6a1637161b4b6546152653264b1b6a16371637061b460b46152653264b1b6a1b671637060b461526532a6b1b671637061b460b461526052653250b140b1b671703164b06370612071baa1b460b4b073b652605254b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_29_gram131_run0 : Option (Grid 12) := box19941_29_gram131_run0Rows.map Grid.ofRows
private theorem box19941_29_gram131_run0_eq : (box19941_29_gram127_right.bind (run row19941Orientation.signs 32 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a1637161b4b6546152653264b1b6a1637161b4b6546152653264b1b6a16371637061b460b46152653264b1b6a1b671637060b461526532a6b1b671637061b460b461526052653250b140b1b671703164b06370612071baa1b460b4b073b652605254b150b140b1b671b251b731b031)) = box19941_29_gram131_run0 := by decide +kernel

private def box19941_29_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram131_run0.bind (run row19941Orientation.signs 32 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a1637161b4b6546152653264b1b6a1637161b4b6546152653264b1b6a16371637061b460b46152653264b1b6a1b671))).map Grid.toRows)
private def box19941_29_gram131_run32 : Option (Grid 12) := box19941_29_gram131_run32Rows.map Grid.ofRows
private theorem box19941_29_gram131_run32_eq : (box19941_29_gram131_run0.bind (run row19941Orientation.signs 32 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a1637161b4b6546152653264b1b6a1637161b4b6546152653264b1b6a16371637061b460b46152653264b1b6a1b671)) = box19941_29_gram131_run32 := by decide +kernel

private def box19941_29_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram131_run32.bind (run row19941Orientation.signs 32 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130))).map Grid.toRows)
private def box19941_29_gram131_run64 : Option (Grid 12) := box19941_29_gram131_run64Rows.map Grid.ofRows
private theorem box19941_29_gram131_run64_eq : (box19941_29_gram131_run32.bind (run row19941Orientation.signs 32 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130)) = box19941_29_gram131_run64 := by decide +kernel

private def box19941_29_gram131_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram131_run64.bind (run row19941Orientation.signs 27 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5))).map Grid.toRows)
private def box19941_29_gram131_run96 : Option (Grid 12) := box19941_29_gram131_run96Rows.map Grid.ofRows
private theorem box19941_29_gram131_run96_eq : (box19941_29_gram131_run64.bind (run row19941Orientation.signs 27 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5)) = box19941_29_gram131_run96 := by decide +kernel

private theorem box19941_29_gram131_run : box19941_29_gram127_right.bind (run row19941Orientation.signs 123 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a1637161b4b6546152653264b1b6a1637161b4b6546152653264b1b6a16371637061b460b46152653264b1b6a1b671637060b461526532a6b1b671637061b460b461526052653250b140b1b671703164b06370612071baa1b460b4b073b652605254b150b140b1b671b251b731b031) = box19941_29_gram131_run96 :=
  run_from_eq row19941Orientation.signs 32 91 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a1637161b4b6546152653264b1b6a1637161b4b6546152653264b1b6a16371637061b460b46152653264b1b6a1b671637060b461526532a6b1b671637061b460b461526052653250b140b1b671703164b06370612071baa1b460b4b073b652605254b150b140b1b671b251b731b031 box19941_29_gram131_run0_eq (run_from_eq row19941Orientation.signs 32 59 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a1637161b4b6546152653264b1b6a1637161b4b6546152653264b1b6a16371637061b460b46152653264b1b6a1b671 box19941_29_gram131_run32_eq (run_from_eq row19941Orientation.signs 32 27 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130 box19941_29_gram131_run64_eq (box19941_29_gram131_run96_eq)))

private def box19941_29_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram131_run96 0 0 3 11 (-124953344986882) false).map Grid.toRows)
private def box19941_29_gram131_left : Option (Grid 12) := box19941_29_gram131_leftRows.map Grid.ofRows
private theorem box19941_29_gram131_left_eq : splitChild? row19941Orientation.signs box19941_29_gram131_run96 0 0 3 11 (-124953344986882) false = box19941_29_gram131_left := by decide +kernel

private def box19941_29_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram131_run96 0 0 3 11 (-124953344986882) true).map Grid.toRows)
private def box19941_29_gram131_right : Option (Grid 12) := box19941_29_gram131_rightRows.map Grid.ofRows
private theorem box19941_29_gram131_right_eq : splitChild? row19941Orientation.signs box19941_29_gram131_run96 0 0 3 11 (-124953344986882) true = box19941_29_gram131_right := by decide +kernel

private def box19941_29_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram131_left.bind (run row19941Orientation.signs 28 0x536265b163b1b6a1b671a6715361b741321074ba71ba7496637561b4215353626152653275b164b1b7a1b6a1b67163715361b73121303210))).map Grid.toRows)
private def box19941_29_gram132_run0 : Option (Grid 12) := box19941_29_gram132_run0Rows.map Grid.ofRows
private theorem box19941_29_gram132_run0_eq : (box19941_29_gram131_left.bind (run row19941Orientation.signs 28 0x536265b163b1b6a1b671a6715361b741321074ba71ba7496637561b4215353626152653275b164b1b7a1b6a1b67163715361b73121303210)) = box19941_29_gram132_run0 := by decide +kernel

private theorem box19941_29_gram132_run : box19941_29_gram131_left.bind (run row19941Orientation.signs 28 0x536265b163b1b6a1b671a6715361b741321074ba71ba7496637561b4215353626152653275b164b1b7a1b6a1b67163715361b73121303210) = box19941_29_gram132_run0 :=
  box19941_29_gram132_run0_eq

def box19941_29_gram132 : Tree 12 := .close 28 0x536265b163b1b6a1b671a6715361b741321074ba71ba7496637561b4215353626152653275b164b1b7a1b6a1b67163715361b73121303210
private theorem box19941_29_gram132_checked : box19941_29_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram132_run (by decide +kernel)

private def box19941_29_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram131_right.bind (run row19941Orientation.signs 13 0x605265b160b1b6a1a67161b4b063b65353626152653263b03210))).map Grid.toRows)
private def box19941_29_gram133_run0 : Option (Grid 12) := box19941_29_gram133_run0Rows.map Grid.ofRows
private theorem box19941_29_gram133_run0_eq : (box19941_29_gram131_right.bind (run row19941Orientation.signs 13 0x605265b160b1b6a1a67161b4b063b65353626152653263b03210)) = box19941_29_gram133_run0 := by decide +kernel

private theorem box19941_29_gram133_run : box19941_29_gram131_right.bind (run row19941Orientation.signs 13 0x605265b160b1b6a1a67161b4b063b65353626152653263b03210) = box19941_29_gram133_run0 :=
  box19941_29_gram133_run0_eq

def box19941_29_gram133 : Tree 12 := .close 13 0x605265b160b1b6a1a67161b4b063b65353626152653263b03210
private theorem box19941_29_gram133_checked : box19941_29_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram133_run (by decide +kernel)

def box19941_29_gram131 : Tree 12 := .split 123 0x21b5b26561b4b65453626152653264b1b6a16371b0512130321021b5b26561b4b654536250626152653264b1b6a163712130321021b5b26561b460b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a163712130321021b5b26561b4b6546152653264b1b6a1637161b4b6546152653264b1b6a1637161b4b6546152653264b1b6a16371637061b460b46152653264b1b6a1b671637060b461526532a6b1b671637061b460b461526052653250b140b1b671703164b06370612071baa1b460b4b073b652605254b150b140b1b671b251b731b031 3 11 (-124953344986882) box19941_29_gram132 box19941_29_gram133
private theorem box19941_29_gram131_checked : box19941_29_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram127_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram131_run box19941_29_gram131_left_eq box19941_29_gram131_right_eq box19941_29_gram132_checked box19941_29_gram133_checked

def box19941_29_gram127 : Tree 12 := .split 5 0x65326370703171baa1b4 1 11 (68702627149797) box19941_29_gram128 box19941_29_gram131
private theorem box19941_29_gram127_checked : box19941_29_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram127_run box19941_29_gram127_left_eq box19941_29_gram127_right_eq box19941_29_gram128_checked box19941_29_gram131_checked

def box19941_29_gram119 : Tree 12 := .split 11 0x657161206153605250b16571b073708181b3b731b031 4 11 (63077555366089) box19941_29_gram120 box19941_29_gram127
private theorem box19941_29_gram119_checked : box19941_29_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram111_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram119_run box19941_29_gram119_left_eq box19941_29_gram119_right_eq box19941_29_gram120_checked box19941_29_gram127_checked

def box19941_29_gram111 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (63077555366089) box19941_29_gram112 box19941_29_gram119
theorem box19941_29_gram111_checked : box19941_29_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram101_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram111_run box19941_29_gram111_left_eq box19941_29_gram111_right_eq box19941_29_gram112_checked box19941_29_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
