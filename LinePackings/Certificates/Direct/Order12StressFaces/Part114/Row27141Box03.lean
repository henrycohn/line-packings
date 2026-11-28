module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27141_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27141_3_start : Option (Grid 12) := box27141_3_startRows.map Grid.ofRows
private theorem box27141_3_start_eq : (some (angleStart row27141Pattern row27141Cuts (204896190859312, 205265626766245))) = box27141_3_start := by decide +kernel

private def box27141_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_start.bind (run row27141Orientation.signs 11 0x86722130321054a3a04376a298b1b041904121303210))).map Grid.toRows)
private def box27141_3_gram0_run0 : Option (Grid 12) := box27141_3_gram0_run0Rows.map Grid.ofRows
private theorem box27141_3_gram0_run0_eq : (box27141_3_start.bind (run row27141Orientation.signs 11 0x86722130321054a3a04376a298b1b041904121303210)) = box27141_3_gram0_run0 := by decide +kernel

private theorem box27141_3_gram0_run : box27141_3_start.bind (run row27141Orientation.signs 11 0x86722130321054a3a04376a298b1b041904121303210) = box27141_3_gram0_run0 :=
  box27141_3_gram0_run0_eq

private def box27141_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram0_run0 0 0 1 6 (113378073571005) false).map Grid.toRows)
private def box27141_3_gram0_left : Option (Grid 12) := box27141_3_gram0_leftRows.map Grid.ofRows
private theorem box27141_3_gram0_left_eq : splitChild? row27141Orientation.signs box27141_3_gram0_run0 0 0 1 6 (113378073571005) false = box27141_3_gram0_left := by decide +kernel

private def box27141_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram0_run0 0 0 1 6 (113378073571005) true).map Grid.toRows)
private def box27141_3_gram0_right : Option (Grid 12) := box27141_3_gram0_rightRows.map Grid.ofRows
private theorem box27141_3_gram0_right_eq : splitChild? row27141Orientation.signs box27141_3_gram0_run0 0 0 1 6 (113378073571005) true = box27141_3_gram0_right := by decide +kernel

private def box27141_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram0_left.bind (run row27141Orientation.signs 1 0xa165))).map Grid.toRows)
private def box27141_3_gram1_run0 : Option (Grid 12) := box27141_3_gram1_run0Rows.map Grid.ofRows
private theorem box27141_3_gram1_run0_eq : (box27141_3_gram0_left.bind (run row27141Orientation.signs 1 0xa165)) = box27141_3_gram1_run0 := by decide +kernel

private theorem box27141_3_gram1_run : box27141_3_gram0_left.bind (run row27141Orientation.signs 1 0xa165) = box27141_3_gram1_run0 :=
  box27141_3_gram1_run0_eq

private def box27141_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram1_run0 0 0 4 6 (-77246138143400) false).map Grid.toRows)
private def box27141_3_gram1_left : Option (Grid 12) := box27141_3_gram1_leftRows.map Grid.ofRows
private theorem box27141_3_gram1_left_eq : splitChild? row27141Orientation.signs box27141_3_gram1_run0 0 0 4 6 (-77246138143400) false = box27141_3_gram1_left := by decide +kernel

private def box27141_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram1_run0 0 0 4 6 (-77246138143400) true).map Grid.toRows)
private def box27141_3_gram1_right : Option (Grid 12) := box27141_3_gram1_rightRows.map Grid.ofRows
private theorem box27141_3_gram1_right_eq : splitChild? row27141Orientation.signs box27141_3_gram1_run0 0 0 4 6 (-77246138143400) true = box27141_3_gram1_right := by decide +kernel

private def box27141_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram1_left.bind (run row27141Orientation.signs 14 0x6394546364a993a66394a96464a993a4a964865364a963a4a694a964))).map Grid.toRows)
private def box27141_3_gram2_run0 : Option (Grid 12) := box27141_3_gram2_run0Rows.map Grid.ofRows
private theorem box27141_3_gram2_run0_eq : (box27141_3_gram1_left.bind (run row27141Orientation.signs 14 0x6394546364a993a66394a96464a993a4a964865364a963a4a694a964)) = box27141_3_gram2_run0 := by decide +kernel

private theorem box27141_3_gram2_run : box27141_3_gram1_left.bind (run row27141Orientation.signs 14 0x6394546364a993a66394a96464a993a4a964865364a963a4a694a964) = box27141_3_gram2_run0 :=
  box27141_3_gram2_run0_eq

private def box27141_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram2_run0 0 0 1 6 (67434296973385) false).map Grid.toRows)
private def box27141_3_gram2_left : Option (Grid 12) := box27141_3_gram2_leftRows.map Grid.ofRows
private theorem box27141_3_gram2_left_eq : splitChild? row27141Orientation.signs box27141_3_gram2_run0 0 0 1 6 (67434296973385) false = box27141_3_gram2_left := by decide +kernel

private def box27141_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram2_run0 0 0 1 6 (67434296973385) true).map Grid.toRows)
private def box27141_3_gram2_right : Option (Grid 12) := box27141_3_gram2_rightRows.map Grid.ofRows
private theorem box27141_3_gram2_right_eq : splitChild? row27141Orientation.signs box27141_3_gram2_run0 0 0 1 6 (67434296973385) true = box27141_3_gram2_right := by decide +kernel

private def box27141_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_3_gram3_run0 : Option (Grid 12) := box27141_3_gram3_run0Rows.map Grid.ofRows
private theorem box27141_3_gram3_run0_eq : (box27141_3_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_3_gram3_run0 := by decide +kernel

private theorem box27141_3_gram3_run : box27141_3_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_3_gram3_run0 :=
  box27141_3_gram3_run0_eq

def box27141_3_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_3_gram3_checked : box27141_3_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram3_run (by decide +kernel)

private def box27141_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram2_right.bind (run row27141Orientation.signs 19 0x649090a690a460a2a062a287a86182618653854184a68691a86186b1a04186b9a163b6916031))).map Grid.toRows)
private def box27141_3_gram4_run0 : Option (Grid 12) := box27141_3_gram4_run0Rows.map Grid.ofRows
private theorem box27141_3_gram4_run0_eq : (box27141_3_gram2_right.bind (run row27141Orientation.signs 19 0x649090a690a460a2a062a287a86182618653854184a68691a86186b1a04186b9a163b6916031)) = box27141_3_gram4_run0 := by decide +kernel

private theorem box27141_3_gram4_run : box27141_3_gram2_right.bind (run row27141Orientation.signs 19 0x649090a690a460a2a062a287a86182618653854184a68691a86186b1a04186b9a163b6916031) = box27141_3_gram4_run0 :=
  box27141_3_gram4_run0_eq

def box27141_3_gram4 : Tree 12 := .close 19 0x649090a690a460a2a062a287a86182618653854184a68691a86186b1a04186b9a163b6916031
private theorem box27141_3_gram4_checked : box27141_3_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram4_run (by decide +kernel)

def box27141_3_gram2 : Tree 12 := .split 14 0x6394546364a993a66394a96464a993a4a964865364a963a4a694a964 1 6 (67434296973385) box27141_3_gram3 box27141_3_gram4
private theorem box27141_3_gram2_checked : box27141_3_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram2_run box27141_3_gram2_left_eq box27141_3_gram2_right_eq box27141_3_gram3_checked box27141_3_gram4_checked

private theorem box27141_3_gram5_run : box27141_3_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_3_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_3_gram1_right

private def box27141_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram1_right 0 0 1 6 (67434296973385) false).map Grid.toRows)
private def box27141_3_gram5_left : Option (Grid 12) := box27141_3_gram5_leftRows.map Grid.ofRows
private theorem box27141_3_gram5_left_eq : splitChild? row27141Orientation.signs box27141_3_gram1_right 0 0 1 6 (67434296973385) false = box27141_3_gram5_left := by decide +kernel

private def box27141_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram1_right 0 0 1 6 (67434296973385) true).map Grid.toRows)
private def box27141_3_gram5_right : Option (Grid 12) := box27141_3_gram5_rightRows.map Grid.ofRows
private theorem box27141_3_gram5_right_eq : splitChild? row27141Orientation.signs box27141_3_gram1_right 0 0 1 6 (67434296973385) true = box27141_3_gram5_right := by decide +kernel

private def box27141_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram5_left.bind (run row27141Orientation.signs 2 0xb165b691))).map Grid.toRows)
private def box27141_3_gram6_run0 : Option (Grid 12) := box27141_3_gram6_run0Rows.map Grid.ofRows
private theorem box27141_3_gram6_run0_eq : (box27141_3_gram5_left.bind (run row27141Orientation.signs 2 0xb165b691)) = box27141_3_gram6_run0 := by decide +kernel

private theorem box27141_3_gram6_run : box27141_3_gram5_left.bind (run row27141Orientation.signs 2 0xb165b691) = box27141_3_gram6_run0 :=
  box27141_3_gram6_run0_eq

def box27141_3_gram6 : Tree 12 := .close 2 0xb165b691
private theorem box27141_3_gram6_checked : box27141_3_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram6_run (by decide +kernel)

private def box27141_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram5_right.bind (run row27141Orientation.signs 4 0x86b186b9b691b651))).map Grid.toRows)
private def box27141_3_gram7_run0 : Option (Grid 12) := box27141_3_gram7_run0Rows.map Grid.ofRows
private theorem box27141_3_gram7_run0_eq : (box27141_3_gram5_right.bind (run row27141Orientation.signs 4 0x86b186b9b691b651)) = box27141_3_gram7_run0 := by decide +kernel

private theorem box27141_3_gram7_run : box27141_3_gram5_right.bind (run row27141Orientation.signs 4 0x86b186b9b691b651) = box27141_3_gram7_run0 :=
  box27141_3_gram7_run0_eq

private def box27141_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram7_run0 0 0 4 6 (-47037201650021) false).map Grid.toRows)
private def box27141_3_gram7_left : Option (Grid 12) := box27141_3_gram7_leftRows.map Grid.ofRows
private theorem box27141_3_gram7_left_eq : splitChild? row27141Orientation.signs box27141_3_gram7_run0 0 0 4 6 (-47037201650021) false = box27141_3_gram7_left := by decide +kernel

private def box27141_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram7_run0 0 0 4 6 (-47037201650021) true).map Grid.toRows)
private def box27141_3_gram7_right : Option (Grid 12) := box27141_3_gram7_rightRows.map Grid.ofRows
private theorem box27141_3_gram7_right_eq : splitChild? row27141Orientation.signs box27141_3_gram7_run0 0 0 4 6 (-47037201650021) true = box27141_3_gram7_right := by decide +kernel

private def box27141_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram7_left.bind (run row27141Orientation.signs 32 0xb1a6ba96a196a6b561b5b6a5b165a165b691a691ba61a961ba41a940a196b16590848064865398b18691b461b6518541a0418041a94084a6a196b1a560949084a891a94084a6ba969084546398b186b1b6918091b481b651603184a6b1a590a4639463a1a891ba61a041a19693a463a4a194a964a164))).map Grid.toRows)
private def box27141_3_gram8_run0 : Option (Grid 12) := box27141_3_gram8_run0Rows.map Grid.ofRows
private theorem box27141_3_gram8_run0_eq : (box27141_3_gram7_left.bind (run row27141Orientation.signs 32 0xb1a6ba96a196a6b561b5b6a5b165a165b691a691ba61a961ba41a940a196b16590848064865398b18691b461b6518541a0418041a94084a6a196b1a560949084a891a94084a6ba969084546398b186b1b6918091b481b651603184a6b1a590a4639463a1a891ba61a041a19693a463a4a194a964a164)) = box27141_3_gram8_run0 := by decide +kernel

private def box27141_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram8_run0.bind (run row27141Orientation.signs 27 0xb1a6ba96a196a6b561b5b6a5b165a165b691a691ba61a961ba41a940a196b16590848064865398b18691b461b6518541a0418041a940))).map Grid.toRows)
private def box27141_3_gram8_run32 : Option (Grid 12) := box27141_3_gram8_run32Rows.map Grid.ofRows
private theorem box27141_3_gram8_run32_eq : (box27141_3_gram8_run0.bind (run row27141Orientation.signs 27 0xb1a6ba96a196a6b561b5b6a5b165a165b691a691ba61a961ba41a940a196b16590848064865398b18691b461b6518541a0418041a940)) = box27141_3_gram8_run32 := by decide +kernel

private theorem box27141_3_gram8_run : box27141_3_gram7_left.bind (run row27141Orientation.signs 59 0xb1a6ba96a196a6b561b5b6a5b165a165b691a691ba61a961ba41a940a196b16590848064865398b18691b461b6518541a0418041a94084a6a196b1a560949084a891a94084a6ba969084546398b186b1b6918091b481b651603184a6b1a590a4639463a1a891ba61a041a19693a463a4a194a964a164) = box27141_3_gram8_run32 :=
  run_from_eq row27141Orientation.signs 32 27 0xb1a6ba96a196a6b561b5b6a5b165a165b691a691ba61a961ba41a940a196b16590848064865398b18691b461b6518541a0418041a94084a6a196b1a560949084a891a94084a6ba969084546398b186b1b6918091b481b651603184a6b1a590a4639463a1a891ba61a041a19693a463a4a194a964a164 box27141_3_gram8_run0_eq (box27141_3_gram8_run32_eq)

def box27141_3_gram8 : Tree 12 := .close 59 0xb1a6ba96a196a6b561b5b6a5b165a165b691a691ba61a961ba41a940a196b16590848064865398b18691b461b6518541a0418041a94084a6a196b1a560949084a891a94084a6ba969084546398b186b1b6918091b481b651603184a6b1a590a4639463a1a891ba61a041a19693a463a4a194a964a164
private theorem box27141_3_gram8_checked : box27141_3_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram8_run (by decide +kernel)

private def box27141_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram7_right.bind (run row27141Orientation.signs 8 0xba81ba61a861ba41a864a164b4618461))).map Grid.toRows)
private def box27141_3_gram9_run0 : Option (Grid 12) := box27141_3_gram9_run0Rows.map Grid.ofRows
private theorem box27141_3_gram9_run0_eq : (box27141_3_gram7_right.bind (run row27141Orientation.signs 8 0xba81ba61a861ba41a864a164b4618461)) = box27141_3_gram9_run0 := by decide +kernel

private theorem box27141_3_gram9_run : box27141_3_gram7_right.bind (run row27141Orientation.signs 8 0xba81ba61a861ba41a864a164b4618461) = box27141_3_gram9_run0 :=
  box27141_3_gram9_run0_eq

def box27141_3_gram9 : Tree 12 := .close 8 0xba81ba61a861ba41a864a164b4618461
private theorem box27141_3_gram9_checked : box27141_3_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram9_run (by decide +kernel)

def box27141_3_gram7 : Tree 12 := .split 4 0x86b186b9b691b651 4 6 (-47037201650021) box27141_3_gram8 box27141_3_gram9
private theorem box27141_3_gram7_checked : box27141_3_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram7_run box27141_3_gram7_left_eq box27141_3_gram7_right_eq box27141_3_gram8_checked box27141_3_gram9_checked

def box27141_3_gram5 : Tree 12 := .split 0 0x0 1 6 (67434296973385) box27141_3_gram6 box27141_3_gram7
private theorem box27141_3_gram5_checked : box27141_3_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram5_run box27141_3_gram5_left_eq box27141_3_gram5_right_eq box27141_3_gram6_checked box27141_3_gram7_checked

def box27141_3_gram1 : Tree 12 := .split 1 0xa165 4 6 (-77246138143400) box27141_3_gram2 box27141_3_gram5
private theorem box27141_3_gram1_checked : box27141_3_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram1_run box27141_3_gram1_left_eq box27141_3_gram1_right_eq box27141_3_gram2_checked box27141_3_gram5_checked

private def box27141_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram0_right.bind (run row27141Orientation.signs 3 0x86b9b6916041))).map Grid.toRows)
private def box27141_3_gram10_run0 : Option (Grid 12) := box27141_3_gram10_run0Rows.map Grid.ofRows
private theorem box27141_3_gram10_run0_eq : (box27141_3_gram0_right.bind (run row27141Orientation.signs 3 0x86b9b6916041)) = box27141_3_gram10_run0 := by decide +kernel

private theorem box27141_3_gram10_run : box27141_3_gram0_right.bind (run row27141Orientation.signs 3 0x86b9b6916041) = box27141_3_gram10_run0 :=
  box27141_3_gram10_run0_eq

private def box27141_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram10_run0 0 0 4 6 (-77246138143400) false).map Grid.toRows)
private def box27141_3_gram10_left : Option (Grid 12) := box27141_3_gram10_leftRows.map Grid.ofRows
private theorem box27141_3_gram10_left_eq : splitChild? row27141Orientation.signs box27141_3_gram10_run0 0 0 4 6 (-77246138143400) false = box27141_3_gram10_left := by decide +kernel

private def box27141_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram10_run0 0 0 4 6 (-77246138143400) true).map Grid.toRows)
private def box27141_3_gram10_right : Option (Grid 12) := box27141_3_gram10_rightRows.map Grid.ofRows
private theorem box27141_3_gram10_right_eq : splitChild? row27141Orientation.signs box27141_3_gram10_run0 0 0 4 6 (-77246138143400) true = box27141_3_gram10_right := by decide +kernel

private def box27141_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram10_left.bind (run row27141Orientation.signs 2 0x63a46041))).map Grid.toRows)
private def box27141_3_gram11_run0 : Option (Grid 12) := box27141_3_gram11_run0Rows.map Grid.ofRows
private theorem box27141_3_gram11_run0_eq : (box27141_3_gram10_left.bind (run row27141Orientation.signs 2 0x63a46041)) = box27141_3_gram11_run0 := by decide +kernel

private theorem box27141_3_gram11_run : box27141_3_gram10_left.bind (run row27141Orientation.signs 2 0x63a46041) = box27141_3_gram11_run0 :=
  box27141_3_gram11_run0_eq

private def box27141_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram11_run0 0 0 1 6 (142629383296375) false).map Grid.toRows)
private def box27141_3_gram11_left : Option (Grid 12) := box27141_3_gram11_leftRows.map Grid.ofRows
private theorem box27141_3_gram11_left_eq : splitChild? row27141Orientation.signs box27141_3_gram11_run0 0 0 1 6 (142629383296375) false = box27141_3_gram11_left := by decide +kernel

private def box27141_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram11_run0 0 0 1 6 (142629383296375) true).map Grid.toRows)
private def box27141_3_gram11_right : Option (Grid 12) := box27141_3_gram11_rightRows.map Grid.ofRows
private theorem box27141_3_gram11_right_eq : splitChild? row27141Orientation.signs box27141_3_gram11_run0 0 0 1 6 (142629383296375) true = box27141_3_gram11_right := by decide +kernel

private def box27141_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram11_left.bind (run row27141Orientation.signs 1 0x8631))).map Grid.toRows)
private def box27141_3_gram12_run0 : Option (Grid 12) := box27141_3_gram12_run0Rows.map Grid.ofRows
private theorem box27141_3_gram12_run0_eq : (box27141_3_gram11_left.bind (run row27141Orientation.signs 1 0x8631)) = box27141_3_gram12_run0 := by decide +kernel

private theorem box27141_3_gram12_run : box27141_3_gram11_left.bind (run row27141Orientation.signs 1 0x8631) = box27141_3_gram12_run0 :=
  box27141_3_gram12_run0_eq

private def box27141_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram12_run0 0 0 4 6 (-105996733651983) false).map Grid.toRows)
private def box27141_3_gram12_left : Option (Grid 12) := box27141_3_gram12_leftRows.map Grid.ofRows
private theorem box27141_3_gram12_left_eq : splitChild? row27141Orientation.signs box27141_3_gram12_run0 0 0 4 6 (-105996733651983) false = box27141_3_gram12_left := by decide +kernel

private def box27141_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram12_run0 0 0 4 6 (-105996733651983) true).map Grid.toRows)
private def box27141_3_gram12_right : Option (Grid 12) := box27141_3_gram12_rightRows.map Grid.ofRows
private theorem box27141_3_gram12_right_eq : splitChild? row27141Orientation.signs box27141_3_gram12_run0 0 0 4 6 (-105996733651983) true = box27141_3_gram12_right := by decide +kernel

private def box27141_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram12_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_3_gram13_run0 : Option (Grid 12) := box27141_3_gram13_run0Rows.map Grid.ofRows
private theorem box27141_3_gram13_run0_eq : (box27141_3_gram12_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_3_gram13_run0 := by decide +kernel

private theorem box27141_3_gram13_run : box27141_3_gram12_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_3_gram13_run0 :=
  box27141_3_gram13_run0_eq

def box27141_3_gram13 : Tree 12 := .close 1 0x6041
private theorem box27141_3_gram13_checked : box27141_3_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram13_run (by decide +kernel)

private def box27141_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram12_right.bind (run row27141Orientation.signs 17 0xa062a287a89182618694a9648463a65384a6869463948493a891a04193a4a964a164))).map Grid.toRows)
private def box27141_3_gram14_run0 : Option (Grid 12) := box27141_3_gram14_run0Rows.map Grid.ofRows
private theorem box27141_3_gram14_run0_eq : (box27141_3_gram12_right.bind (run row27141Orientation.signs 17 0xa062a287a89182618694a9648463a65384a6869463948493a891a04193a4a964a164)) = box27141_3_gram14_run0 := by decide +kernel

private theorem box27141_3_gram14_run : box27141_3_gram12_right.bind (run row27141Orientation.signs 17 0xa062a287a89182618694a9648463a65384a6869463948493a891a04193a4a964a164) = box27141_3_gram14_run0 :=
  box27141_3_gram14_run0_eq

def box27141_3_gram14 : Tree 12 := .close 17 0xa062a287a89182618694a9648463a65384a6869463948493a891a04193a4a964a164
private theorem box27141_3_gram14_checked : box27141_3_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram14_run (by decide +kernel)

def box27141_3_gram12 : Tree 12 := .split 1 0x8631 4 6 (-105996733651983) box27141_3_gram13 box27141_3_gram14
private theorem box27141_3_gram12_checked : box27141_3_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram12_run box27141_3_gram12_left_eq box27141_3_gram12_right_eq box27141_3_gram13_checked box27141_3_gram14_checked

private def box27141_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram11_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_3_gram15_run0 : Option (Grid 12) := box27141_3_gram15_run0Rows.map Grid.ofRows
private theorem box27141_3_gram15_run0_eq : (box27141_3_gram11_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_3_gram15_run0 := by decide +kernel

private theorem box27141_3_gram15_run : box27141_3_gram11_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_3_gram15_run0 :=
  box27141_3_gram15_run0_eq

def box27141_3_gram15 : Tree 12 := .close 1 0x6041
private theorem box27141_3_gram15_checked : box27141_3_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram15_run (by decide +kernel)

def box27141_3_gram11 : Tree 12 := .split 2 0x63a46041 1 6 (142629383296375) box27141_3_gram12 box27141_3_gram15
private theorem box27141_3_gram11_checked : box27141_3_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram11_run box27141_3_gram11_left_eq box27141_3_gram11_right_eq box27141_3_gram12_checked box27141_3_gram15_checked

private theorem box27141_3_gram16_run : box27141_3_gram10_right.bind (run row27141Orientation.signs 0 0x0) = box27141_3_gram10_right :=
  run_from_zero row27141Orientation.signs 0 box27141_3_gram10_right

private def box27141_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram10_right 0 0 1 6 (159321850168625) false).map Grid.toRows)
private def box27141_3_gram16_left : Option (Grid 12) := box27141_3_gram16_leftRows.map Grid.ofRows
private theorem box27141_3_gram16_left_eq : splitChild? row27141Orientation.signs box27141_3_gram10_right 0 0 1 6 (159321850168625) false = box27141_3_gram16_left := by decide +kernel

private def box27141_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram10_right 0 0 1 6 (159321850168625) true).map Grid.toRows)
private def box27141_3_gram16_right : Option (Grid 12) := box27141_3_gram16_rightRows.map Grid.ofRows
private theorem box27141_3_gram16_right_eq : splitChild? row27141Orientation.signs box27141_3_gram10_right 0 0 1 6 (159321850168625) true = box27141_3_gram16_right := by decide +kernel

private theorem box27141_3_gram17_run : box27141_3_gram16_left.bind (run row27141Orientation.signs 0 0x0) = box27141_3_gram16_left :=
  run_from_zero row27141Orientation.signs 0 box27141_3_gram16_left

private def box27141_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram16_left 0 0 4 6 (-47037201650021) false).map Grid.toRows)
private def box27141_3_gram17_left : Option (Grid 12) := box27141_3_gram17_leftRows.map Grid.ofRows
private theorem box27141_3_gram17_left_eq : splitChild? row27141Orientation.signs box27141_3_gram16_left 0 0 4 6 (-47037201650021) false = box27141_3_gram17_left := by decide +kernel

private def box27141_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram16_left 0 0 4 6 (-47037201650021) true).map Grid.toRows)
private def box27141_3_gram17_right : Option (Grid 12) := box27141_3_gram17_rightRows.map Grid.ofRows
private theorem box27141_3_gram17_right_eq : splitChild? row27141Orientation.signs box27141_3_gram16_left 0 0 4 6 (-47037201650021) true = box27141_3_gram17_right := by decide +kernel

private def box27141_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram17_left.bind (run row27141Orientation.signs 3 0x93a463a4a964))).map Grid.toRows)
private def box27141_3_gram18_run0 : Option (Grid 12) := box27141_3_gram18_run0Rows.map Grid.ofRows
private theorem box27141_3_gram18_run0_eq : (box27141_3_gram17_left.bind (run row27141Orientation.signs 3 0x93a463a4a964)) = box27141_3_gram18_run0 := by decide +kernel

private theorem box27141_3_gram18_run : box27141_3_gram17_left.bind (run row27141Orientation.signs 3 0x93a463a4a964) = box27141_3_gram18_run0 :=
  box27141_3_gram18_run0_eq

private def box27141_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram18_run0 0 0 1 6 (136349961869815) false).map Grid.toRows)
private def box27141_3_gram18_left : Option (Grid 12) := box27141_3_gram18_leftRows.map Grid.ofRows
private theorem box27141_3_gram18_left_eq : splitChild? row27141Orientation.signs box27141_3_gram18_run0 0 0 1 6 (136349961869815) false = box27141_3_gram18_left := by decide +kernel

private def box27141_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram18_run0 0 0 1 6 (136349961869815) true).map Grid.toRows)
private def box27141_3_gram18_right : Option (Grid 12) := box27141_3_gram18_rightRows.map Grid.ofRows
private theorem box27141_3_gram18_right_eq : splitChild? row27141Orientation.signs box27141_3_gram18_run0 0 0 1 6 (136349961869815) true = box27141_3_gram18_right := by decide +kernel

private theorem box27141_3_gram19_run : box27141_3_gram18_left.bind (run row27141Orientation.signs 0 0x0) = box27141_3_gram18_left :=
  run_from_zero row27141Orientation.signs 0 box27141_3_gram18_left

private def box27141_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram18_left 0 0 4 6 (-62141669896711) false).map Grid.toRows)
private def box27141_3_gram19_left : Option (Grid 12) := box27141_3_gram19_leftRows.map Grid.ofRows
private theorem box27141_3_gram19_left_eq : splitChild? row27141Orientation.signs box27141_3_gram18_left 0 0 4 6 (-62141669896711) false = box27141_3_gram19_left := by decide +kernel

private def box27141_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram18_left 0 0 4 6 (-62141669896711) true).map Grid.toRows)
private def box27141_3_gram19_right : Option (Grid 12) := box27141_3_gram19_rightRows.map Grid.ofRows
private theorem box27141_3_gram19_right_eq : splitChild? row27141Orientation.signs box27141_3_gram18_left 0 0 4 6 (-62141669896711) true = box27141_3_gram19_right := by decide +kernel

private def box27141_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram19_left.bind (run row27141Orientation.signs 32 0xa63232a0a28732a6a653a062a89182618631984063408430a287869480946094a96490648463a6539043a8918261863163408694a194a964a36493648493a653603193a463a46394a964))).map Grid.toRows)
private def box27141_3_gram20_run0 : Option (Grid 12) := box27141_3_gram20_run0Rows.map Grid.ofRows
private theorem box27141_3_gram20_run0_eq : (box27141_3_gram19_left.bind (run row27141Orientation.signs 32 0xa63232a0a28732a6a653a062a89182618631984063408430a287869480946094a96490648463a6539043a8918261863163408694a194a964a36493648493a653603193a463a46394a964)) = box27141_3_gram20_run0 := by decide +kernel

private def box27141_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram20_run0.bind (run row27141Orientation.signs 5 0xa63232a0a28732a6a653))).map Grid.toRows)
private def box27141_3_gram20_run32 : Option (Grid 12) := box27141_3_gram20_run32Rows.map Grid.ofRows
private theorem box27141_3_gram20_run32_eq : (box27141_3_gram20_run0.bind (run row27141Orientation.signs 5 0xa63232a0a28732a6a653)) = box27141_3_gram20_run32 := by decide +kernel

private theorem box27141_3_gram20_run : box27141_3_gram19_left.bind (run row27141Orientation.signs 37 0xa63232a0a28732a6a653a062a89182618631984063408430a287869480946094a96490648463a6539043a8918261863163408694a194a964a36493648493a653603193a463a46394a964) = box27141_3_gram20_run32 :=
  run_from_eq row27141Orientation.signs 32 5 0xa63232a0a28732a6a653a062a89182618631984063408430a287869480946094a96490648463a6539043a8918261863163408694a194a964a36493648493a653603193a463a46394a964 box27141_3_gram20_run0_eq (box27141_3_gram20_run32_eq)

def box27141_3_gram20 : Tree 12 := .close 37 0xa63232a0a28732a6a653a062a89182618631984063408430a287869480946094a96490648463a6539043a8918261863163408694a194a964a36493648493a653603193a463a46394a964
private theorem box27141_3_gram20_checked : box27141_3_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram20_run (by decide +kernel)

private def box27141_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram19_right.bind (run row27141Orientation.signs 4 0x84a6a89160316394))).map Grid.toRows)
private def box27141_3_gram21_run0 : Option (Grid 12) := box27141_3_gram21_run0Rows.map Grid.ofRows
private theorem box27141_3_gram21_run0_eq : (box27141_3_gram19_right.bind (run row27141Orientation.signs 4 0x84a6a89160316394)) = box27141_3_gram21_run0 := by decide +kernel

private theorem box27141_3_gram21_run : box27141_3_gram19_right.bind (run row27141Orientation.signs 4 0x84a6a89160316394) = box27141_3_gram21_run0 :=
  box27141_3_gram21_run0_eq

private def box27141_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram21_run0 0 0 1 6 (124864017720410) false).map Grid.toRows)
private def box27141_3_gram21_left : Option (Grid 12) := box27141_3_gram21_leftRows.map Grid.ofRows
private theorem box27141_3_gram21_left_eq : splitChild? row27141Orientation.signs box27141_3_gram21_run0 0 0 1 6 (124864017720410) false = box27141_3_gram21_left := by decide +kernel

private def box27141_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram21_run0 0 0 1 6 (124864017720410) true).map Grid.toRows)
private def box27141_3_gram21_right : Option (Grid 12) := box27141_3_gram21_rightRows.map Grid.ofRows
private theorem box27141_3_gram21_right_eq : splitChild? row27141Orientation.signs box27141_3_gram21_run0 0 0 1 6 (124864017720410) true = box27141_3_gram21_right := by decide +kernel

private def box27141_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram21_left.bind (run row27141Orientation.signs 2 0x43616341))).map Grid.toRows)
private def box27141_3_gram22_run0 : Option (Grid 12) := box27141_3_gram22_run0Rows.map Grid.ofRows
private theorem box27141_3_gram22_run0_eq : (box27141_3_gram21_left.bind (run row27141Orientation.signs 2 0x43616341)) = box27141_3_gram22_run0 := by decide +kernel

private theorem box27141_3_gram22_run : box27141_3_gram21_left.bind (run row27141Orientation.signs 2 0x43616341) = box27141_3_gram22_run0 :=
  box27141_3_gram22_run0_eq

def box27141_3_gram22 : Tree 12 := .close 2 0x43616341
private theorem box27141_3_gram22_checked : box27141_3_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram22_run (by decide +kernel)

private def box27141_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram21_right.bind (run row27141Orientation.signs 29 0x1096918686946094918490849864816490648064846398b1864090a6b16590a48694a094a964b65484635463a653865353618061634160416310))).map Grid.toRows)
private def box27141_3_gram23_run0 : Option (Grid 12) := box27141_3_gram23_run0Rows.map Grid.ofRows
private theorem box27141_3_gram23_run0_eq : (box27141_3_gram21_right.bind (run row27141Orientation.signs 29 0x1096918686946094918490849864816490648064846398b1864090a6b16590a48694a094a964b65484635463a653865353618061634160416310)) = box27141_3_gram23_run0 := by decide +kernel

private theorem box27141_3_gram23_run : box27141_3_gram21_right.bind (run row27141Orientation.signs 29 0x1096918686946094918490849864816490648064846398b1864090a6b16590a48694a094a964b65484635463a653865353618061634160416310) = box27141_3_gram23_run0 :=
  box27141_3_gram23_run0_eq

def box27141_3_gram23 : Tree 12 := .close 29 0x1096918686946094918490849864816490648064846398b1864090a6b16590a48694a094a964b65484635463a653865353618061634160416310
private theorem box27141_3_gram23_checked : box27141_3_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram23_run (by decide +kernel)

def box27141_3_gram21 : Tree 12 := .split 4 0x84a6a89160316394 1 6 (124864017720410) box27141_3_gram22 box27141_3_gram23
private theorem box27141_3_gram21_checked : box27141_3_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram21_run box27141_3_gram21_left_eq box27141_3_gram21_right_eq box27141_3_gram22_checked box27141_3_gram23_checked

def box27141_3_gram19 : Tree 12 := .split 0 0x0 4 6 (-62141669896711) box27141_3_gram20 box27141_3_gram21
private theorem box27141_3_gram19_checked : box27141_3_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram19_run box27141_3_gram19_left_eq box27141_3_gram19_right_eq box27141_3_gram20_checked box27141_3_gram21_checked

private def box27141_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram18_right.bind (run row27141Orientation.signs 32 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a25376a2826132508430a287869486728261526180618430213082a78694a25376a28672526180613250213082a784a68694a25376a2867252613250213082a784a68694a25376a252613250213084a68694a263a253a89152613250213084a68694849398b1a89152615041216032506310b165a1645043b6915461526150616041))).map Grid.toRows)
private def box27141_3_gram24_run0 : Option (Grid 12) := box27141_3_gram24_run0Rows.map Grid.ofRows
private theorem box27141_3_gram24_run0_eq : (box27141_3_gram18_right.bind (run row27141Orientation.signs 32 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a25376a2826132508430a287869486728261526180618430213082a78694a25376a28672526180613250213082a784a68694a25376a2867252613250213082a784a68694a25376a252613250213084a68694a263a253a89152613250213084a68694849398b1a89152615041216032506310b165a1645043b6915461526150616041)) = box27141_3_gram24_run0 := by decide +kernel

private def box27141_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram24_run0.bind (run row27141Orientation.signs 32 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a25376a2826132508430a287869486728261526180618430213082a78694a25376a28672526180613250213082a784a68694a25376a2867252613250213082a784a6))).map Grid.toRows)
private def box27141_3_gram24_run32 : Option (Grid 12) := box27141_3_gram24_run32Rows.map Grid.ofRows
private theorem box27141_3_gram24_run32_eq : (box27141_3_gram24_run0.bind (run row27141Orientation.signs 32 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a25376a2826132508430a287869486728261526180618430213082a78694a25376a28672526180613250213082a784a68694a25376a2867252613250213082a784a6)) = box27141_3_gram24_run32 := by decide +kernel

private def box27141_3_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram24_run32.bind (run row27141Orientation.signs 32 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a253))).map Grid.toRows)
private def box27141_3_gram24_run64 : Option (Grid 12) := box27141_3_gram24_run64Rows.map Grid.ofRows
private theorem box27141_3_gram24_run64_eq : (box27141_3_gram24_run32.bind (run row27141Orientation.signs 32 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a253)) = box27141_3_gram24_run64 := by decide +kernel

private def box27141_3_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram24_run64.bind (run row27141Orientation.signs 1 0x2186))).map Grid.toRows)
private def box27141_3_gram24_run96 : Option (Grid 12) := box27141_3_gram24_run96Rows.map Grid.ofRows
private theorem box27141_3_gram24_run96_eq : (box27141_3_gram24_run64.bind (run row27141Orientation.signs 1 0x2186)) = box27141_3_gram24_run96 := by decide +kernel

private theorem box27141_3_gram24_run : box27141_3_gram18_right.bind (run row27141Orientation.signs 97 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a25376a2826132508430a287869486728261526180618430213082a78694a25376a28672526180613250213082a784a68694a25376a2867252613250213082a784a68694a25376a252613250213084a68694a263a253a89152613250213084a68694849398b1a89152615041216032506310b165a1645043b6915461526150616041) = box27141_3_gram24_run96 :=
  run_from_eq row27141Orientation.signs 32 65 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a25376a2826132508430a287869486728261526180618430213082a78694a25376a28672526180613250213082a784a68694a25376a2867252613250213082a784a68694a25376a252613250213084a68694a263a253a89152613250213084a68694849398b1a89152615041216032506310b165a1645043b6915461526150616041 box27141_3_gram24_run0_eq (run_from_eq row27141Orientation.signs 32 33 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a25376a2826132508430a287869486728261526180618430213082a78694a25376a28672526180613250213082a784a68694a25376a2867252613250213082a784a6 box27141_3_gram24_run32_eq (run_from_eq row27141Orientation.signs 32 1 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a253 box27141_3_gram24_run64_eq (box27141_3_gram24_run96_eq)))

def box27141_3_gram24 : Tree 12 := .close 97 0x21862165869452a3846386212130321082a7a287216552a3a253867282615261325082a7a287216552a3a25376a28672826152613250213082a7a287869452a3a25376a2826132508430a287869486728261526180618430213082a78694a25376a28672526180613250213082a784a68694a25376a2867252613250213082a784a68694a25376a252613250213084a68694a263a253a89152613250213084a68694849398b1a89152615041216032506310b165a1645043b6915461526150616041
private theorem box27141_3_gram24_checked : box27141_3_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram24_run (by decide +kernel)

def box27141_3_gram18 : Tree 12 := .split 3 0x93a463a4a964 1 6 (136349961869815) box27141_3_gram19 box27141_3_gram24
private theorem box27141_3_gram18_checked : box27141_3_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram18_run box27141_3_gram18_left_eq box27141_3_gram18_right_eq box27141_3_gram19_checked box27141_3_gram24_checked

private theorem box27141_3_gram25_run : box27141_3_gram17_right.bind (run row27141Orientation.signs 0 0x0) = box27141_3_gram17_right :=
  run_from_zero row27141Orientation.signs 0 box27141_3_gram17_right

private def box27141_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram17_right 0 0 1 6 (136349961869815) false).map Grid.toRows)
private def box27141_3_gram25_left : Option (Grid 12) := box27141_3_gram25_leftRows.map Grid.ofRows
private theorem box27141_3_gram25_left_eq : splitChild? row27141Orientation.signs box27141_3_gram17_right 0 0 1 6 (136349961869815) false = box27141_3_gram25_left := by decide +kernel

private def box27141_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram17_right 0 0 1 6 (136349961869815) true).map Grid.toRows)
private def box27141_3_gram25_right : Option (Grid 12) := box27141_3_gram25_rightRows.map Grid.ofRows
private theorem box27141_3_gram25_right_eq : splitChild? row27141Orientation.signs box27141_3_gram17_right 0 0 1 6 (136349961869815) true = box27141_3_gram25_right := by decide +kernel

private def box27141_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram25_left.bind (run row27141Orientation.signs 18 0xb186b165816486b1b6818640b16584638631b640b4108410b06580615061634160416310))).map Grid.toRows)
private def box27141_3_gram26_run0 : Option (Grid 12) := box27141_3_gram26_run0Rows.map Grid.ofRows
private theorem box27141_3_gram26_run0_eq : (box27141_3_gram25_left.bind (run row27141Orientation.signs 18 0xb186b165816486b1b6818640b16584638631b640b4108410b06580615061634160416310)) = box27141_3_gram26_run0 := by decide +kernel

private theorem box27141_3_gram26_run : box27141_3_gram25_left.bind (run row27141Orientation.signs 18 0xb186b165816486b1b6818640b16584638631b640b4108410b06580615061634160416310) = box27141_3_gram26_run0 :=
  box27141_3_gram26_run0_eq

def box27141_3_gram26 : Tree 12 := .close 18 0xb186b165816486b1b6818640b16584638631b640b4108410b06580615061634160416310
private theorem box27141_3_gram26_checked : box27141_3_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram26_run (by decide +kernel)

private def box27141_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram25_right.bind (run row27141Orientation.signs 9 0x325086b998b16310b165b691526150616041))).map Grid.toRows)
private def box27141_3_gram27_run0 : Option (Grid 12) := box27141_3_gram27_run0Rows.map Grid.ofRows
private theorem box27141_3_gram27_run0_eq : (box27141_3_gram25_right.bind (run row27141Orientation.signs 9 0x325086b998b16310b165b691526150616041)) = box27141_3_gram27_run0 := by decide +kernel

private theorem box27141_3_gram27_run : box27141_3_gram25_right.bind (run row27141Orientation.signs 9 0x325086b998b16310b165b691526150616041) = box27141_3_gram27_run0 :=
  box27141_3_gram27_run0_eq

private def box27141_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram27_run0 0 0 4 6 (-31932733403332) false).map Grid.toRows)
private def box27141_3_gram27_left : Option (Grid 12) := box27141_3_gram27_leftRows.map Grid.ofRows
private theorem box27141_3_gram27_left_eq : splitChild? row27141Orientation.signs box27141_3_gram27_run0 0 0 4 6 (-31932733403332) false = box27141_3_gram27_left := by decide +kernel

private def box27141_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram27_run0 0 0 4 6 (-31932733403332) true).map Grid.toRows)
private def box27141_3_gram27_right : Option (Grid 12) := box27141_3_gram27_rightRows.map Grid.ofRows
private theorem box27141_3_gram27_right_eq : splitChild? row27141Orientation.signs box27141_3_gram27_run0 0 0 4 6 (-31932733403332) true = box27141_3_gram27_right := by decide +kernel

private def box27141_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram27_left.bind (run row27141Orientation.signs 14 0x8694213084a6869484a3a89150413250a964a1645461526160412130))).map Grid.toRows)
private def box27141_3_gram28_run0 : Option (Grid 12) := box27141_3_gram28_run0Rows.map Grid.ofRows
private theorem box27141_3_gram28_run0_eq : (box27141_3_gram27_left.bind (run row27141Orientation.signs 14 0x8694213084a6869484a3a89150413250a964a1645461526160412130)) = box27141_3_gram28_run0 := by decide +kernel

private theorem box27141_3_gram28_run : box27141_3_gram27_left.bind (run row27141Orientation.signs 14 0x8694213084a6869484a3a89150413250a964a1645461526160412130) = box27141_3_gram28_run0 :=
  box27141_3_gram28_run0_eq

private def box27141_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram28_run0 0 0 1 6 (147835906019220) false).map Grid.toRows)
private def box27141_3_gram28_left : Option (Grid 12) := box27141_3_gram28_leftRows.map Grid.ofRows
private theorem box27141_3_gram28_left_eq : splitChild? row27141Orientation.signs box27141_3_gram28_run0 0 0 1 6 (147835906019220) false = box27141_3_gram28_left := by decide +kernel

private def box27141_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram28_run0 0 0 1 6 (147835906019220) true).map Grid.toRows)
private def box27141_3_gram28_right : Option (Grid 12) := box27141_3_gram28_rightRows.map Grid.ofRows
private theorem box27141_3_gram28_right_eq : splitChild? row27141Orientation.signs box27141_3_gram28_run0 0 0 1 6 (147835906019220) true = box27141_3_gram28_right := by decide +kernel

private def box27141_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram28_left.bind (run row27141Orientation.signs 28 0x1096918686946094918461849084906460838463906298b163819281864082a78694918480648463a2535261634160418631325063406310))).map Grid.toRows)
private def box27141_3_gram29_run0 : Option (Grid 12) := box27141_3_gram29_run0Rows.map Grid.ofRows
private theorem box27141_3_gram29_run0_eq : (box27141_3_gram28_left.bind (run row27141Orientation.signs 28 0x1096918686946094918461849084906460838463906298b163819281864082a78694918480648463a2535261634160418631325063406310)) = box27141_3_gram29_run0 := by decide +kernel

private theorem box27141_3_gram29_run : box27141_3_gram28_left.bind (run row27141Orientation.signs 28 0x1096918686946094918461849084906460838463906298b163819281864082a78694918480648463a2535261634160418631325063406310) = box27141_3_gram29_run0 :=
  box27141_3_gram29_run0_eq

def box27141_3_gram29 : Tree 12 := .close 28 0x1096918686946094918461849084906460838463906298b163819281864082a78694918480648463a2535261634160418631325063406310
private theorem box27141_3_gram29_checked : box27141_3_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram29_run (by decide +kernel)

private def box27141_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram28_right.bind (run row27141Orientation.signs 31 0x8621219882a78296218686949184a8638463a26398b1928132508640634082a7b165869491848463a263b691526180615061634160418631325063406310))).map Grid.toRows)
private def box27141_3_gram30_run0 : Option (Grid 12) := box27141_3_gram30_run0Rows.map Grid.ofRows
private theorem box27141_3_gram30_run0_eq : (box27141_3_gram28_right.bind (run row27141Orientation.signs 31 0x8621219882a78296218686949184a8638463a26398b1928132508640634082a7b165869491848463a263b691526180615061634160418631325063406310)) = box27141_3_gram30_run0 := by decide +kernel

private theorem box27141_3_gram30_run : box27141_3_gram28_right.bind (run row27141Orientation.signs 31 0x8621219882a78296218686949184a8638463a26398b1928132508640634082a7b165869491848463a263b691526180615061634160418631325063406310) = box27141_3_gram30_run0 :=
  box27141_3_gram30_run0_eq

def box27141_3_gram30 : Tree 12 := .close 31 0x8621219882a78296218686949184a8638463a26398b1928132508640634082a7b165869491848463a263b691526180615061634160418631325063406310
private theorem box27141_3_gram30_checked : box27141_3_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram30_run (by decide +kernel)

def box27141_3_gram28 : Tree 12 := .split 14 0x8694213084a6869484a3a89150413250a964a1645461526160412130 1 6 (147835906019220) box27141_3_gram29 box27141_3_gram30
private theorem box27141_3_gram28_checked : box27141_3_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram28_run box27141_3_gram28_left_eq box27141_3_gram28_right_eq box27141_3_gram29_checked box27141_3_gram30_checked

private def box27141_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram27_right.bind (run row27141Orientation.signs 32 0x21b8219882a7b2968296a86481648463a25386b1b681b2819281325082a7b2968296b1658694a25398b1b6819281526186418640213082a79184a8648463a25386313250a36452615061634160412130))).map Grid.toRows)
private def box27141_3_gram31_run0 : Option (Grid 12) := box27141_3_gram31_run0Rows.map Grid.ofRows
private theorem box27141_3_gram31_run0_eq : (box27141_3_gram27_right.bind (run row27141Orientation.signs 32 0x21b8219882a7b2968296a86481648463a25386b1b681b2819281325082a7b2968296b1658694a25398b1b6819281526186418640213082a79184a8648463a25386313250a36452615061634160412130)) = box27141_3_gram31_run0 := by decide +kernel

private def box27141_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram31_run0.bind (run row27141Orientation.signs 8 0x21b8219882a7b2968296a86481648463))).map Grid.toRows)
private def box27141_3_gram31_run32 : Option (Grid 12) := box27141_3_gram31_run32Rows.map Grid.ofRows
private theorem box27141_3_gram31_run32_eq : (box27141_3_gram31_run0.bind (run row27141Orientation.signs 8 0x21b8219882a7b2968296a86481648463)) = box27141_3_gram31_run32 := by decide +kernel

private theorem box27141_3_gram31_run : box27141_3_gram27_right.bind (run row27141Orientation.signs 40 0x21b8219882a7b2968296a86481648463a25386b1b681b2819281325082a7b2968296b1658694a25398b1b6819281526186418640213082a79184a8648463a25386313250a36452615061634160412130) = box27141_3_gram31_run32 :=
  run_from_eq row27141Orientation.signs 32 8 0x21b8219882a7b2968296a86481648463a25386b1b681b2819281325082a7b2968296b1658694a25398b1b6819281526186418640213082a79184a8648463a25386313250a36452615061634160412130 box27141_3_gram31_run0_eq (box27141_3_gram31_run32_eq)

def box27141_3_gram31 : Tree 12 := .close 40 0x21b8219882a7b2968296a86481648463a25386b1b681b2819281325082a7b2968296b1658694a25398b1b6819281526186418640213082a79184a8648463a25386313250a36452615061634160412130
private theorem box27141_3_gram31_checked : box27141_3_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram31_run (by decide +kernel)

def box27141_3_gram27 : Tree 12 := .split 9 0x325086b998b16310b165b691526150616041 4 6 (-31932733403332) box27141_3_gram28 box27141_3_gram31
private theorem box27141_3_gram27_checked : box27141_3_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram27_run box27141_3_gram27_left_eq box27141_3_gram27_right_eq box27141_3_gram28_checked box27141_3_gram31_checked

def box27141_3_gram25 : Tree 12 := .split 0 0x0 1 6 (136349961869815) box27141_3_gram26 box27141_3_gram27
private theorem box27141_3_gram25_checked : box27141_3_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram25_run box27141_3_gram25_left_eq box27141_3_gram25_right_eq box27141_3_gram26_checked box27141_3_gram27_checked

def box27141_3_gram17 : Tree 12 := .split 0 0x0 4 6 (-47037201650021) box27141_3_gram18 box27141_3_gram25
private theorem box27141_3_gram17_checked : box27141_3_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram17_run box27141_3_gram17_left_eq box27141_3_gram17_right_eq box27141_3_gram18_checked box27141_3_gram25_checked

private def box27141_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041))).map Grid.toRows)
private def box27141_3_gram32_run0 : Option (Grid 12) := box27141_3_gram32_run0Rows.map Grid.ofRows
private theorem box27141_3_gram32_run0_eq : (box27141_3_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041)) = box27141_3_gram32_run0 := by decide +kernel

private theorem box27141_3_gram32_run : box27141_3_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041) = box27141_3_gram32_run0 :=
  box27141_3_gram32_run0_eq

private def box27141_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram32_run0 0 0 4 6 (-47037201650021) false).map Grid.toRows)
private def box27141_3_gram32_left : Option (Grid 12) := box27141_3_gram32_leftRows.map Grid.ofRows
private theorem box27141_3_gram32_left_eq : splitChild? row27141Orientation.signs box27141_3_gram32_run0 0 0 4 6 (-47037201650021) false = box27141_3_gram32_left := by decide +kernel

private def box27141_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram32_run0 0 0 4 6 (-47037201650021) true).map Grid.toRows)
private def box27141_3_gram32_right : Option (Grid 12) := box27141_3_gram32_rightRows.map Grid.ofRows
private theorem box27141_3_gram32_right_eq : splitChild? row27141Orientation.signs box27141_3_gram32_run0 0 0 4 6 (-47037201650021) true = box27141_3_gram32_right := by decide +kernel

private def box27141_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram32_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_3_gram33_run0 : Option (Grid 12) := box27141_3_gram33_run0Rows.map Grid.ofRows
private theorem box27141_3_gram33_run0_eq : (box27141_3_gram32_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_3_gram33_run0 := by decide +kernel

private theorem box27141_3_gram33_run : box27141_3_gram32_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_3_gram33_run0 :=
  box27141_3_gram33_run0_eq

def box27141_3_gram33 : Tree 12 := .close 1 0x6041
private theorem box27141_3_gram33_checked : box27141_3_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram33_run (by decide +kernel)

private def box27141_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram32_right.bind (run row27141Orientation.signs 2 0xa964a164))).map Grid.toRows)
private def box27141_3_gram34_run0 : Option (Grid 12) := box27141_3_gram34_run0Rows.map Grid.ofRows
private theorem box27141_3_gram34_run0_eq : (box27141_3_gram32_right.bind (run row27141Orientation.signs 2 0xa964a164)) = box27141_3_gram34_run0 := by decide +kernel

private theorem box27141_3_gram34_run : box27141_3_gram32_right.bind (run row27141Orientation.signs 2 0xa964a164) = box27141_3_gram34_run0 :=
  box27141_3_gram34_run0_eq

private def box27141_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram34_run0 0 0 1 6 (182293738467435) false).map Grid.toRows)
private def box27141_3_gram34_left : Option (Grid 12) := box27141_3_gram34_leftRows.map Grid.ofRows
private theorem box27141_3_gram34_left_eq : splitChild? row27141Orientation.signs box27141_3_gram34_run0 0 0 1 6 (182293738467435) false = box27141_3_gram34_left := by decide +kernel

private def box27141_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram34_run0 0 0 1 6 (182293738467435) true).map Grid.toRows)
private def box27141_3_gram34_right : Option (Grid 12) := box27141_3_gram34_rightRows.map Grid.ofRows
private theorem box27141_3_gram34_right_eq : splitChild? row27141Orientation.signs box27141_3_gram34_run0 0 0 1 6 (182293738467435) true = box27141_3_gram34_right := by decide +kernel

private def box27141_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram34_left.bind (run row27141Orientation.signs 29 0xb296526392813250213082a75263a25376a23250216552633250a2635263a8913250526398b1426150413250b165546152615061634163406310))).map Grid.toRows)
private def box27141_3_gram35_run0 : Option (Grid 12) := box27141_3_gram35_run0Rows.map Grid.ofRows
private theorem box27141_3_gram35_run0_eq : (box27141_3_gram34_left.bind (run row27141Orientation.signs 29 0xb296526392813250213082a75263a25376a23250216552633250a2635263a8913250526398b1426150413250b165546152615061634163406310)) = box27141_3_gram35_run0 := by decide +kernel

private theorem box27141_3_gram35_run : box27141_3_gram34_left.bind (run row27141Orientation.signs 29 0xb296526392813250213082a75263a25376a23250216552633250a2635263a8913250526398b1426150413250b165546152615061634163406310) = box27141_3_gram35_run0 :=
  box27141_3_gram35_run0_eq

private def box27141_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram35_run0 0 0 4 6 (-31932733403332) false).map Grid.toRows)
private def box27141_3_gram35_left : Option (Grid 12) := box27141_3_gram35_leftRows.map Grid.ofRows
private theorem box27141_3_gram35_left_eq : splitChild? row27141Orientation.signs box27141_3_gram35_run0 0 0 4 6 (-31932733403332) false = box27141_3_gram35_left := by decide +kernel

private def box27141_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_3_gram35_run0 0 0 4 6 (-31932733403332) true).map Grid.toRows)
private def box27141_3_gram35_right : Option (Grid 12) := box27141_3_gram35_rightRows.map Grid.ofRows
private theorem box27141_3_gram35_right_eq : splitChild? row27141Orientation.signs box27141_3_gram35_run0 0 0 4 6 (-31932733403332) true = box27141_3_gram35_right := by decide +kernel

private def box27141_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram35_left.bind (run row27141Orientation.signs 32 0xa29882a7a2879286a8768694a9648463a263a653a8728632763298b182b1a891b281928153418631216032506340732082a7b29621658694a964a3649264a164916484a35463a26352634263a653706282b154616341604142316340))).map Grid.toRows)
private def box27141_3_gram36_run0 : Option (Grid 12) := box27141_3_gram36_run0Rows.map Grid.ofRows
private theorem box27141_3_gram36_run0_eq : (box27141_3_gram35_left.bind (run row27141Orientation.signs 32 0xa29882a7a2879286a8768694a9648463a263a653a8728632763298b182b1a891b281928153418631216032506340732082a7b29621658694a964a3649264a164916484a35463a26352634263a653706282b154616341604142316340)) = box27141_3_gram36_run0 := by decide +kernel

private def box27141_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram36_run0.bind (run row27141Orientation.signs 14 0xa29882a7a2879286a8768694a9648463a263a653a8728632763298b1))).map Grid.toRows)
private def box27141_3_gram36_run32 : Option (Grid 12) := box27141_3_gram36_run32Rows.map Grid.ofRows
private theorem box27141_3_gram36_run32_eq : (box27141_3_gram36_run0.bind (run row27141Orientation.signs 14 0xa29882a7a2879286a8768694a9648463a263a653a8728632763298b1)) = box27141_3_gram36_run32 := by decide +kernel

private theorem box27141_3_gram36_run : box27141_3_gram35_left.bind (run row27141Orientation.signs 46 0xa29882a7a2879286a8768694a9648463a263a653a8728632763298b182b1a891b281928153418631216032506340732082a7b29621658694a964a3649264a164916484a35463a26352634263a653706282b154616341604142316340) = box27141_3_gram36_run32 :=
  run_from_eq row27141Orientation.signs 32 14 0xa29882a7a2879286a8768694a9648463a263a653a8728632763298b182b1a891b281928153418631216032506340732082a7b29621658694a964a3649264a164916484a35463a26352634263a653706282b154616341604142316340 box27141_3_gram36_run0_eq (box27141_3_gram36_run32_eq)

def box27141_3_gram36 : Tree 12 := .close 46 0xa29882a7a2879286a8768694a9648463a263a653a8728632763298b182b1a891b281928153418631216032506340732082a7b29621658694a964a3649264a164916484a35463a26352634263a653706282b154616341604142316340
private theorem box27141_3_gram36_checked : box27141_3_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box27141_3_gram36_run (by decide +kernel)

private def box27141_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram35_right.bind (run row27141Orientation.signs 32 0x20a7a287a0647064a263a6537062a891534174a054a076406340a14074a660a4a064a65376a2a0727062534154a06340a28760a47064a25376a2a072a8913250a140a28774a6706450a3a25376a2a07282b1a8912130a28774a6216570645263a25376a298b182b1a891b281325082a7a28774a6b296a9649264a1649164a0645463a26352634263a65376a282b163414231325063402130))).map Grid.toRows)
private def box27141_3_gram37_run0 : Option (Grid 12) := box27141_3_gram37_run0Rows.map Grid.ofRows
private theorem box27141_3_gram37_run0_eq : (box27141_3_gram35_right.bind (run row27141Orientation.signs 32 0x20a7a287a0647064a263a6537062a891534174a054a076406340a14074a660a4a064a65376a2a0727062534154a06340a28760a47064a25376a2a072a8913250a140a28774a6706450a3a25376a2a07282b1a8912130a28774a6216570645263a25376a298b182b1a891b281325082a7a28774a6b296a9649264a1649164a0645463a26352634263a65376a282b163414231325063402130)) = box27141_3_gram37_run0 := by decide +kernel

private def box27141_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram37_run0.bind (run row27141Orientation.signs 32 0x20a7a287a0647064a263a6537062a891534174a054a076406340a14074a660a4a064a65376a2a0727062534154a06340a28760a47064a25376a2a072a8913250a140a28774a6706450a3a25376a2a07282b1a8912130a287))).map Grid.toRows)
private def box27141_3_gram37_run32 : Option (Grid 12) := box27141_3_gram37_run32Rows.map Grid.ofRows
private theorem box27141_3_gram37_run32_eq : (box27141_3_gram37_run0.bind (run row27141Orientation.signs 32 0x20a7a287a0647064a263a6537062a891534174a054a076406340a14074a660a4a064a65376a2a0727062534154a06340a28760a47064a25376a2a072a8913250a140a28774a6706450a3a25376a2a07282b1a8912130a287)) = box27141_3_gram37_run32 := by decide +kernel

private def box27141_3_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram37_run32.bind (run row27141Orientation.signs 12 0x20a7a287a0647064a263a6537062a891534174a054a07640))).map Grid.toRows)
private def box27141_3_gram37_run64 : Option (Grid 12) := box27141_3_gram37_run64Rows.map Grid.ofRows
private theorem box27141_3_gram37_run64_eq : (box27141_3_gram37_run32.bind (run row27141Orientation.signs 12 0x20a7a287a0647064a263a6537062a891534174a054a07640)) = box27141_3_gram37_run64 := by decide +kernel

private theorem box27141_3_gram37_run : box27141_3_gram35_right.bind (run row27141Orientation.signs 76 0x20a7a287a0647064a263a6537062a891534174a054a076406340a14074a660a4a064a65376a2a0727062534154a06340a28760a47064a25376a2a072a8913250a140a28774a6706450a3a25376a2a07282b1a8912130a28774a6216570645263a25376a298b182b1a891b281325082a7a28774a6b296a9649264a1649164a0645463a26352634263a65376a282b163414231325063402130) = box27141_3_gram37_run64 :=
  run_from_eq row27141Orientation.signs 32 44 0x20a7a287a0647064a263a6537062a891534174a054a076406340a14074a660a4a064a65376a2a0727062534154a06340a28760a47064a25376a2a072a8913250a140a28774a6706450a3a25376a2a07282b1a8912130a28774a6216570645263a25376a298b182b1a891b281325082a7a28774a6b296a9649264a1649164a0645463a26352634263a65376a282b163414231325063402130 box27141_3_gram37_run0_eq (run_from_eq row27141Orientation.signs 32 12 0x20a7a287a0647064a263a6537062a891534174a054a076406340a14074a660a4a064a65376a2a0727062534154a06340a28760a47064a25376a2a072a8913250a140a28774a6706450a3a25376a2a07282b1a8912130a287 box27141_3_gram37_run32_eq (box27141_3_gram37_run64_eq))

def box27141_3_gram37 : Tree 12 := .close 76 0x20a7a287a0647064a263a6537062a891534174a054a076406340a14074a660a4a064a65376a2a0727062534154a06340a28760a47064a25376a2a072a8913250a140a28774a6706450a3a25376a2a07282b1a8912130a28774a6216570645263a25376a298b182b1a891b281325082a7a28774a6b296a9649264a1649164a0645463a26352634263a65376a282b163414231325063402130
private theorem box27141_3_gram37_checked : box27141_3_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram37_run (by decide +kernel)

def box27141_3_gram35 : Tree 12 := .split 29 0xb296526392813250213082a75263a25376a23250216552633250a2635263a8913250526398b1426150413250b165546152615061634163406310 4 6 (-31932733403332) box27141_3_gram36 box27141_3_gram37
private theorem box27141_3_gram35_checked : box27141_3_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box27141_3_gram35_run box27141_3_gram35_left_eq box27141_3_gram35_right_eq box27141_3_gram36_checked box27141_3_gram37_checked

private def box27141_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_3_gram34_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_3_gram38_run0 : Option (Grid 12) := box27141_3_gram38_run0Rows.map Grid.ofRows
private theorem box27141_3_gram38_run0_eq : (box27141_3_gram34_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_3_gram38_run0 := by decide +kernel

private theorem box27141_3_gram38_run : box27141_3_gram34_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_3_gram38_run0 :=
  box27141_3_gram38_run0_eq

def box27141_3_gram38 : Tree 12 := .close 1 0x6041
private theorem box27141_3_gram38_checked : box27141_3_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box27141_3_gram38_run (by decide +kernel)

def box27141_3_gram34 : Tree 12 := .split 2 0xa964a164 1 6 (182293738467435) box27141_3_gram35 box27141_3_gram38
private theorem box27141_3_gram34_checked : box27141_3_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram34_run box27141_3_gram34_left_eq box27141_3_gram34_right_eq box27141_3_gram35_checked box27141_3_gram38_checked

def box27141_3_gram32 : Tree 12 := .split 3 0x7062b6916041 4 6 (-47037201650021) box27141_3_gram33 box27141_3_gram34
private theorem box27141_3_gram32_checked : box27141_3_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram32_run box27141_3_gram32_left_eq box27141_3_gram32_right_eq box27141_3_gram33_checked box27141_3_gram34_checked

def box27141_3_gram16 : Tree 12 := .split 0 0x0 1 6 (159321850168625) box27141_3_gram17 box27141_3_gram32
private theorem box27141_3_gram16_checked : box27141_3_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram16_run box27141_3_gram16_left_eq box27141_3_gram16_right_eq box27141_3_gram17_checked box27141_3_gram32_checked

def box27141_3_gram10 : Tree 12 := .split 3 0x86b9b6916041 4 6 (-77246138143400) box27141_3_gram11 box27141_3_gram16
private theorem box27141_3_gram10_checked : box27141_3_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_3_gram10_run box27141_3_gram10_left_eq box27141_3_gram10_right_eq box27141_3_gram11_checked box27141_3_gram16_checked

def box27141_3_gram0 : Tree 12 := .split 11 0x86722130321054a3a04376a298b1b041904121303210 1 6 (113378073571005) box27141_3_gram1 box27141_3_gram10
private theorem box27141_3_gram0_checked : box27141_3_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_3_start = true :=
  Tree.checkToFrom_split_eq box27141_3_gram0_run box27141_3_gram0_left_eq box27141_3_gram0_right_eq box27141_3_gram1_checked box27141_3_gram10_checked

def box27141_3 : CoherenceTree 12 := .box box27141_3_gram0

theorem box27141_3_checked : box27141_3.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27141_3_gram0)
    box27141_3_start_eq box27141_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
