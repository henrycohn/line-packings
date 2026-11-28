module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30499_10_start : Option (Grid 12) := box30499_10_startRows.map Grid.ofRows
private theorem box30499_10_start_eq : (some (angleStart row30499Pattern row30499Cuts (208959985835573, 209329421742506))) = box30499_10_start := by decide +kernel

private def box30499_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_start.bind (run row30499Orientation.signs 14 0x70a2a382a08282a03260a07265b742a7549770a6a08260828762a062))).map Grid.toRows)
private def box30499_10_gram0_run0 : Option (Grid 12) := box30499_10_gram0_run0Rows.map Grid.ofRows
private theorem box30499_10_gram0_run0_eq : (box30499_10_start.bind (run row30499Orientation.signs 14 0x70a2a382a08282a03260a07265b742a7549770a6a08260828762a062)) = box30499_10_gram0_run0 := by decide +kernel

private theorem box30499_10_gram0_run : box30499_10_start.bind (run row30499Orientation.signs 14 0x70a2a382a08282a03260a07265b742a7549770a6a08260828762a062) = box30499_10_gram0_run0 :=
  box30499_10_gram0_run0_eq

private def box30499_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram0_run0 0 0 5 10 (80387978032311) false).map Grid.toRows)
private def box30499_10_gram0_left : Option (Grid 12) := box30499_10_gram0_leftRows.map Grid.ofRows
private theorem box30499_10_gram0_left_eq : splitChild? row30499Orientation.signs box30499_10_gram0_run0 0 0 5 10 (80387978032311) false = box30499_10_gram0_left := by decide +kernel

private def box30499_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram0_run0 0 0 5 10 (80387978032311) true).map Grid.toRows)
private def box30499_10_gram0_right : Option (Grid 12) := box30499_10_gram0_rightRows.map Grid.ofRows
private theorem box30499_10_gram0_right_eq : splitChild? row30499Orientation.signs box30499_10_gram0_run0 0 0 5 10 (80387978032311) true = box30499_10_gram0_right := by decide +kernel

private def box30499_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram0_left.bind (run row30499Orientation.signs 3 0x215065a750a2))).map Grid.toRows)
private def box30499_10_gram1_run0 : Option (Grid 12) := box30499_10_gram1_run0Rows.map Grid.ofRows
private theorem box30499_10_gram1_run0_eq : (box30499_10_gram0_left.bind (run row30499Orientation.signs 3 0x215065a750a2)) = box30499_10_gram1_run0 := by decide +kernel

private theorem box30499_10_gram1_run : box30499_10_gram0_left.bind (run row30499Orientation.signs 3 0x215065a750a2) = box30499_10_gram1_run0 :=
  box30499_10_gram1_run0_eq

private def box30499_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram1_run0 0 0 5 10 (54583170145510) false).map Grid.toRows)
private def box30499_10_gram1_left : Option (Grid 12) := box30499_10_gram1_leftRows.map Grid.ofRows
private theorem box30499_10_gram1_left_eq : splitChild? row30499Orientation.signs box30499_10_gram1_run0 0 0 5 10 (54583170145510) false = box30499_10_gram1_left := by decide +kernel

private def box30499_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram1_run0 0 0 5 10 (54583170145510) true).map Grid.toRows)
private def box30499_10_gram1_right : Option (Grid 12) := box30499_10_gram1_rightRows.map Grid.ofRows
private theorem box30499_10_gram1_right_eq : splitChild? row30499Orientation.signs box30499_10_gram1_run0 0 0 5 10 (54583170145510) true = box30499_10_gram1_right := by decide +kernel

private def box30499_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram1_left.bind (run row30499Orientation.signs 32 0x743143b971b931b9b7a674a5ba75b475b17591a4b7627562547165b0b2a0ba6071b954b7b49774a5a97591a4b093b0a2b3915471b361316095b754b763a7b49774a5ba75a975b475a375b175917591a4b093b762547153613160712095b774a5a975b2759075b7657562615254712150712095b7b265a15475a265a250a2a152))).map Grid.toRows)
private def box30499_10_gram2_run0 : Option (Grid 12) := box30499_10_gram2_run0Rows.map Grid.ofRows
private theorem box30499_10_gram2_run0_eq : (box30499_10_gram1_left.bind (run row30499Orientation.signs 32 0x743143b971b931b9b7a674a5ba75b475b17591a4b7627562547165b0b2a0ba6071b954b7b49774a5a97591a4b093b0a2b3915471b361316095b754b763a7b49774a5ba75a975b475a375b175917591a4b093b762547153613160712095b774a5a975b2759075b7657562615254712150712095b7b265a15475a265a250a2a152)) = box30499_10_gram2_run0 := by decide +kernel

private def box30499_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram2_run0.bind (run row30499Orientation.signs 32 0x743143b971b931b9b7a674a5ba75b475b17591a4b7627562547165b0b2a0ba6071b954b7b49774a5a97591a4b093b0a2b3915471b361316095b754b763a7b497))).map Grid.toRows)
private def box30499_10_gram2_run32 : Option (Grid 12) := box30499_10_gram2_run32Rows.map Grid.ofRows
private theorem box30499_10_gram2_run32_eq : (box30499_10_gram2_run0.bind (run row30499Orientation.signs 32 0x743143b971b931b9b7a674a5ba75b475b17591a4b7627562547165b0b2a0ba6071b954b7b49774a5a97591a4b093b0a2b3915471b361316095b754b763a7b497)) = box30499_10_gram2_run32 := by decide +kernel

private theorem box30499_10_gram2_run : box30499_10_gram1_left.bind (run row30499Orientation.signs 64 0x743143b971b931b9b7a674a5ba75b475b17591a4b7627562547165b0b2a0ba6071b954b7b49774a5a97591a4b093b0a2b3915471b361316095b754b763a7b49774a5ba75a975b475a375b175917591a4b093b762547153613160712095b774a5a975b2759075b7657562615254712150712095b7b265a15475a265a250a2a152) = box30499_10_gram2_run32 :=
  run_from_eq row30499Orientation.signs 32 32 0x743143b971b931b9b7a674a5ba75b475b17591a4b7627562547165b0b2a0ba6071b954b7b49774a5a97591a4b093b0a2b3915471b361316095b754b763a7b49774a5ba75a975b475a375b175917591a4b093b762547153613160712095b774a5a975b2759075b7657562615254712150712095b7b265a15475a265a250a2a152 box30499_10_gram2_run0_eq (box30499_10_gram2_run32_eq)

def box30499_10_gram2 : Tree 12 := .close 64 0x743143b971b931b9b7a674a5ba75b475b17591a4b7627562547165b0b2a0ba6071b954b7b49774a5a97591a4b093b0a2b3915471b361316095b754b763a7b49774a5ba75a975b475a375b175917591a4b093b762547153613160712095b774a5a975b2759075b7657562615254712150712095b7b265a15475a265a250a2a152
private theorem box30499_10_gram2_checked : box30499_10_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30499_10_gram2_run (by decide +kernel)

private def box30499_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram1_right.bind (run row30499Orientation.signs 3 0x5471712075a2))).map Grid.toRows)
private def box30499_10_gram3_run0 : Option (Grid 12) := box30499_10_gram3_run0Rows.map Grid.ofRows
private theorem box30499_10_gram3_run0_eq : (box30499_10_gram1_right.bind (run row30499Orientation.signs 3 0x5471712075a2)) = box30499_10_gram3_run0 := by decide +kernel

private theorem box30499_10_gram3_run : box30499_10_gram1_right.bind (run row30499Orientation.signs 3 0x5471712075a2) = box30499_10_gram3_run0 :=
  box30499_10_gram3_run0_eq

private def box30499_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram3_run0 0 0 5 10 (67485574088910) false).map Grid.toRows)
private def box30499_10_gram3_left : Option (Grid 12) := box30499_10_gram3_leftRows.map Grid.ofRows
private theorem box30499_10_gram3_left_eq : splitChild? row30499Orientation.signs box30499_10_gram3_run0 0 0 5 10 (67485574088910) false = box30499_10_gram3_left := by decide +kernel

private def box30499_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram3_run0 0 0 5 10 (67485574088910) true).map Grid.toRows)
private def box30499_10_gram3_right : Option (Grid 12) := box30499_10_gram3_rightRows.map Grid.ofRows
private theorem box30499_10_gram3_right_eq : splitChild? row30499Orientation.signs box30499_10_gram3_run0 0 0 5 10 (67485574088910) true = box30499_10_gram3_right := by decide +kernel

private def box30499_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram3_left.bind (run row30499Orientation.signs 32 0x71a571959175a1b491a495749754a154715454a24251712095b754b7b49774a5a975b475b17570a2a082b7627562547195b754b7b49774a582a5ba75b475b765b26575a265a2a152))).map Grid.toRows)
private def box30499_10_gram4_run0 : Option (Grid 12) := box30499_10_gram4_run0Rows.map Grid.ofRows
private theorem box30499_10_gram4_run0_eq : (box30499_10_gram3_left.bind (run row30499Orientation.signs 32 0x71a571959175a1b491a495749754a154715454a24251712095b754b7b49774a5a975b475b17570a2a082b7627562547195b754b7b49774a582a5ba75b475b765b26575a265a2a152)) = box30499_10_gram4_run0 := by decide +kernel

private def box30499_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram4_run0.bind (run row30499Orientation.signs 4 0x71a571959175a1b4))).map Grid.toRows)
private def box30499_10_gram4_run32 : Option (Grid 12) := box30499_10_gram4_run32Rows.map Grid.ofRows
private theorem box30499_10_gram4_run32_eq : (box30499_10_gram4_run0.bind (run row30499Orientation.signs 4 0x71a571959175a1b4)) = box30499_10_gram4_run32 := by decide +kernel

private theorem box30499_10_gram4_run : box30499_10_gram3_left.bind (run row30499Orientation.signs 36 0x71a571959175a1b491a495749754a154715454a24251712095b754b7b49774a5a975b475b17570a2a082b7627562547195b754b7b49774a582a5ba75b475b765b26575a265a2a152) = box30499_10_gram4_run32 :=
  run_from_eq row30499Orientation.signs 32 4 0x71a571959175a1b491a495749754a154715454a24251712095b754b7b49774a5a975b475b17570a2a082b7627562547195b754b7b49774a582a5ba75b475b765b26575a265a2a152 box30499_10_gram4_run0_eq (box30499_10_gram4_run32_eq)

def box30499_10_gram4 : Tree 12 := .close 36 0x71a571959175a1b491a495749754a154715454a24251712095b754b7b49774a5a975b475b17570a2a082b7627562547195b754b7b49774a582a5ba75b475b765b26575a265a2a152
private theorem box30499_10_gram4_checked : box30499_10_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30499_10_gram4_run (by decide +kernel)

private def box30499_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram3_right.bind (run row30499Orientation.signs 32 0x54b7b49774a591756152547154b7b49774a571a521a5a194b4759175547154b7b49774a571a5a19491755471549774a571a5b475a1949175806363a7549774a571a5a194a9759175a38260725471712095b732a7a38787a286a270a2a082b7627562215082a5b26565a250a2))).map Grid.toRows)
private def box30499_10_gram5_run0 : Option (Grid 12) := box30499_10_gram5_run0Rows.map Grid.ofRows
private theorem box30499_10_gram5_run0_eq : (box30499_10_gram3_right.bind (run row30499Orientation.signs 32 0x54b7b49774a591756152547154b7b49774a571a521a5a194b4759175547154b7b49774a571a5a19491755471549774a571a5b475a1949175806363a7549774a571a5a194a9759175a38260725471712095b732a7a38787a286a270a2a082b7627562215082a5b26565a250a2)) = box30499_10_gram5_run0 := by decide +kernel

private def box30499_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram5_run0.bind (run row30499Orientation.signs 22 0x54b7b49774a591756152547154b7b49774a571a521a5a194b4759175547154b7b49774a571a5a19491755471))).map Grid.toRows)
private def box30499_10_gram5_run32 : Option (Grid 12) := box30499_10_gram5_run32Rows.map Grid.ofRows
private theorem box30499_10_gram5_run32_eq : (box30499_10_gram5_run0.bind (run row30499Orientation.signs 22 0x54b7b49774a591756152547154b7b49774a571a521a5a194b4759175547154b7b49774a571a5a19491755471)) = box30499_10_gram5_run32 := by decide +kernel

private theorem box30499_10_gram5_run : box30499_10_gram3_right.bind (run row30499Orientation.signs 54 0x54b7b49774a591756152547154b7b49774a571a521a5a194b4759175547154b7b49774a571a5a19491755471549774a571a5b475a1949175806363a7549774a571a5a194a9759175a38260725471712095b732a7a38787a286a270a2a082b7627562215082a5b26565a250a2) = box30499_10_gram5_run32 :=
  run_from_eq row30499Orientation.signs 32 22 0x54b7b49774a591756152547154b7b49774a571a521a5a194b4759175547154b7b49774a571a5a19491755471549774a571a5b475a1949175806363a7549774a571a5a194a9759175a38260725471712095b732a7a38787a286a270a2a082b7627562215082a5b26565a250a2 box30499_10_gram5_run0_eq (box30499_10_gram5_run32_eq)

private def box30499_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram5_run32 0 0 5 10 (73936776060610) false).map Grid.toRows)
private def box30499_10_gram5_left : Option (Grid 12) := box30499_10_gram5_leftRows.map Grid.ofRows
private theorem box30499_10_gram5_left_eq : splitChild? row30499Orientation.signs box30499_10_gram5_run32 0 0 5 10 (73936776060610) false = box30499_10_gram5_left := by decide +kernel

private def box30499_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram5_run32 0 0 5 10 (73936776060610) true).map Grid.toRows)
private def box30499_10_gram5_right : Option (Grid 12) := box30499_10_gram5_rightRows.map Grid.ofRows
private theorem box30499_10_gram5_right_eq : splitChild? row30499Orientation.signs box30499_10_gram5_run32 0 0 5 10 (73936776060610) true = box30499_10_gram5_right := by decide +kernel

private def box30499_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram5_left.bind (run row30499Orientation.signs 18 0x50a450a240a2a082a04254714251405142ba54b7b49774a582a5ba75b765b26575a265a2))).map Grid.toRows)
private def box30499_10_gram6_run0 : Option (Grid 12) := box30499_10_gram6_run0Rows.map Grid.ofRows
private theorem box30499_10_gram6_run0_eq : (box30499_10_gram5_left.bind (run row30499Orientation.signs 18 0x50a450a240a2a082a04254714251405142ba54b7b49774a582a5ba75b765b26575a265a2)) = box30499_10_gram6_run0 := by decide +kernel

private theorem box30499_10_gram6_run : box30499_10_gram5_left.bind (run row30499Orientation.signs 18 0x50a450a240a2a082a04254714251405142ba54b7b49774a582a5ba75b765b26575a265a2) = box30499_10_gram6_run0 :=
  box30499_10_gram6_run0_eq

def box30499_10_gram6 : Tree 12 := .close 18 0x50a450a240a2a082a04254714251405142ba54b7b49774a582a5ba75b765b26575a265a2
private theorem box30499_10_gram6_checked : box30499_10_gram6.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box30499_10_gram6_run (by decide +kernel)

private def box30499_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram5_right.bind (run row30499Orientation.signs 25 0x71a57195917591a495749754a1547154756254a195b754b7b49797a574a5a185a975b765a194a954816375a265a254713160))).map Grid.toRows)
private def box30499_10_gram7_run0 : Option (Grid 12) := box30499_10_gram7_run0Rows.map Grid.ofRows
private theorem box30499_10_gram7_run0_eq : (box30499_10_gram5_right.bind (run row30499Orientation.signs 25 0x71a57195917591a495749754a1547154756254a195b754b7b49797a574a5a185a975b765a194a954816375a265a254713160)) = box30499_10_gram7_run0 := by decide +kernel

private theorem box30499_10_gram7_run : box30499_10_gram5_right.bind (run row30499Orientation.signs 25 0x71a57195917591a495749754a1547154756254a195b754b7b49797a574a5a185a975b765a194a954816375a265a254713160) = box30499_10_gram7_run0 :=
  box30499_10_gram7_run0_eq

def box30499_10_gram7 : Tree 12 := .close 25 0x71a57195917591a495749754a1547154756254a195b754b7b49797a574a5a185a975b765a194a954816375a265a254713160
private theorem box30499_10_gram7_checked : box30499_10_gram7.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box30499_10_gram7_run (by decide +kernel)

def box30499_10_gram5 : Tree 12 := .split 54 0x54b7b49774a591756152547154b7b49774a571a521a5a194b4759175547154b7b49774a571a5a19491755471549774a571a5b475a1949175806363a7549774a571a5a194a9759175a38260725471712095b732a7a38787a286a270a2a082b7627562215082a5b26565a250a2 5 10 (73936776060610) box30499_10_gram6 box30499_10_gram7
private theorem box30499_10_gram5_checked : box30499_10_gram5.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30499_10_gram5_run box30499_10_gram5_left_eq box30499_10_gram5_right_eq box30499_10_gram6_checked box30499_10_gram7_checked

def box30499_10_gram3 : Tree 12 := .split 3 0x5471712075a2 5 10 (67485574088910) box30499_10_gram4 box30499_10_gram5
private theorem box30499_10_gram3_checked : box30499_10_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30499_10_gram3_run box30499_10_gram3_left_eq box30499_10_gram3_right_eq box30499_10_gram4_checked box30499_10_gram5_checked

def box30499_10_gram1 : Tree 12 := .split 3 0x215065a750a2 5 10 (54583170145510) box30499_10_gram2 box30499_10_gram3
private theorem box30499_10_gram1_checked : box30499_10_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30499_10_gram1_run box30499_10_gram1_left_eq box30499_10_gram1_right_eq box30499_10_gram2_checked box30499_10_gram3_checked

private theorem box30499_10_gram8_run : box30499_10_gram0_right.bind (run row30499Orientation.signs 0 0x0) = box30499_10_gram0_right :=
  run_from_zero row30499Orientation.signs 0 box30499_10_gram0_right

private def box30499_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram0_right 0 0 5 10 (106192785919112) false).map Grid.toRows)
private def box30499_10_gram8_left : Option (Grid 12) := box30499_10_gram8_leftRows.map Grid.ofRows
private theorem box30499_10_gram8_left_eq : splitChild? row30499Orientation.signs box30499_10_gram0_right 0 0 5 10 (106192785919112) false = box30499_10_gram8_left := by decide +kernel

private def box30499_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram0_right 0 0 5 10 (106192785919112) true).map Grid.toRows)
private def box30499_10_gram8_right : Option (Grid 12) := box30499_10_gram8_rightRows.map Grid.ofRows
private theorem box30499_10_gram8_right_eq : splitChild? row30499Orientation.signs box30499_10_gram0_right 0 0 5 10 (106192785919112) true = box30499_10_gram8_right := by decide +kernel

private def box30499_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram8_left.bind (run row30499Orientation.signs 8 0x42a6647554717120215075a265a250a2))).map Grid.toRows)
private def box30499_10_gram9_run0 : Option (Grid 12) := box30499_10_gram9_run0Rows.map Grid.ofRows
private theorem box30499_10_gram9_run0_eq : (box30499_10_gram8_left.bind (run row30499Orientation.signs 8 0x42a6647554717120215075a265a250a2)) = box30499_10_gram9_run0 := by decide +kernel

private theorem box30499_10_gram9_run : box30499_10_gram8_left.bind (run row30499Orientation.signs 8 0x42a6647554717120215075a265a250a2) = box30499_10_gram9_run0 :=
  box30499_10_gram9_run0_eq

private def box30499_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram9_run0 0 0 5 10 (93290381975711) false).map Grid.toRows)
private def box30499_10_gram9_left : Option (Grid 12) := box30499_10_gram9_leftRows.map Grid.ofRows
private theorem box30499_10_gram9_left_eq : splitChild? row30499Orientation.signs box30499_10_gram9_run0 0 0 5 10 (93290381975711) false = box30499_10_gram9_left := by decide +kernel

private def box30499_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram9_run0 0 0 5 10 (93290381975711) true).map Grid.toRows)
private def box30499_10_gram9_right : Option (Grid 12) := box30499_10_gram9_rightRows.map Grid.ofRows
private theorem box30499_10_gram9_right_eq : splitChild? row30499Orientation.signs box30499_10_gram9_run0 0 0 5 10 (93290381975711) true = box30499_10_gram9_right := by decide +kernel

private def box30499_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram9_left.bind (run row30499Orientation.signs 32 0x806386a263a7a38782b5b86587a286a270a2a382a0822150328682b5b865806386a250a2a08263a7a38782b5b865806387a286a2b8a2b8a582a5ba75b26575a265a2))).map Grid.toRows)
private def box30499_10_gram10_run0 : Option (Grid 12) := box30499_10_gram10_run0Rows.map Grid.ofRows
private theorem box30499_10_gram10_run0_eq : (box30499_10_gram9_left.bind (run row30499Orientation.signs 32 0x806386a263a7a38782b5b86587a286a270a2a382a0822150328682b5b865806386a250a2a08263a7a38782b5b865806387a286a2b8a2b8a582a5ba75b26575a265a2)) = box30499_10_gram10_run0 := by decide +kernel

private def box30499_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram10_run0.bind (run row30499Orientation.signs 1 0x8063))).map Grid.toRows)
private def box30499_10_gram10_run32 : Option (Grid 12) := box30499_10_gram10_run32Rows.map Grid.ofRows
private theorem box30499_10_gram10_run32_eq : (box30499_10_gram10_run0.bind (run row30499Orientation.signs 1 0x8063)) = box30499_10_gram10_run32 := by decide +kernel

private theorem box30499_10_gram10_run : box30499_10_gram9_left.bind (run row30499Orientation.signs 33 0x806386a263a7a38782b5b86587a286a270a2a382a0822150328682b5b865806386a250a2a08263a7a38782b5b865806387a286a2b8a2b8a582a5ba75b26575a265a2) = box30499_10_gram10_run32 :=
  run_from_eq row30499Orientation.signs 32 1 0x806386a263a7a38782b5b86587a286a270a2a382a0822150328682b5b865806386a250a2a08263a7a38782b5b865806387a286a2b8a2b8a582a5ba75b26575a265a2 box30499_10_gram10_run0_eq (box30499_10_gram10_run32_eq)

private def box30499_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram10_run32 0 0 5 10 (86839180004011) false).map Grid.toRows)
private def box30499_10_gram10_left : Option (Grid 12) := box30499_10_gram10_leftRows.map Grid.ofRows
private theorem box30499_10_gram10_left_eq : splitChild? row30499Orientation.signs box30499_10_gram10_run32 0 0 5 10 (86839180004011) false = box30499_10_gram10_left := by decide +kernel

private def box30499_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram10_run32 0 0 5 10 (86839180004011) true).map Grid.toRows)
private def box30499_10_gram10_right : Option (Grid 12) := box30499_10_gram10_rightRows.map Grid.ofRows
private theorem box30499_10_gram10_right_eq : splitChild? row30499Orientation.signs box30499_10_gram10_run32 0 0 5 10 (86839180004011) true = box30499_10_gram10_right := by decide +kernel

private def box30499_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram10_left.bind (run row30499Orientation.signs 32 0x524154214280218021508120549784a574a542a581a521a5a1b4a194806386a250a2a08260725471405150417150215095b754b763a7b497a38774a540a5a975b475b1759175807387a270a250a2a082ba62b7625471405195b754b7b49774a582a5b765b26575a265a254717120))).map Grid.toRows)
private def box30499_10_gram11_run0 : Option (Grid 12) := box30499_10_gram11_run0Rows.map Grid.ofRows
private theorem box30499_10_gram11_run0_eq : (box30499_10_gram10_left.bind (run row30499Orientation.signs 32 0x524154214280218021508120549784a574a542a581a521a5a1b4a194806386a250a2a08260725471405150417150215095b754b763a7b497a38774a540a5a975b475b1759175807387a270a250a2a082ba62b7625471405195b754b7b49774a582a5b765b26575a265a254717120)) = box30499_10_gram11_run0 := by decide +kernel

private def box30499_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram11_run0.bind (run row30499Orientation.signs 23 0x524154214280218021508120549784a574a542a581a521a5a1b4a194806386a250a2a08260725471405150417150))).map Grid.toRows)
private def box30499_10_gram11_run32 : Option (Grid 12) := box30499_10_gram11_run32Rows.map Grid.ofRows
private theorem box30499_10_gram11_run32_eq : (box30499_10_gram11_run0.bind (run row30499Orientation.signs 23 0x524154214280218021508120549784a574a542a581a521a5a1b4a194806386a250a2a08260725471405150417150)) = box30499_10_gram11_run32 := by decide +kernel

private theorem box30499_10_gram11_run : box30499_10_gram10_left.bind (run row30499Orientation.signs 55 0x524154214280218021508120549784a574a542a581a521a5a1b4a194806386a250a2a08260725471405150417150215095b754b763a7b497a38774a540a5a975b475b1759175807387a270a250a2a082ba62b7625471405195b754b7b49774a582a5b765b26575a265a254717120) = box30499_10_gram11_run32 :=
  run_from_eq row30499Orientation.signs 32 23 0x524154214280218021508120549784a574a542a581a521a5a1b4a194806386a250a2a08260725471405150417150215095b754b763a7b497a38774a540a5a975b475b1759175807387a270a250a2a082ba62b7625471405195b754b7b49774a582a5b765b26575a265a254717120 box30499_10_gram11_run0_eq (box30499_10_gram11_run32_eq)

def box30499_10_gram11 : Tree 12 := .close 55 0x524154214280218021508120549784a574a542a581a521a5a1b4a194806386a250a2a08260725471405150417150215095b754b763a7b497a38774a540a5a975b475b1759175807387a270a250a2a082ba62b7625471405195b754b7b49774a582a5b765b26575a265a254717120
private theorem box30499_10_gram11_checked : box30499_10_gram11.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box30499_10_gram11_run (by decide +kernel)

private def box30499_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram10_right.bind (run row30499Orientation.signs 32 0x87a474838473874387a284a243b9b3a782b574a542a5b475b86586a2a382547171205497328682b574a521a5b865a19486a270a2a082547171502150712063a75497a38782b574a5a9759175b8658073806387a286a270a260a250a2a082ba625471215095b754b763a7b497a38787a574a582a5b475b765b26575a265a250a254717120))).map Grid.toRows)
private def box30499_10_gram12_run0 : Option (Grid 12) := box30499_10_gram12_run0Rows.map Grid.ofRows
private theorem box30499_10_gram12_run0_eq : (box30499_10_gram10_right.bind (run row30499Orientation.signs 32 0x87a474838473874387a284a243b9b3a782b574a542a5b475b86586a2a382547171205497328682b574a521a5b865a19486a270a2a082547171502150712063a75497a38782b574a5a9759175b8658073806387a286a270a260a250a2a082ba625471215095b754b763a7b497a38787a574a582a5b475b765b26575a265a250a254717120)) = box30499_10_gram12_run0 := by decide +kernel

private def box30499_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram12_run0.bind (run row30499Orientation.signs 32 0x87a474838473874387a284a243b9b3a782b574a542a5b475b86586a2a382547171205497328682b574a521a5b865a19486a270a2a082547171502150712063a75497a387))).map Grid.toRows)
private def box30499_10_gram12_run32 : Option (Grid 12) := box30499_10_gram12_run32Rows.map Grid.ofRows
private theorem box30499_10_gram12_run32_eq : (box30499_10_gram12_run0.bind (run row30499Orientation.signs 32 0x87a474838473874387a284a243b9b3a782b574a542a5b475b86586a2a382547171205497328682b574a521a5b865a19486a270a2a082547171502150712063a75497a387)) = box30499_10_gram12_run32 := by decide +kernel

private def box30499_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram12_run32.bind (run row30499Orientation.signs 2 0x87a47483))).map Grid.toRows)
private def box30499_10_gram12_run64 : Option (Grid 12) := box30499_10_gram12_run64Rows.map Grid.ofRows
private theorem box30499_10_gram12_run64_eq : (box30499_10_gram12_run32.bind (run row30499Orientation.signs 2 0x87a47483)) = box30499_10_gram12_run64 := by decide +kernel

private theorem box30499_10_gram12_run : box30499_10_gram10_right.bind (run row30499Orientation.signs 66 0x87a474838473874387a284a243b9b3a782b574a542a5b475b86586a2a382547171205497328682b574a521a5b865a19486a270a2a082547171502150712063a75497a38782b574a5a9759175b8658073806387a286a270a260a250a2a082ba625471215095b754b763a7b497a38787a574a582a5b475b765b26575a265a250a254717120) = box30499_10_gram12_run64 :=
  run_from_eq row30499Orientation.signs 32 34 0x87a474838473874387a284a243b9b3a782b574a542a5b475b86586a2a382547171205497328682b574a521a5b865a19486a270a2a082547171502150712063a75497a38782b574a5a9759175b8658073806387a286a270a260a250a2a082ba625471215095b754b763a7b497a38787a574a582a5b475b765b26575a265a250a254717120 box30499_10_gram12_run0_eq (run_from_eq row30499Orientation.signs 32 2 0x87a474838473874387a284a243b9b3a782b574a542a5b475b86586a2a382547171205497328682b574a521a5b865a19486a270a2a082547171502150712063a75497a387 box30499_10_gram12_run32_eq (box30499_10_gram12_run64_eq))

def box30499_10_gram12 : Tree 12 := .close 66 0x87a474838473874387a284a243b9b3a782b574a542a5b475b86586a2a382547171205497328682b574a521a5b865a19486a270a2a082547171502150712063a75497a38782b574a5a9759175b8658073806387a286a270a260a250a2a082ba625471215095b754b763a7b497a38787a574a582a5b475b765b26575a265a250a254717120
private theorem box30499_10_gram12_checked : box30499_10_gram12.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box30499_10_gram12_run (by decide +kernel)

def box30499_10_gram10 : Tree 12 := .split 33 0x806386a263a7a38782b5b86587a286a270a2a382a0822150328682b5b865806386a250a2a08263a7a38782b5b865806387a286a2b8a2b8a582a5ba75b26575a265a2 5 10 (86839180004011) box30499_10_gram11 box30499_10_gram12
private theorem box30499_10_gram10_checked : box30499_10_gram10.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box30499_10_gram10_run box30499_10_gram10_left_eq box30499_10_gram10_right_eq box30499_10_gram11_checked box30499_10_gram12_checked

private def box30499_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram9_right.bind (run row30499Orientation.signs 13 0x8063b0a2a08263a7a37553a8a38787a286a282a5ba75b26565a2))).map Grid.toRows)
private def box30499_10_gram13_run0 : Option (Grid 12) := box30499_10_gram13_run0Rows.map Grid.ofRows
private theorem box30499_10_gram13_run0_eq : (box30499_10_gram9_right.bind (run row30499Orientation.signs 13 0x8063b0a2a08263a7a37553a8a38787a286a282a5ba75b26565a2)) = box30499_10_gram13_run0 := by decide +kernel

private theorem box30499_10_gram13_run : box30499_10_gram9_right.bind (run row30499Orientation.signs 13 0x8063b0a2a08263a7a37553a8a38787a286a282a5ba75b26565a2) = box30499_10_gram13_run0 :=
  box30499_10_gram13_run0_eq

private def box30499_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram13_run0 0 0 5 10 (99741583947411) false).map Grid.toRows)
private def box30499_10_gram13_left : Option (Grid 12) := box30499_10_gram13_leftRows.map Grid.ofRows
private theorem box30499_10_gram13_left_eq : splitChild? row30499Orientation.signs box30499_10_gram13_run0 0 0 5 10 (99741583947411) false = box30499_10_gram13_left := by decide +kernel

private def box30499_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram13_run0 0 0 5 10 (99741583947411) true).map Grid.toRows)
private def box30499_10_gram13_right : Option (Grid 12) := box30499_10_gram13_rightRows.map Grid.ofRows
private theorem box30499_10_gram13_right_eq : splitChild? row30499Orientation.signs box30499_10_gram13_run0 0 0 5 10 (99741583947411) true = box30499_10_gram13_right := by decide +kernel

private def box30499_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram13_left.bind (run row30499Orientation.signs 32 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a954978374838473714384a270a2a082984254712150712092ba43b995b7549792b684a542a521a59675b475b3754375a9548063975384a270a250a2a08260725471a1b021507120312053868063a95370a250a2a082607271b0215053a863a732a7a3878073806387a286a2b0a270a260a250a2a082ba6295b763a7a38787a582a5b765b26575a265a2))).map Grid.toRows)
private def box30499_10_gram14_run0 : Option (Grid 12) := box30499_10_gram14_run0Rows.map Grid.ofRows
private theorem box30499_10_gram14_run0_eq : (box30499_10_gram13_left.bind (run row30499Orientation.signs 32 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a954978374838473714384a270a2a082984254712150712092ba43b995b7549792b684a542a521a59675b475b3754375a9548063975384a270a250a2a08260725471a1b021507120312053868063a95370a250a2a082607271b0215053a863a732a7a3878073806387a286a2b0a270a260a250a2a082ba6295b763a7a38787a582a5b765b26575a265a2)) = box30499_10_gram14_run0 := by decide +kernel

private def box30499_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram14_run0.bind (run row30499Orientation.signs 32 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a954978374838473714384a270a2a082984254712150712092ba43b995b7549792b684a542a521a59675b475b3754375a9548063975384a270a250a2a08260725471a1b0215071203120))).map Grid.toRows)
private def box30499_10_gram14_run32 : Option (Grid 12) := box30499_10_gram14_run32Rows.map Grid.ofRows
private theorem box30499_10_gram14_run32_eq : (box30499_10_gram14_run0.bind (run row30499Orientation.signs 32 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a954978374838473714384a270a2a082984254712150712092ba43b995b7549792b684a542a521a59675b475b3754375a9548063975384a270a250a2a08260725471a1b0215071203120)) = box30499_10_gram14_run32 := by decide +kernel

private def box30499_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram14_run32.bind (run row30499Orientation.signs 22 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a9549783748384737143))).map Grid.toRows)
private def box30499_10_gram14_run64 : Option (Grid 12) := box30499_10_gram14_run64Rows.map Grid.ofRows
private theorem box30499_10_gram14_run64_eq : (box30499_10_gram14_run32.bind (run row30499Orientation.signs 22 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a9549783748384737143)) = box30499_10_gram14_run64 := by decide +kernel

private theorem box30499_10_gram14_run : box30499_10_gram13_left.bind (run row30499Orientation.signs 86 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a954978374838473714384a270a2a082984254712150712092ba43b995b7549792b684a542a521a59675b475b3754375a9548063975384a270a250a2a08260725471a1b021507120312053868063a95370a250a2a082607271b0215053a863a732a7a3878073806387a286a2b0a270a260a250a2a082ba6295b763a7a38787a582a5b765b26575a265a2) = box30499_10_gram14_run64 :=
  run_from_eq row30499Orientation.signs 32 54 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a954978374838473714384a270a2a082984254712150712092ba43b995b7549792b684a542a521a59675b475b3754375a9548063975384a270a250a2a08260725471a1b021507120312053868063a95370a250a2a082607271b0215053a863a732a7a3878073806387a286a2b0a270a260a250a2a082ba6295b763a7a38787a582a5b765b26575a265a2 box30499_10_gram14_run0_eq (run_from_eq row30499Orientation.signs 32 22 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a954978374838473714384a270a2a082984254712150712092ba43b995b7549792b684a542a521a59675b475b3754375a9548063975384a270a250a2a08260725471a1b0215071203120 box30499_10_gram14_run32_eq (box30499_10_gram14_run64_eq))

def box30499_10_gram14 : Tree 12 := .close 86 0x96b5967595749783748384a298425471712092ba43b942a895b792a742a5a975b475a954978374838473714384a270a2a082984254712150712092ba43b995b7549792b684a542a521a59675b475b3754375a9548063975384a270a250a2a08260725471a1b021507120312053868063a95370a250a2a082607271b0215053a863a732a7a3878073806387a286a2b0a270a260a250a2a082ba6295b763a7a38787a582a5b765b26575a265a2
private theorem box30499_10_gram14_checked : box30499_10_gram14.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box30499_10_gram14_run (by decide +kernel)

private def box30499_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram13_right.bind (run row30499Orientation.signs 32 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b0712092ba42a521a5b17591758063975384a2b0a270a2a0826072a9425471a1b0712092ba95b763a742a521a5a375b175a9548063975370a2a08260725471a1b071b02150712053a863a7a387538621a5806387a286a2b0a270a250a2a082ba62a1b0215050a895b763a7a38787a582a5ba75a975a375b175b765b26575a265a250a2))).map Grid.toRows)
private def box30499_10_gram15_run0 : Option (Grid 12) := box30499_10_gram15_run0Rows.map Grid.ofRows
private theorem box30499_10_gram15_run0_eq : (box30499_10_gram13_right.bind (run row30499Orientation.signs 32 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b0712092ba42a521a5b17591758063975384a2b0a270a2a0826072a9425471a1b0712092ba95b763a742a521a5a375b175a9548063975370a2a08260725471a1b071b02150712053a863a7a387538621a5806387a286a2b0a270a250a2a082ba62a1b0215050a895b763a7a38787a582a5ba75a975a375b175b765b26575a265a250a2)) = box30499_10_gram15_run0 := by decide +kernel

private def box30499_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram15_run0.bind (run row30499Orientation.signs 32 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b0712092ba42a521a5b17591758063975384a2b0a270a2a0826072a9425471a1b0712092ba95b763a742a521a5a375b175a9548063975370a2a08260725471a1b071b0))).map Grid.toRows)
private def box30499_10_gram15_run32 : Option (Grid 12) := box30499_10_gram15_run32Rows.map Grid.ofRows
private theorem box30499_10_gram15_run32_eq : (box30499_10_gram15_run0.bind (run row30499Orientation.signs 32 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b0712092ba42a521a5b17591758063975384a2b0a270a2a0826072a9425471a1b0712092ba95b763a742a521a5a375b175a9548063975370a2a08260725471a1b071b0)) = box30499_10_gram15_run32 := by decide +kernel

private def box30499_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram15_run32.bind (run row30499Orientation.signs 26 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b07120))).map Grid.toRows)
private def box30499_10_gram15_run64 : Option (Grid 12) := box30499_10_gram15_run64Rows.map Grid.ofRows
private theorem box30499_10_gram15_run64_eq : (box30499_10_gram15_run32.bind (run row30499Orientation.signs 26 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b07120)) = box30499_10_gram15_run64 := by decide +kernel

private theorem box30499_10_gram15_run : box30499_10_gram13_right.bind (run row30499Orientation.signs 90 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b0712092ba42a521a5b17591758063975384a2b0a270a2a0826072a9425471a1b0712092ba95b763a742a521a5a375b175a9548063975370a2a08260725471a1b071b02150712053a863a7a387538621a5806387a286a2b0a270a250a2a082ba62a1b0215050a895b763a7a38787a582a5ba75a975a375b175b765b26575a265a250a2) = box30499_10_gram15_run64 :=
  run_from_eq row30499Orientation.signs 32 58 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b0712092ba42a521a5b17591758063975384a2b0a270a2a0826072a9425471a1b0712092ba95b763a742a521a5a375b175a9548063975370a2a08260725471a1b071b02150712053a863a7a387538621a5806387a286a2b0a270a250a2a082ba62a1b0215050a895b763a7a38787a582a5ba75a975a375b175b765b26575a265a250a2 box30499_10_gram15_run0_eq (run_from_eq row30499Orientation.signs 32 26 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b0712092ba42a521a5b17591758063975384a2b0a270a2a0826072a9425471a1b0712092ba95b763a742a521a5a375b175a9548063975370a2a08260725471a1b071b0 box30499_10_gram15_run32_eq (box30499_10_gram15_run64_eq))

def box30499_10_gram15 : Tree 12 := .close 90 0x957696b59574978398425471712092ba42ba95b792a7b49774a542a521a5a9757194978384a270a2a082a94298425471a1b0712092ba42a521a5b17591758063975384a2b0a270a2a0826072a9425471a1b0712092ba95b763a742a521a5a375b175a9548063975370a2a08260725471a1b071b02150712053a863a7a387538621a5806387a286a2b0a270a250a2a082ba62a1b0215050a895b763a7a38787a582a5ba75a975a375b175b765b26575a265a250a2
private theorem box30499_10_gram15_checked : box30499_10_gram15.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box30499_10_gram15_run (by decide +kernel)

def box30499_10_gram13 : Tree 12 := .split 13 0x8063b0a2a08263a7a37553a8a38787a286a282a5ba75b26565a2 5 10 (99741583947411) box30499_10_gram14 box30499_10_gram15
private theorem box30499_10_gram13_checked : box30499_10_gram13.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box30499_10_gram13_run box30499_10_gram13_left_eq box30499_10_gram13_right_eq box30499_10_gram14_checked box30499_10_gram15_checked

def box30499_10_gram9 : Tree 12 := .split 8 0x42a6647554717120215075a265a250a2 5 10 (93290381975711) box30499_10_gram10 box30499_10_gram13
private theorem box30499_10_gram9_checked : box30499_10_gram9.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box30499_10_gram9_run box30499_10_gram9_left_eq box30499_10_gram9_right_eq box30499_10_gram10_checked box30499_10_gram13_checked

private def box30499_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram8_right.bind (run row30499Orientation.signs 12 0x54a242a6a97564757562547171b0b0a2b7a5b2a5ba7565a2))).map Grid.toRows)
private def box30499_10_gram16_run0 : Option (Grid 12) := box30499_10_gram16_run0Rows.map Grid.ofRows
private theorem box30499_10_gram16_run0_eq : (box30499_10_gram8_right.bind (run row30499Orientation.signs 12 0x54a242a6a97564757562547171b0b0a2b7a5b2a5ba7565a2)) = box30499_10_gram16_run0 := by decide +kernel

private theorem box30499_10_gram16_run : box30499_10_gram8_right.bind (run row30499Orientation.signs 12 0x54a242a6a97564757562547171b0b0a2b7a5b2a5ba7565a2) = box30499_10_gram16_run0 :=
  box30499_10_gram16_run0_eq

private def box30499_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram16_run0 0 0 5 10 (117878011228788) false).map Grid.toRows)
private def box30499_10_gram16_left : Option (Grid 12) := box30499_10_gram16_leftRows.map Grid.ofRows
private theorem box30499_10_gram16_left_eq : splitChild? row30499Orientation.signs box30499_10_gram16_run0 0 0 5 10 (117878011228788) false = box30499_10_gram16_left := by decide +kernel

private def box30499_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram16_run0 0 0 5 10 (117878011228788) true).map Grid.toRows)
private def box30499_10_gram16_right : Option (Grid 12) := box30499_10_gram16_rightRows.map Grid.ofRows
private theorem box30499_10_gram16_right_eq : splitChild? row30499Orientation.signs box30499_10_gram16_run0 0 0 5 10 (117878011228788) true = box30499_10_gram16_right := by decide +kernel

private def box30499_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram16_left.bind (run row30499Orientation.signs 32 0x92baa94292ba53a842a5a375617561a421a464a2a9425471a1b071b092ba53a8a38742a5b175a942547171b092ba42a5b17587a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082547171b082b5b8a5ba75b17575a265a2b8a0))).map Grid.toRows)
private def box30499_10_gram17_run0 : Option (Grid 12) := box30499_10_gram17_run0Rows.map Grid.ofRows
private theorem box30499_10_gram17_run0_eq : (box30499_10_gram16_left.bind (run row30499Orientation.signs 32 0x92baa94292ba53a842a5a375617561a421a464a2a9425471a1b071b092ba53a8a38742a5b175a942547171b092ba42a5b17587a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082547171b082b5b8a5ba75b17575a265a2b8a0)) = box30499_10_gram17_run0 := by decide +kernel

private def box30499_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram17_run0.bind (run row30499Orientation.signs 18 0x92baa94292ba53a842a5a375617561a421a464a2a9425471a1b071b092ba53a8a38742a5))).map Grid.toRows)
private def box30499_10_gram17_run32 : Option (Grid 12) := box30499_10_gram17_run32Rows.map Grid.ofRows
private theorem box30499_10_gram17_run32_eq : (box30499_10_gram17_run0.bind (run row30499Orientation.signs 18 0x92baa94292ba53a842a5a375617561a421a464a2a9425471a1b071b092ba53a8a38742a5)) = box30499_10_gram17_run32 := by decide +kernel

private theorem box30499_10_gram17_run : box30499_10_gram16_left.bind (run row30499Orientation.signs 50 0x92baa94292ba53a842a5a375617561a421a464a2a9425471a1b071b092ba53a8a38742a5b175a942547171b092ba42a5b17587a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082547171b082b5b8a5ba75b17575a265a2b8a0) = box30499_10_gram17_run32 :=
  run_from_eq row30499Orientation.signs 32 18 0x92baa94292ba53a842a5a375617561a421a464a2a9425471a1b071b092ba53a8a38742a5b175a942547171b092ba42a5b17587a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082547171b082b5b8a5ba75b17575a265a2b8a0 box30499_10_gram17_run0_eq (box30499_10_gram17_run32_eq)

private def box30499_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram17_run32 0 0 5 10 (112035398573950) false).map Grid.toRows)
private def box30499_10_gram17_left : Option (Grid 12) := box30499_10_gram17_leftRows.map Grid.ofRows
private theorem box30499_10_gram17_left_eq : splitChild? row30499Orientation.signs box30499_10_gram17_run32 0 0 5 10 (112035398573950) false = box30499_10_gram17_left := by decide +kernel

private def box30499_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_10_gram17_run32 0 0 5 10 (112035398573950) true).map Grid.toRows)
private def box30499_10_gram17_right : Option (Grid 12) := box30499_10_gram17_rightRows.map Grid.ofRows
private theorem box30499_10_gram17_right_eq : splitChild? row30499Orientation.signs box30499_10_gram17_run32 0 0 5 10 (112035398573950) true = box30499_10_gram17_right := by decide +kernel

private def box30499_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram17_left.bind (run row30499Orientation.signs 32 0x60b5b0a450a4a0824051504140bab497549797838063b0a250a2a0824082984292ba95b763a792a7a38742a5a3759783806387a286a284a2a9429842547171b0712092ba53a863a784a582a542a521a5ba75a375b765b265216575a265a2a942))).map Grid.toRows)
private def box30499_10_gram18_run0 : Option (Grid 12) := box30499_10_gram18_run0Rows.map Grid.ofRows
private theorem box30499_10_gram18_run0_eq : (box30499_10_gram17_left.bind (run row30499Orientation.signs 32 0x60b5b0a450a4a0824051504140bab497549797838063b0a250a2a0824082984292ba95b763a792a7a38742a5a3759783806387a286a284a2a9429842547171b0712092ba53a863a784a582a542a521a5ba75a375b765b265216575a265a2a942)) = box30499_10_gram18_run0 := by decide +kernel

private def box30499_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram18_run0.bind (run row30499Orientation.signs 16 0x60b5b0a450a4a0824051504140bab497549797838063b0a250a2a08240829842))).map Grid.toRows)
private def box30499_10_gram18_run32 : Option (Grid 12) := box30499_10_gram18_run32Rows.map Grid.ofRows
private theorem box30499_10_gram18_run32_eq : (box30499_10_gram18_run0.bind (run row30499Orientation.signs 16 0x60b5b0a450a4a0824051504140bab497549797838063b0a250a2a08240829842)) = box30499_10_gram18_run32 := by decide +kernel

private theorem box30499_10_gram18_run : box30499_10_gram17_left.bind (run row30499Orientation.signs 48 0x60b5b0a450a4a0824051504140bab497549797838063b0a250a2a0824082984292ba95b763a792a7a38742a5a3759783806387a286a284a2a9429842547171b0712092ba53a863a784a582a542a521a5ba75a375b765b265216575a265a2a942) = box30499_10_gram18_run32 :=
  run_from_eq row30499Orientation.signs 32 16 0x60b5b0a450a4a0824051504140bab497549797838063b0a250a2a0824082984292ba95b763a792a7a38742a5a3759783806387a286a284a2a9429842547171b0712092ba53a863a784a582a542a521a5ba75a375b765b265216575a265a2a942 box30499_10_gram18_run0_eq (box30499_10_gram18_run32_eq)

def box30499_10_gram18 : Tree 12 := .close 48 0x60b5b0a450a4a0824051504140bab497549797838063b0a250a2a0824082984292ba95b763a792a7a38742a5a3759783806387a286a284a2a9429842547171b0712092ba53a863a784a582a542a521a5ba75a375b765b265216575a265a2a942
private theorem box30499_10_gram18_checked : box30499_10_gram18.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box30499_10_gram18_run (by decide +kernel)

private def box30499_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram17_right.bind (run row30499Orientation.signs 32 0x541040ba50a854b7b49774a5b4859783806387a286a284a2b0a2ba629842a042504254714051712092ba50a863a782b5b8a5b7a584a5b2a542a521a5ba75a375216561a4a154715475a265a254a250a2a942))).map Grid.toRows)
private def box30499_10_gram19_run0 : Option (Grid 12) := box30499_10_gram19_run0Rows.map Grid.ofRows
private theorem box30499_10_gram19_run0_eq : (box30499_10_gram17_right.bind (run row30499Orientation.signs 32 0x541040ba50a854b7b49774a5b4859783806387a286a284a2b0a2ba629842a042504254714051712092ba50a863a782b5b8a5b7a584a5b2a542a521a5ba75a375216561a4a154715475a265a254a250a2a942)) = box30499_10_gram19_run0 := by decide +kernel

private def box30499_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram19_run0.bind (run row30499Orientation.signs 9 0x541040ba50a854b7b49774a5b48597838063))).map Grid.toRows)
private def box30499_10_gram19_run32 : Option (Grid 12) := box30499_10_gram19_run32Rows.map Grid.ofRows
private theorem box30499_10_gram19_run32_eq : (box30499_10_gram19_run0.bind (run row30499Orientation.signs 9 0x541040ba50a854b7b49774a5b48597838063)) = box30499_10_gram19_run32 := by decide +kernel

private theorem box30499_10_gram19_run : box30499_10_gram17_right.bind (run row30499Orientation.signs 41 0x541040ba50a854b7b49774a5b4859783806387a286a284a2b0a2ba629842a042504254714051712092ba50a863a782b5b8a5b7a584a5b2a542a521a5ba75a375216561a4a154715475a265a254a250a2a942) = box30499_10_gram19_run32 :=
  run_from_eq row30499Orientation.signs 32 9 0x541040ba50a854b7b49774a5b4859783806387a286a284a2b0a2ba629842a042504254714051712092ba50a863a782b5b8a5b7a584a5b2a542a521a5ba75a375216561a4a154715475a265a254a250a2a942 box30499_10_gram19_run0_eq (box30499_10_gram19_run32_eq)

def box30499_10_gram19 : Tree 12 := .close 41 0x541040ba50a854b7b49774a5b4859783806387a286a284a2b0a2ba629842a042504254714051712092ba50a863a782b5b8a5b7a584a5b2a542a521a5ba75a375216561a4a154715475a265a254a250a2a942
private theorem box30499_10_gram19_checked : box30499_10_gram19.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box30499_10_gram19_run (by decide +kernel)

def box30499_10_gram17 : Tree 12 := .split 50 0x92baa94292ba53a842a5a375617561a421a464a2a9425471a1b071b092ba53a8a38742a5b175a942547171b092ba42a5b17587a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082547171b082b5b8a5ba75b17575a265a2b8a0 5 10 (112035398573950) box30499_10_gram18 box30499_10_gram19
private theorem box30499_10_gram17_checked : box30499_10_gram17.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box30499_10_gram17_run box30499_10_gram17_left_eq box30499_10_gram17_right_eq box30499_10_gram18_checked box30499_10_gram19_checked

private def box30499_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_10_gram16_right.bind (run row30499Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30499_10_gram20_run0 : Option (Grid 12) := box30499_10_gram20_run0Rows.map Grid.ofRows
private theorem box30499_10_gram20_run0_eq : (box30499_10_gram16_right.bind (run row30499Orientation.signs 1 0xb2a5)) = box30499_10_gram20_run0 := by decide +kernel

private theorem box30499_10_gram20_run : box30499_10_gram16_right.bind (run row30499Orientation.signs 1 0xb2a5) = box30499_10_gram20_run0 :=
  box30499_10_gram20_run0_eq

def box30499_10_gram20 : Tree 12 := .close 1 0xb2a5
private theorem box30499_10_gram20_checked : box30499_10_gram20.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box30499_10_gram20_run (by decide +kernel)

def box30499_10_gram16 : Tree 12 := .split 12 0x54a242a6a97564757562547171b0b0a2b7a5b2a5ba7565a2 5 10 (117878011228788) box30499_10_gram17 box30499_10_gram20
private theorem box30499_10_gram16_checked : box30499_10_gram16.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box30499_10_gram16_run box30499_10_gram16_left_eq box30499_10_gram16_right_eq box30499_10_gram17_checked box30499_10_gram20_checked

def box30499_10_gram8 : Tree 12 := .split 0 0x0 5 10 (106192785919112) box30499_10_gram9 box30499_10_gram16
private theorem box30499_10_gram8_checked : box30499_10_gram8.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_10_gram8_run box30499_10_gram8_left_eq box30499_10_gram8_right_eq box30499_10_gram9_checked box30499_10_gram16_checked

def box30499_10_gram0 : Tree 12 := .split 14 0x70a2a382a08282a03260a07265b742a7549770a6a08260828762a062 5 10 (80387978032311) box30499_10_gram1 box30499_10_gram8
private theorem box30499_10_gram0_checked : box30499_10_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_10_start = true :=
  Tree.checkToFrom_split_eq box30499_10_gram0_run box30499_10_gram0_left_eq box30499_10_gram0_right_eq box30499_10_gram1_checked box30499_10_gram8_checked

def box30499_10 : CoherenceTree 12 := .box box30499_10_gram0

theorem box30499_10_checked : box30499_10.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30499_10_gram0)
    box30499_10_start_eq box30499_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
