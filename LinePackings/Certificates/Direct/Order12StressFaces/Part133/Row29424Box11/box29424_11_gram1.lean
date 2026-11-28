module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.Bounds

/-! # Gram checks for row 29424 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram0_left.bind (run row29424Orientation.signs 4 0x6031764060828720))).map Grid.toRows)
private def box29424_11_gram1_run0 : Option (Grid 12) := box29424_11_gram1_run0Rows.map Grid.ofRows
private theorem box29424_11_gram1_run0_eq : (box29424_11_gram0_left.bind (run row29424Orientation.signs 4 0x6031764060828720)) = box29424_11_gram1_run0 := by decide +kernel

private theorem box29424_11_gram1_run : box29424_11_gram0_left.bind (run row29424Orientation.signs 4 0x6031764060828720) = box29424_11_gram1_run0 :=
  box29424_11_gram1_run0_eq

private def box29424_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram1_run0 0 0 2 4 (-102676686266861) false).map Grid.toRows)
private def box29424_11_gram1_left : Option (Grid 12) := box29424_11_gram1_leftRows.map Grid.ofRows
private theorem box29424_11_gram1_left_eq : splitChild? row29424Orientation.signs box29424_11_gram1_run0 0 0 2 4 (-102676686266861) false = box29424_11_gram1_left := by decide +kernel

private def box29424_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram1_run0 0 0 2 4 (-102676686266861) true).map Grid.toRows)
private def box29424_11_gram1_right : Option (Grid 12) := box29424_11_gram1_rightRows.map Grid.ofRows
private theorem box29424_11_gram1_right_eq : splitChild? row29424Orientation.signs box29424_11_gram1_run0 0 0 2 4 (-102676686266861) true = box29424_11_gram1_right := by decide +kernel

private def box29424_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram1_left.bind (run row29424Orientation.signs 11 0x81308472806287648472423160218340324021408420))).map Grid.toRows)
private def box29424_11_gram2_run0 : Option (Grid 12) := box29424_11_gram2_run0Rows.map Grid.ofRows
private theorem box29424_11_gram2_run0_eq : (box29424_11_gram1_left.bind (run row29424Orientation.signs 11 0x81308472806287648472423160218340324021408420)) = box29424_11_gram2_run0 := by decide +kernel

private theorem box29424_11_gram2_run : box29424_11_gram1_left.bind (run row29424Orientation.signs 11 0x81308472806287648472423160218340324021408420) = box29424_11_gram2_run0 :=
  box29424_11_gram2_run0_eq

private def box29424_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram2_run0 0 0 0 8 (91918753392088) false).map Grid.toRows)
private def box29424_11_gram2_left : Option (Grid 12) := box29424_11_gram2_leftRows.map Grid.ofRows
private theorem box29424_11_gram2_left_eq : splitChild? row29424Orientation.signs box29424_11_gram2_run0 0 0 0 8 (91918753392088) false = box29424_11_gram2_left := by decide +kernel

private def box29424_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram2_run0 0 0 0 8 (91918753392088) true).map Grid.toRows)
private def box29424_11_gram2_right : Option (Grid 12) := box29424_11_gram2_rightRows.map Grid.ofRows
private theorem box29424_11_gram2_right_eq : splitChild? row29424Orientation.signs box29424_11_gram2_run0 0 0 0 8 (91918753392088) true = box29424_11_gram2_right := by decide +kernel

private def box29424_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420))).map Grid.toRows)
private def box29424_11_gram3_run0 : Option (Grid 12) := box29424_11_gram3_run0Rows.map Grid.ofRows
private theorem box29424_11_gram3_run0_eq : (box29424_11_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420)) = box29424_11_gram3_run0 := by decide +kernel

private theorem box29424_11_gram3_run : box29424_11_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420) = box29424_11_gram3_run0 :=
  box29424_11_gram3_run0_eq

def box29424_11_gram3 : Tree 12 := .close 3 0x847242808420
private theorem box29424_11_gram3_checked : box29424_11_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram3_run (by decide +kernel)

private def box29424_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram2_right.bind (run row29424Orientation.signs 19 0xa287876490837682a082862176218470874081407140a2877082847087408340708284708740))).map Grid.toRows)
private def box29424_11_gram4_run0 : Option (Grid 12) := box29424_11_gram4_run0Rows.map Grid.ofRows
private theorem box29424_11_gram4_run0_eq : (box29424_11_gram2_right.bind (run row29424Orientation.signs 19 0xa287876490837682a082862176218470874081407140a2877082847087408340708284708740)) = box29424_11_gram4_run0 := by decide +kernel

private theorem box29424_11_gram4_run : box29424_11_gram2_right.bind (run row29424Orientation.signs 19 0xa287876490837682a082862176218470874081407140a2877082847087408340708284708740) = box29424_11_gram4_run0 :=
  box29424_11_gram4_run0_eq

private def box29424_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram4_run0 0 0 2 4 (-127314806526668) false).map Grid.toRows)
private def box29424_11_gram4_left : Option (Grid 12) := box29424_11_gram4_leftRows.map Grid.ofRows
private theorem box29424_11_gram4_left_eq : splitChild? row29424Orientation.signs box29424_11_gram4_run0 0 0 2 4 (-127314806526668) false = box29424_11_gram4_left := by decide +kernel

private def box29424_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram4_run0 0 0 2 4 (-127314806526668) true).map Grid.toRows)
private def box29424_11_gram4_right : Option (Grid 12) := box29424_11_gram4_rightRows.map Grid.ofRows
private theorem box29424_11_gram4_right_eq : splitChild? row29424Orientation.signs box29424_11_gram4_run0 0 0 2 4 (-127314806526668) true = box29424_11_gram4_right := by decide +kernel

private def box29424_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram4_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_11_gram5_run0 : Option (Grid 12) := box29424_11_gram5_run0Rows.map Grid.ofRows
private theorem box29424_11_gram5_run0_eq : (box29424_11_gram4_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_11_gram5_run0 := by decide +kernel

private theorem box29424_11_gram5_run : box29424_11_gram4_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_11_gram5_run0 :=
  box29424_11_gram5_run0_eq

def box29424_11_gram5 : Tree 12 := .close 1 0x8420
private theorem box29424_11_gram5_checked : box29424_11_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram5_run (by decide +kernel)

private def box29424_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram4_right.bind (run row29424Orientation.signs 32 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4a0519421a47050a4a051a470a18650a4a684617454715261a051a4707140a087a18650a4a6846174708292815471a470a0872174876490437682a051754186219421948081407140a386a186a68470828142804250618621a470834081406310a687a0876084617421748764a682768270828672847287427642928186218140))).map Grid.toRows)
private def box29424_11_gram6_run0 : Option (Grid 12) := box29424_11_gram6_run0Rows.map Grid.ofRows
private theorem box29424_11_gram6_run0_eq : (box29424_11_gram4_right.bind (run row29424Orientation.signs 32 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4a0519421a47050a4a051a470a18650a4a684617454715261a051a4707140a087a18650a4a6846174708292815471a470a0872174876490437682a051754186219421948081407140a386a186a68470828142804250618621a470834081406310a687a0876084617421748764a682768270828672847287427642928186218140)) = box29424_11_gram6_run0 := by decide +kernel

private def box29424_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram6_run0.bind (run row29424Orientation.signs 32 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4a0519421a47050a4a051a470a18650a4a684617454715261a051a4707140a087a18650a4a6846174708292815471a470a0872174876490437682a05175418621))).map Grid.toRows)
private def box29424_11_gram6_run32 : Option (Grid 12) := box29424_11_gram6_run32Rows.map Grid.ofRows
private theorem box29424_11_gram6_run32_eq : (box29424_11_gram6_run0.bind (run row29424Orientation.signs 32 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4a0519421a47050a4a051a470a18650a4a684617454715261a051a4707140a087a18650a4a6846174708292815471a470a0872174876490437682a05175418621)) = box29424_11_gram6_run32 := by decide +kernel

private def box29424_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram6_run32.bind (run row29424Orientation.signs 31 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4))).map Grid.toRows)
private def box29424_11_gram6_run64 : Option (Grid 12) := box29424_11_gram6_run64Rows.map Grid.ofRows
private theorem box29424_11_gram6_run64_eq : (box29424_11_gram6_run32.bind (run row29424Orientation.signs 31 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4)) = box29424_11_gram6_run64 := by decide +kernel

private theorem box29424_11_gram6_run : box29424_11_gram4_right.bind (run row29424Orientation.signs 95 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4a0519421a47050a4a051a470a18650a4a684617454715261a051a4707140a087a18650a4a6846174708292815471a470a0872174876490437682a051754186219421948081407140a386a186a68470828142804250618621a470834081406310a687a0876084617421748764a682768270828672847287427642928186218140) = box29424_11_gram6_run64 :=
  run_from_eq row29424Orientation.signs 32 63 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4a0519421a47050a4a051a470a18650a4a684617454715261a051a4707140a087a18650a4a6846174708292815471a470a0872174876490437682a051754186219421948081407140a386a186a68470828142804250618621a470834081406310a687a0876084617421748764a682768270828672847287427642928186218140 box29424_11_gram6_run0_eq (run_from_eq row29424Orientation.signs 32 31 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4a0519421a47050a4a051a470a18650a4a684617454715261a051a4707140a087a18650a4a6846174708292815471a470a0872174876490437682a05175418621 box29424_11_gram6_run32_eq (box29424_11_gram6_run64_eq))

private def box29424_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram6_run64 0 0 0 8 (112406415512643) false).map Grid.toRows)
private def box29424_11_gram6_left : Option (Grid 12) := box29424_11_gram6_leftRows.map Grid.ofRows
private theorem box29424_11_gram6_left_eq : splitChild? row29424Orientation.signs box29424_11_gram6_run64 0 0 0 8 (112406415512643) false = box29424_11_gram6_left := by decide +kernel

private def box29424_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram6_run64 0 0 0 8 (112406415512643) true).map Grid.toRows)
private def box29424_11_gram6_right : Option (Grid 12) := box29424_11_gram6_rightRows.map Grid.ofRows
private theorem box29424_11_gram6_right_eq : splitChild? row29424Orientation.signs box29424_11_gram6_run64 0 0 0 8 (112406415512643) true = box29424_11_gram6_right := by decide +kernel

private def box29424_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420))).map Grid.toRows)
private def box29424_11_gram7_run0 : Option (Grid 12) := box29424_11_gram7_run0Rows.map Grid.ofRows
private theorem box29424_11_gram7_run0_eq : (box29424_11_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420)) = box29424_11_gram7_run0 := by decide +kernel

private theorem box29424_11_gram7_run : box29424_11_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420) = box29424_11_gram7_run0 :=
  box29424_11_gram7_run0_eq

def box29424_11_gram7 : Tree 12 := .close 3 0x807470828420
private theorem box29424_11_gram7_checked : box29424_11_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram7_run (by decide +kernel)

private def box29424_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram6_right.bind (run row29424Orientation.signs 32 0x85a454818561a470814065b995b696b585a46584a084a054954396816581548186219521942194809280a470847085408140541085a750a4a084617475a352a390737082973291329281a0519780a4708470a37075407340714021305410a287a18650a4a684a08487649143904376827082a051862194803280a470834081405410))).map Grid.toRows)
private def box29424_11_gram8_run0 : Option (Grid 12) := box29424_11_gram8_run0Rows.map Grid.ofRows
private theorem box29424_11_gram8_run0_eq : (box29424_11_gram6_right.bind (run row29424Orientation.signs 32 0x85a454818561a470814065b995b696b585a46584a084a054954396816581548186219521942194809280a470847085408140541085a750a4a084617475a352a390737082973291329281a0519780a4708470a37075407340714021305410a287a18650a4a684a08487649143904376827082a051862194803280a470834081405410)) = box29424_11_gram8_run0 := by decide +kernel

private def box29424_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram8_run0.bind (run row29424Orientation.signs 32 0x85a454818561a470814065b995b696b585a46584a084a054954396816581548186219521942194809280a470847085408140541085a750a4a084617475a352a39073))).map Grid.toRows)
private def box29424_11_gram8_run32 : Option (Grid 12) := box29424_11_gram8_run32Rows.map Grid.ofRows
private theorem box29424_11_gram8_run32_eq : (box29424_11_gram8_run0.bind (run row29424Orientation.signs 32 0x85a454818561a470814065b995b696b585a46584a084a054954396816581548186219521942194809280a470847085408140541085a750a4a084617475a352a39073)) = box29424_11_gram8_run32 := by decide +kernel

private def box29424_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram8_run32.bind (run row29424Orientation.signs 1 0x85a4))).map Grid.toRows)
private def box29424_11_gram8_run64 : Option (Grid 12) := box29424_11_gram8_run64Rows.map Grid.ofRows
private theorem box29424_11_gram8_run64_eq : (box29424_11_gram8_run32.bind (run row29424Orientation.signs 1 0x85a4)) = box29424_11_gram8_run64 := by decide +kernel

private theorem box29424_11_gram8_run : box29424_11_gram6_right.bind (run row29424Orientation.signs 65 0x85a454818561a470814065b995b696b585a46584a084a054954396816581548186219521942194809280a470847085408140541085a750a4a084617475a352a390737082973291329281a0519780a4708470a37075407340714021305410a287a18650a4a684a08487649143904376827082a051862194803280a470834081405410) = box29424_11_gram8_run64 :=
  run_from_eq row29424Orientation.signs 32 33 0x85a454818561a470814065b995b696b585a46584a084a054954396816581548186219521942194809280a470847085408140541085a750a4a084617475a352a390737082973291329281a0519780a4708470a37075407340714021305410a287a18650a4a684a08487649143904376827082a051862194803280a470834081405410 box29424_11_gram8_run0_eq (run_from_eq row29424Orientation.signs 32 1 0x85a454818561a470814065b995b696b585a46584a084a054954396816581548186219521942194809280a470847085408140541085a750a4a084617475a352a39073 box29424_11_gram8_run32_eq (box29424_11_gram8_run64_eq))

def box29424_11_gram8 : Tree 12 := .close 65 0x85a454818561a470814065b995b696b585a46584a084a054954396816581548186219521942194809280a470847085408140541085a750a4a084617475a352a390737082973291329281a0519780a4708470a37075407340714021305410a287a18650a4a684a08487649143904376827082a051862194803280a470834081405410
private theorem box29424_11_gram8_checked : box29424_11_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram8_run (by decide +kernel)

def box29424_11_gram6 : Tree 12 := .split 95 0xa18650a4a684a084a051a4705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a051a47050a4a084a051a47050a4a0519421a47050a4a051a470a18650a4a684617454715261a051a4707140a087a18650a4a6846174708292815471a470a0872174876490437682a051754186219421948081407140a386a186a68470828142804250618621a470834081406310a687a0876084617421748764a682768270828672847287427642928186218140 0 8 (112406415512643) box29424_11_gram7 box29424_11_gram8
private theorem box29424_11_gram6_checked : box29424_11_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram6_run box29424_11_gram6_left_eq box29424_11_gram6_right_eq box29424_11_gram7_checked box29424_11_gram8_checked

def box29424_11_gram4 : Tree 12 := .split 19 0xa287876490837682a082862176218470874081407140a2877082847087408340708284708740 2 4 (-127314806526668) box29424_11_gram5 box29424_11_gram6
private theorem box29424_11_gram4_checked : box29424_11_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram4_run box29424_11_gram4_left_eq box29424_11_gram4_right_eq box29424_11_gram5_checked box29424_11_gram6_checked

def box29424_11_gram2 : Tree 12 := .split 11 0x81308472806287648472423160218340324021408420 0 8 (91918753392088) box29424_11_gram3 box29424_11_gram4
private theorem box29424_11_gram2_checked : box29424_11_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram2_run box29424_11_gram2_left_eq box29424_11_gram2_right_eq box29424_11_gram3_checked box29424_11_gram4_checked

private def box29424_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram1_right.bind (run row29424Orientation.signs 9 0x806260313210617421707140846270627642))).map Grid.toRows)
private def box29424_11_gram9_run0 : Option (Grid 12) := box29424_11_gram9_run0Rows.map Grid.ofRows
private theorem box29424_11_gram9_run0_eq : (box29424_11_gram1_right.bind (run row29424Orientation.signs 9 0x806260313210617421707140846270627642)) = box29424_11_gram9_run0 := by decide +kernel

private theorem box29424_11_gram9_run : box29424_11_gram1_right.bind (run row29424Orientation.signs 9 0x806260313210617421707140846270627642) = box29424_11_gram9_run0 :=
  box29424_11_gram9_run0_eq

private def box29424_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram9_run0 0 0 0 8 (88688036882491) false).map Grid.toRows)
private def box29424_11_gram9_left : Option (Grid 12) := box29424_11_gram9_leftRows.map Grid.ofRows
private theorem box29424_11_gram9_left_eq : splitChild? row29424Orientation.signs box29424_11_gram9_run0 0 0 0 8 (88688036882491) false = box29424_11_gram9_left := by decide +kernel

private def box29424_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram9_run0 0 0 0 8 (88688036882491) true).map Grid.toRows)
private def box29424_11_gram9_right : Option (Grid 12) := box29424_11_gram9_rightRows.map Grid.ofRows
private theorem box29424_11_gram9_right_eq : splitChild? row29424Orientation.signs box29424_11_gram9_run0 0 0 0 8 (88688036882491) true = box29424_11_gram9_right := by decide +kernel

private def box29424_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram9_left.bind (run row29424Orientation.signs 32 0x812081a7a187a186a6737143a6827682a38273828372873286217340634071408130213083203210a28783728062706276428732423160218740734032402140843042303210806270626021328083402140423021306120321021866082806286213280847083408130872084208320))).map Grid.toRows)
private def box29424_11_gram10_run0 : Option (Grid 12) := box29424_11_gram10_run0Rows.map Grid.ofRows
private theorem box29424_11_gram10_run0_eq : (box29424_11_gram9_left.bind (run row29424Orientation.signs 32 0x812081a7a187a186a6737143a6827682a38273828372873286217340634071408130213083203210a28783728062706276428732423160218740734032402140843042303210806270626021328083402140423021306120321021866082806286213280847083408130872084208320)) = box29424_11_gram10_run0 := by decide +kernel

private def box29424_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram10_run0.bind (run row29424Orientation.signs 24 0x812081a7a187a186a6737143a6827682a38273828372873286217340634071408130213083203210a287837280627062))).map Grid.toRows)
private def box29424_11_gram10_run32 : Option (Grid 12) := box29424_11_gram10_run32Rows.map Grid.ofRows
private theorem box29424_11_gram10_run32_eq : (box29424_11_gram10_run0.bind (run row29424Orientation.signs 24 0x812081a7a187a186a6737143a6827682a38273828372873286217340634071408130213083203210a287837280627062)) = box29424_11_gram10_run32 := by decide +kernel

private theorem box29424_11_gram10_run : box29424_11_gram9_left.bind (run row29424Orientation.signs 56 0x812081a7a187a186a6737143a6827682a38273828372873286217340634071408130213083203210a28783728062706276428732423160218740734032402140843042303210806270626021328083402140423021306120321021866082806286213280847083408130872084208320) = box29424_11_gram10_run32 :=
  run_from_eq row29424Orientation.signs 32 24 0x812081a7a187a186a6737143a6827682a38273828372873286217340634071408130213083203210a28783728062706276428732423160218740734032402140843042303210806270626021328083402140423021306120321021866082806286213280847083408130872084208320 box29424_11_gram10_run0_eq (box29424_11_gram10_run32_eq)

def box29424_11_gram10 : Tree 12 := .close 56 0x812081a7a187a186a6737143a6827682a38273828372873286217340634071408130213083203210a28783728062706276428732423160218740734032402140843042303210806270626021328083402140423021306120321021866082806286213280847083408130872084208320
private theorem box29424_11_gram10_checked : box29424_11_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram10_run (by decide +kernel)

private theorem box29424_11_gram11_run : box29424_11_gram9_right.bind (run row29424Orientation.signs 0 0x0) = box29424_11_gram9_right :=
  run_from_zero row29424Orientation.signs 0 box29424_11_gram9_right

private def box29424_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram9_right 0 0 2 4 (-64086328335980) false).map Grid.toRows)
private def box29424_11_gram11_left : Option (Grid 12) := box29424_11_gram11_leftRows.map Grid.ofRows
private theorem box29424_11_gram11_left_eq : splitChild? row29424Orientation.signs box29424_11_gram9_right 0 0 2 4 (-64086328335980) false = box29424_11_gram11_left := by decide +kernel

private def box29424_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram9_right 0 0 2 4 (-64086328335980) true).map Grid.toRows)
private def box29424_11_gram11_right : Option (Grid 12) := box29424_11_gram11_rightRows.map Grid.ofRows
private theorem box29424_11_gram11_right_eq : splitChild? row29424Orientation.signs box29424_11_gram9_right 0 0 2 4 (-64086328335980) true = box29424_11_gram11_right := by decide +kernel

private def box29424_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram11_left.bind (run row29424Orientation.signs 32 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210a087a386b1656584617492839073a672867284728372a0727062764260428732632160219780734071404230213083203210a287b7627062764260429732873290329281b261814042302130832081203210b165617473403240214042303210324121402174847265b17140b165706260218740217471407062764260428420))).map Grid.toRows)
private def box29424_11_gram12_run0 : Option (Grid 12) := box29424_11_gram12_run0Rows.map Grid.ofRows
private theorem box29424_11_gram12_run0_eq : (box29424_11_gram11_left.bind (run row29424Orientation.signs 32 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210a087a386b1656584617492839073a672867284728372a0727062764260428732632160219780734071404230213083203210a287b7627062764260429732873290329281b261814042302130832081203210b165617473403240214042303210324121402174847265b17140b165706260218740217471407062764260428420)) = box29424_11_gram12_run0 := by decide +kernel

private def box29424_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram12_run0.bind (run row29424Orientation.signs 32 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210a087a386b1656584617492839073a672867284728372a0727062764260428732632160219780734071404230213083203210a287b76270627642604297328732))).map Grid.toRows)
private def box29424_11_gram12_run32 : Option (Grid 12) := box29424_11_gram12_run32Rows.map Grid.ofRows
private theorem box29424_11_gram12_run32_eq : (box29424_11_gram12_run0.bind (run row29424Orientation.signs 32 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210a087a386b1656584617492839073a672867284728372a0727062764260428732632160219780734071404230213083203210a287b76270627642604297328732)) = box29424_11_gram12_run32 := by decide +kernel

private def box29424_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram12_run32.bind (run row29424Orientation.signs 32 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210))).map Grid.toRows)
private def box29424_11_gram12_run64 : Option (Grid 12) := box29424_11_gram12_run64Rows.map Grid.ofRows
private theorem box29424_11_gram12_run64_eq : (box29424_11_gram12_run32.bind (run row29424Orientation.signs 32 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210)) = box29424_11_gram12_run64 := by decide +kernel

private def box29424_11_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram12_run64.bind (run row29424Orientation.signs 18 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370))).map Grid.toRows)
private def box29424_11_gram12_run96 : Option (Grid 12) := box29424_11_gram12_run96Rows.map Grid.ofRows
private theorem box29424_11_gram12_run96_eq : (box29424_11_gram12_run64.bind (run row29424Orientation.signs 18 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370)) = box29424_11_gram12_run96 := by decide +kernel

private theorem box29424_11_gram12_run : box29424_11_gram11_left.bind (run row29424Orientation.signs 114 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210a087a386b1656584617492839073a672867284728372a0727062764260428732632160219780734071404230213083203210a287b7627062764260429732873290329281b261814042302130832081203210b165617473403240214042303210324121402174847265b17140b165706260218740217471407062764260428420) = box29424_11_gram12_run96 :=
  run_from_eq row29424Orientation.signs 32 82 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210a087a386b1656584617492839073a672867284728372a0727062764260428732632160219780734071404230213083203210a287b7627062764260429732873290329281b261814042302130832081203210b165617473403240214042303210324121402174847265b17140b165706260218740217471407062764260428420 box29424_11_gram12_run0_eq (run_from_eq row29424Orientation.signs 32 50 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210a087a386b1656584617492839073a672867284728372a0727062764260428732632160219780734071404230213083203210a287b76270627642604297328732 box29424_11_gram12_run32_eq (run_from_eq row29424Orientation.signs 32 18 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210 box29424_11_gram12_run64_eq (box29424_11_gram12_run96_eq)))

def box29424_11_gram12 : Tree 12 := .close 114 0xb291b26192312130321091b6b1a56174ba73b7637642913296819281a371a3616321a370734071404230213081203210b397a087a1866174a673b76386727062764281426042873291329281b321632160219780a3707340714042302130832081203210a087a386b1656584617492839073a672867284728372a0727062764260428732632160219780734071404230213083203210a287b7627062764260429732873290329281b261814042302130832081203210b165617473403240214042303210324121402174847265b17140b165706260218740217471407062764260428420
private theorem box29424_11_gram12_checked : box29424_11_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram12_run (by decide +kernel)

private def box29424_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram11_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_11_gram13_run0 : Option (Grid 12) := box29424_11_gram13_run0Rows.map Grid.ofRows
private theorem box29424_11_gram13_run0_eq : (box29424_11_gram11_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_11_gram13_run0 := by decide +kernel

private theorem box29424_11_gram13_run : box29424_11_gram11_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_11_gram13_run0 :=
  box29424_11_gram13_run0_eq

def box29424_11_gram13 : Tree 12 := .close 1 0x7642
private theorem box29424_11_gram13_checked : box29424_11_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram13_run (by decide +kernel)

def box29424_11_gram11 : Tree 12 := .split 0 0x0 2 4 (-64086328335980) box29424_11_gram12 box29424_11_gram13
private theorem box29424_11_gram11_checked : box29424_11_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram11_run box29424_11_gram11_left_eq box29424_11_gram11_right_eq box29424_11_gram12_checked box29424_11_gram13_checked

def box29424_11_gram9 : Tree 12 := .split 9 0x806260313210617421707140846270627642 0 8 (88688036882491) box29424_11_gram10 box29424_11_gram11
private theorem box29424_11_gram9_checked : box29424_11_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram9_run box29424_11_gram9_left_eq box29424_11_gram9_right_eq box29424_11_gram10_checked box29424_11_gram11_checked

def box29424_11_gram1 : Tree 12 := .split 4 0x6031764060828720 2 4 (-102676686266861) box29424_11_gram2 box29424_11_gram9
theorem box29424_11_gram1_checked : box29424_11_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram1_run box29424_11_gram1_left_eq box29424_11_gram1_right_eq box29424_11_gram2_checked box29424_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
