module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds

/-! # Gram checks for row 27785 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram0_left.bind (run row27785Orientation.signs 3 0x61b74287b184))).map Grid.toRows)
private def box27785_13_gram1_run0 : Option (Grid 12) := box27785_13_gram1_run0Rows.map Grid.ofRows
private theorem box27785_13_gram1_run0_eq : (box27785_13_gram0_left.bind (run row27785Orientation.signs 3 0x61b74287b184)) = box27785_13_gram1_run0 := by decide +kernel

private theorem box27785_13_gram1_run : box27785_13_gram0_left.bind (run row27785Orientation.signs 3 0x61b74287b184) = box27785_13_gram1_run0 :=
  box27785_13_gram1_run0_eq

private def box27785_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram1_run0 0 0 3 4 (93908132495861) false).map Grid.toRows)
private def box27785_13_gram1_left : Option (Grid 12) := box27785_13_gram1_leftRows.map Grid.ofRows
private theorem box27785_13_gram1_left_eq : splitChild? row27785Orientation.signs box27785_13_gram1_run0 0 0 3 4 (93908132495861) false = box27785_13_gram1_left := by decide +kernel

private def box27785_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram1_run0 0 0 3 4 (93908132495861) true).map Grid.toRows)
private def box27785_13_gram1_right : Option (Grid 12) := box27785_13_gram1_rightRows.map Grid.ofRows
private theorem box27785_13_gram1_right_eq : splitChild? row27785Orientation.signs box27785_13_gram1_run0 0 0 3 4 (93908132495861) true = box27785_13_gram1_right := by decide +kernel

private def box27785_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram1_left.bind (run row27785Orientation.signs 12 0xb48195414390b193b3844031439054a39143904354314031))).map Grid.toRows)
private def box27785_13_gram2_run0 : Option (Grid 12) := box27785_13_gram2_run0Rows.map Grid.ofRows
private theorem box27785_13_gram2_run0_eq : (box27785_13_gram1_left.bind (run row27785Orientation.signs 12 0xb48195414390b193b3844031439054a39143904354314031)) = box27785_13_gram2_run0 := by decide +kernel

private theorem box27785_13_gram2_run : box27785_13_gram1_left.bind (run row27785Orientation.signs 12 0xb48195414390b193b3844031439054a39143904354314031) = box27785_13_gram2_run0 :=
  box27785_13_gram2_run0_eq

private def box27785_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram2_run0 0 0 4 8 (-131223679397383) false).map Grid.toRows)
private def box27785_13_gram2_left : Option (Grid 12) := box27785_13_gram2_leftRows.map Grid.ofRows
private theorem box27785_13_gram2_left_eq : splitChild? row27785Orientation.signs box27785_13_gram2_run0 0 0 4 8 (-131223679397383) false = box27785_13_gram2_left := by decide +kernel

private def box27785_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram2_run0 0 0 4 8 (-131223679397383) true).map Grid.toRows)
private def box27785_13_gram2_right : Option (Grid 12) := box27785_13_gram2_rightRows.map Grid.ofRows
private theorem box27785_13_gram2_right_eq : splitChild? row27785Orientation.signs box27785_13_gram2_run0 0 0 4 8 (-131223679397383) true = box27785_13_gram2_right := by decide +kernel

private def box27785_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram2_left.bind (run row27785Orientation.signs 4 0xb931b384b1849184))).map Grid.toRows)
private def box27785_13_gram3_run0 : Option (Grid 12) := box27785_13_gram3_run0Rows.map Grid.ofRows
private theorem box27785_13_gram3_run0_eq : (box27785_13_gram2_left.bind (run row27785Orientation.signs 4 0xb931b384b1849184)) = box27785_13_gram3_run0 := by decide +kernel

private theorem box27785_13_gram3_run : box27785_13_gram2_left.bind (run row27785Orientation.signs 4 0xb931b384b1849184) = box27785_13_gram3_run0 :=
  box27785_13_gram3_run0_eq

def box27785_13_gram3 : Tree 12 := .close 4 0xb931b384b1849184
private theorem box27785_13_gram3_checked : box27785_13_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram3_run (by decide +kernel)

private def box27785_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram2_right.bind (run row27785Orientation.signs 3 0xba74a784a184))).map Grid.toRows)
private def box27785_13_gram4_run0 : Option (Grid 12) := box27785_13_gram4_run0Rows.map Grid.ofRows
private theorem box27785_13_gram4_run0_eq : (box27785_13_gram2_right.bind (run row27785Orientation.signs 3 0xba74a784a184)) = box27785_13_gram4_run0 := by decide +kernel

private theorem box27785_13_gram4_run : box27785_13_gram2_right.bind (run row27785Orientation.signs 3 0xba74a784a184) = box27785_13_gram4_run0 :=
  box27785_13_gram4_run0_eq

private def box27785_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram4_run0 0 0 3 4 (73685115724037) false).map Grid.toRows)
private def box27785_13_gram4_left : Option (Grid 12) := box27785_13_gram4_leftRows.map Grid.ofRows
private theorem box27785_13_gram4_left_eq : splitChild? row27785Orientation.signs box27785_13_gram4_run0 0 0 3 4 (73685115724037) false = box27785_13_gram4_left := by decide +kernel

private def box27785_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram4_run0 0 0 3 4 (73685115724037) true).map Grid.toRows)
private def box27785_13_gram4_right : Option (Grid 12) := box27785_13_gram4_rightRows.map Grid.ofRows
private theorem box27785_13_gram4_right_eq : splitChild? row27785Orientation.signs box27785_13_gram4_run0 0 0 3 4 (73685115724037) true = box27785_13_gram4_right := by decide +kernel

private def box27785_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram4_left.bind (run row27785Orientation.signs 32 0x7521215052b675a471a450a4a05454a3b5935273a143a0437351954153414390b2403240a3b8ba8585a475a473a4b084a154a05454a38093409398439143b04390435043b54154314031))).map Grid.toRows)
private def box27785_13_gram5_run0 : Option (Grid 12) := box27785_13_gram5_run0Rows.map Grid.ofRows
private theorem box27785_13_gram5_run0_eq : (box27785_13_gram4_left.bind (run row27785Orientation.signs 32 0x7521215052b675a471a450a4a05454a3b5935273a143a0437351954153414390b2403240a3b8ba8585a475a473a4b084a154a05454a38093409398439143b04390435043b54154314031)) = box27785_13_gram5_run0 := by decide +kernel

private def box27785_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram5_run0.bind (run row27785Orientation.signs 5 0x7521215052b675a471a4))).map Grid.toRows)
private def box27785_13_gram5_run32 : Option (Grid 12) := box27785_13_gram5_run32Rows.map Grid.ofRows
private theorem box27785_13_gram5_run32_eq : (box27785_13_gram5_run0.bind (run row27785Orientation.signs 5 0x7521215052b675a471a4)) = box27785_13_gram5_run32 := by decide +kernel

private theorem box27785_13_gram5_run : box27785_13_gram4_left.bind (run row27785Orientation.signs 37 0x7521215052b675a471a450a4a05454a3b5935273a143a0437351954153414390b2403240a3b8ba8585a475a473a4b084a154a05454a38093409398439143b04390435043b54154314031) = box27785_13_gram5_run32 :=
  run_from_eq row27785Orientation.signs 32 5 0x7521215052b675a471a450a4a05454a3b5935273a143a0437351954153414390b2403240a3b8ba8585a475a473a4b084a154a05454a38093409398439143b04390435043b54154314031 box27785_13_gram5_run0_eq (box27785_13_gram5_run32_eq)

def box27785_13_gram5 : Tree 12 := .close 37 0x7521215052b675a471a450a4a05454a3b5935273a143a0437351954153414390b2403240a3b8ba8585a475a473a4b084a154a05454a38093409398439143b04390435043b54154314031
private theorem box27785_13_gram5_checked : box27785_13_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram5_run (by decide +kernel)

private def box27785_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8b7a8ba74a143a043a051ba40a3b8b7a842b7ba74a143a051ba40b240a3b8b7a8a143a043a051ba40a3b8ba74a143a043a051a3b8b7a842b7a143ba40a3b8a051b490ba40ba74a143b043a0438671b490a3b8b7a8ba74b043b541ba40a1b8b7a8b490ba40a084b193b043a043b490a09580b4b384b084b0439043804350434031))).map Grid.toRows)
private def box27785_13_gram6_run0 : Option (Grid 12) := box27785_13_gram6_run0Rows.map Grid.ofRows
private theorem box27785_13_gram6_run0_eq : (box27785_13_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8b7a8ba74a143a043a051ba40a3b8b7a842b7ba74a143a051ba40b240a3b8b7a8a143a043a051ba40a3b8ba74a143a043a051a3b8b7a842b7a143ba40a3b8a051b490ba40ba74a143b043a0438671b490a3b8b7a8ba74b043b541ba40a1b8b7a8b490ba40a084b193b043a043b490a09580b4b384b084b0439043804350434031)) = box27785_13_gram6_run0 := by decide +kernel

private def box27785_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a8ba74a143a043a051ba40a3b8b7a842b7ba74a143a051ba40b240a3b8b7a8a143a043a051ba40a3b8ba74a143a043a051a3b8b7a842b7a143ba40a3b8a051))).map Grid.toRows)
private def box27785_13_gram6_run32 : Option (Grid 12) := box27785_13_gram6_run32Rows.map Grid.ofRows
private theorem box27785_13_gram6_run32_eq : (box27785_13_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a8ba74a143a043a051ba40a3b8b7a842b7ba74a143a051ba40b240a3b8b7a8a143a043a051ba40a3b8ba74a143a043a051a3b8b7a842b7a143ba40a3b8a051)) = box27785_13_gram6_run32 := by decide +kernel

private def box27785_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram6_run32.bind (run row27785Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27785_13_gram6_run64 : Option (Grid 12) := box27785_13_gram6_run64Rows.map Grid.ofRows
private theorem box27785_13_gram6_run64_eq : (box27785_13_gram6_run32.bind (run row27785Orientation.signs 1 0xa3b8)) = box27785_13_gram6_run64 := by decide +kernel

private theorem box27785_13_gram6_run : box27785_13_gram4_right.bind (run row27785Orientation.signs 65 0xa3b8b7a8ba74a143a043a051ba40a3b8b7a842b7ba74a143a051ba40b240a3b8b7a8a143a043a051ba40a3b8ba74a143a043a051a3b8b7a842b7a143ba40a3b8a051b490ba40ba74a143b043a0438671b490a3b8b7a8ba74b043b541ba40a1b8b7a8b490ba40a084b193b043a043b490a09580b4b384b084b0439043804350434031) = box27785_13_gram6_run64 :=
  run_from_eq row27785Orientation.signs 32 33 0xa3b8b7a8ba74a143a043a051ba40a3b8b7a842b7ba74a143a051ba40b240a3b8b7a8a143a043a051ba40a3b8ba74a143a043a051a3b8b7a842b7a143ba40a3b8a051b490ba40ba74a143b043a0438671b490a3b8b7a8ba74b043b541ba40a1b8b7a8b490ba40a084b193b043a043b490a09580b4b384b084b0439043804350434031 box27785_13_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 1 0xa3b8b7a8ba74a143a043a051ba40a3b8b7a842b7ba74a143a051ba40b240a3b8b7a8a143a043a051ba40a3b8ba74a143a043a051a3b8b7a842b7a143ba40a3b8a051 box27785_13_gram6_run32_eq (box27785_13_gram6_run64_eq))

private def box27785_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram6_run64 0 0 4 8 (-120196000648769) false).map Grid.toRows)
private def box27785_13_gram6_left : Option (Grid 12) := box27785_13_gram6_leftRows.map Grid.ofRows
private theorem box27785_13_gram6_left_eq : splitChild? row27785Orientation.signs box27785_13_gram6_run64 0 0 4 8 (-120196000648769) false = box27785_13_gram6_left := by decide +kernel

private def box27785_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram6_run64 0 0 4 8 (-120196000648769) true).map Grid.toRows)
private def box27785_13_gram6_right : Option (Grid 12) := box27785_13_gram6_rightRows.map Grid.ofRows
private theorem box27785_13_gram6_right_eq : splitChild? row27785Orientation.signs box27785_13_gram6_run64 0 0 4 8 (-120196000648769) true = box27785_13_gram6_right := by decide +kernel

private def box27785_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram6_left.bind (run row27785Orientation.signs 3 0x938498b3b384))).map Grid.toRows)
private def box27785_13_gram7_run0 : Option (Grid 12) := box27785_13_gram7_run0Rows.map Grid.ofRows
private theorem box27785_13_gram7_run0_eq : (box27785_13_gram6_left.bind (run row27785Orientation.signs 3 0x938498b3b384)) = box27785_13_gram7_run0 := by decide +kernel

private theorem box27785_13_gram7_run : box27785_13_gram6_left.bind (run row27785Orientation.signs 3 0x938498b3b384) = box27785_13_gram7_run0 :=
  box27785_13_gram7_run0_eq

def box27785_13_gram7 : Tree 12 := .close 3 0x938498b3b384
private theorem box27785_13_gram7_checked : box27785_13_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram7_run (by decide +kernel)

private def box27785_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram6_right.bind (run row27785Orientation.signs 32 0x706276b0b7a860b470a4b064a043607276b164b1ba40a3b8b7a86485617585a475a471a470a4ba7454a3a143a043753286b17351a051ba4032407620a3b8b7a842b752b6617560b475a471a470a4a084ba7454a35273a14376b2607264817351a0515341b2403240a3b8b7a864b742b773b481b480b475a470a4a784a184ba7454a3a143a051ba40b240))).map Grid.toRows)
private def box27785_13_gram8_run0 : Option (Grid 12) := box27785_13_gram8_run0Rows.map Grid.ofRows
private theorem box27785_13_gram8_run0_eq : (box27785_13_gram6_right.bind (run row27785Orientation.signs 32 0x706276b0b7a860b470a4b064a043607276b164b1ba40a3b8b7a86485617585a475a471a470a4ba7454a3a143a043753286b17351a051ba4032407620a3b8b7a842b752b6617560b475a471a470a4a084ba7454a35273a14376b2607264817351a0515341b2403240a3b8b7a864b742b773b481b480b475a470a4a784a184ba7454a3a143a051ba40b240)) = box27785_13_gram8_run0 := by decide +kernel

private def box27785_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram8_run0.bind (run row27785Orientation.signs 32 0x706276b0b7a860b470a4b064a043607276b164b1ba40a3b8b7a86485617585a475a471a470a4ba7454a3a143a043753286b17351a051ba4032407620a3b8b7a842b752b6617560b475a4))).map Grid.toRows)
private def box27785_13_gram8_run32 : Option (Grid 12) := box27785_13_gram8_run32Rows.map Grid.ofRows
private theorem box27785_13_gram8_run32_eq : (box27785_13_gram8_run0.bind (run row27785Orientation.signs 32 0x706276b0b7a860b470a4b064a043607276b164b1ba40a3b8b7a86485617585a475a471a470a4ba7454a3a143a043753286b17351a051ba4032407620a3b8b7a842b752b6617560b475a4)) = box27785_13_gram8_run32 := by decide +kernel

private def box27785_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram8_run32.bind (run row27785Orientation.signs 5 0x706276b0b7a860b470a4))).map Grid.toRows)
private def box27785_13_gram8_run64 : Option (Grid 12) := box27785_13_gram8_run64Rows.map Grid.ofRows
private theorem box27785_13_gram8_run64_eq : (box27785_13_gram8_run32.bind (run row27785Orientation.signs 5 0x706276b0b7a860b470a4)) = box27785_13_gram8_run64 := by decide +kernel

private theorem box27785_13_gram8_run : box27785_13_gram6_right.bind (run row27785Orientation.signs 69 0x706276b0b7a860b470a4b064a043607276b164b1ba40a3b8b7a86485617585a475a471a470a4ba7454a3a143a043753286b17351a051ba4032407620a3b8b7a842b752b6617560b475a471a470a4a084ba7454a35273a14376b2607264817351a0515341b2403240a3b8b7a864b742b773b481b480b475a470a4a784a184ba7454a3a143a051ba40b240) = box27785_13_gram8_run64 :=
  run_from_eq row27785Orientation.signs 32 37 0x706276b0b7a860b470a4b064a043607276b164b1ba40a3b8b7a86485617585a475a471a470a4ba7454a3a143a043753286b17351a051ba4032407620a3b8b7a842b752b6617560b475a471a470a4a084ba7454a35273a14376b2607264817351a0515341b2403240a3b8b7a864b742b773b481b480b475a470a4a784a184ba7454a3a143a051ba40b240 box27785_13_gram8_run0_eq (run_from_eq row27785Orientation.signs 32 5 0x706276b0b7a860b470a4b064a043607276b164b1ba40a3b8b7a86485617585a475a471a470a4ba7454a3a143a043753286b17351a051ba4032407620a3b8b7a842b752b6617560b475a4 box27785_13_gram8_run32_eq (box27785_13_gram8_run64_eq))

def box27785_13_gram8 : Tree 12 := .close 69 0x706276b0b7a860b470a4b064a043607276b164b1ba40a3b8b7a86485617585a475a471a470a4ba7454a3a143a043753286b17351a051ba4032407620a3b8b7a842b752b6617560b475a471a470a4a084ba7454a35273a14376b2607264817351a0515341b2403240a3b8b7a864b742b773b481b480b475a470a4a784a184ba7454a3a143a051ba40b240
private theorem box27785_13_gram8_checked : box27785_13_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram8_run (by decide +kernel)

def box27785_13_gram6 : Tree 12 := .split 65 0xa3b8b7a8ba74a143a043a051ba40a3b8b7a842b7ba74a143a051ba40b240a3b8b7a8a143a043a051ba40a3b8ba74a143a043a051a3b8b7a842b7a143ba40a3b8a051b490ba40ba74a143b043a0438671b490a3b8b7a8ba74b043b541ba40a1b8b7a8b490ba40a084b193b043a043b490a09580b4b384b084b0439043804350434031 4 8 (-120196000648769) box27785_13_gram7 box27785_13_gram8
private theorem box27785_13_gram6_checked : box27785_13_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram6_run box27785_13_gram6_left_eq box27785_13_gram6_right_eq box27785_13_gram7_checked box27785_13_gram8_checked

def box27785_13_gram4 : Tree 12 := .split 3 0xba74a784a184 3 4 (73685115724037) box27785_13_gram5 box27785_13_gram6
private theorem box27785_13_gram4_checked : box27785_13_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram4_run box27785_13_gram4_left_eq box27785_13_gram4_right_eq box27785_13_gram5_checked box27785_13_gram6_checked

def box27785_13_gram2 : Tree 12 := .split 12 0xb48195414390b193b3844031439054a39143904354314031 4 8 (-131223679397383) box27785_13_gram3 box27785_13_gram4
private theorem box27785_13_gram2_checked : box27785_13_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram2_run box27785_13_gram2_left_eq box27785_13_gram2_right_eq box27785_13_gram3_checked box27785_13_gram4_checked

private def box27785_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram1_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_13_gram9_run0 : Option (Grid 12) := box27785_13_gram9_run0Rows.map Grid.ofRows
private theorem box27785_13_gram9_run0_eq : (box27785_13_gram1_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_13_gram9_run0 := by decide +kernel

private theorem box27785_13_gram9_run : box27785_13_gram1_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_13_gram9_run0 :=
  box27785_13_gram9_run0_eq

def box27785_13_gram9 : Tree 12 := .close 1 0x8043
private theorem box27785_13_gram9_checked : box27785_13_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram9_run (by decide +kernel)

def box27785_13_gram1 : Tree 12 := .split 3 0x61b74287b184 3 4 (93908132495861) box27785_13_gram2 box27785_13_gram9
theorem box27785_13_gram1_checked : box27785_13_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram1_run box27785_13_gram1_left_eq box27785_13_gram1_right_eq box27785_13_gram2_checked box27785_13_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
